"""Recompile a frozen closure with no staged objects or inherited LEAN_PATH."""
import argparse
import hashlib
import json
import os
import platform
import re
import shutil
import subprocess
import sys
from pathlib import Path


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(cmd, **kwargs):
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, **kwargs)
    output = proc.stdout.decode("utf-8", errors="replace")
    if proc.returncode:
        raise RuntimeError(f"{cmd[0]} failed ({proc.returncode}):\n{output}")
    return output


def fast_group(name, meta):
    return (re.fullmatch(r"Feedback35\.Cube\.Forest\.Group\d+_\d+", name) is not None
            and "Leaf35FastPass" in meta["imports"] and meta["native_decide_sites"] > 0)


def checked_plugin(receipt, mods, version, bundle):
    cfg = json.loads(receipt.read_text(encoding="utf8"))
    machine = mods.get("FastCubeMachine")
    suffix = { "win32": ".dll", "linux": ".so", "darwin": ".dylib" }.get(sys.platform)
    if not suffix or not machine or not any(fast_group(n, m) for n, m in mods.items()):
        raise ValueError("this host or source closure does not support the optional machine")
    expected = {"complete":True, "source_sha256":machine["sha256"], "platform":sys.platform,
                "machine":platform.machine(), "library":"FastCubeMachine"+suffix, "lean_version":version,
                "lean_commit":"819816b2e0a3bf405af45ae5c7af2491d8f5bee6",
                "builder_sha256":sha(bundle/"optional-native/build_plugin.py"),
                "smoke_sha256":sha(bundle/"optional-native/PluginSmoke.lean")}
    for key, value in expected.items():
        if cfg.get(key) != value:
            raise ValueError(f"native build receipt differs from frozen source, host or compiler: {key}")
    library = receipt.resolve().parent / cfg["library"]
    if sha(library) != cfg["library_sha256"]:
        raise ValueError("native library SHA-256 mismatch")
    return library, dict(**expected, library_sha256=cfg["library_sha256"],
                         native_build_receipt_sha256=sha(receipt), loaded_by=[])


def main():
    here = Path(__file__).resolve().parent
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--packages", type=Path, default=here/".lake/packages")
    p.add_argument("--run", type=Path, required=True, help="unused output directory")
    p.add_argument("--lean", default="lean")
    p.add_argument("--jobs", type=int, default=2, help="Lean threads per module")
    p.add_argument("--public-cache", nargs=3, action="append", default=[],
                   metavar=("PACKAGE", "SOURCE_ROOT", "OBJECT_ROOT"),
                   help="optional acceleration for a trusted build of published sources")
    p.add_argument("--kernel", action="store_true", help="also run leanchecker on roots (resource intensive)")
    p.add_argument("--native-receipt", type=Path,
                   help="load the locally built FastCubeMachine only for groups importing Leaf35FastPass")
    a = p.parse_args()
    manifest = json.loads((here/"closure.json").read_text(encoding="utf8"))
    mods = manifest["modules"]
    for name, expected in manifest["bootstrap_sha256"].items():
        if sha(here/name) != expected:
            raise ValueError(f"bootstrap file changed: {name}")
    for name, entry in mods.items():
        source = (here/"src").joinpath(*name.split(".")).with_suffix(".lean")
        if sha(source) != entry["sha256"]:
            raise ValueError(f"changed source: {name}")
    selected_lean = shutil.which(a.lean)
    if not selected_lean:
        raise ValueError(f"cannot locate {a.lean}")
    # Preserve elan's executable basename, including when it is a symlink.
    lean = os.path.abspath(selected_lean)
    version = run([lean, "--version"], cwd=here).strip()
    if not re.search(r"version 4\.33\.1\b", version) or "819816b2e0a3" not in version:
        raise ValueError(f"unexpected Lean version: {version}")
    plugin, acceleration = checked_plugin(a.native_receipt, mods, version, here) if a.native_receipt else (None, None)
    pkgs = a.packages.resolve()
    external = []
    for pkg in json.loads((here/"lake-manifest.json").read_text())["packages"]:
        directory = pkgs/pkg["name"]
        head = run(["git", "-C", str(directory), "rev-parse", "HEAD"]).strip()
        if head != pkg["rev"]:
            raise ValueError(f"unexpected {pkg['name']} dependency revision: {head}")
        lib = directory/".lake/build/lib/lean"
        if lib.is_dir():
            external.append(lib)
    dest = a.run.resolve()
    dest.mkdir(parents=True, exist_ok=False)
    out = dest/"olean"
    out.mkdir()
    logs = dest/"logs"
    logs.mkdir()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(v) for v in [out, *external]))
    if plugin:
        prefix = Path(run([lean,"--print-prefix"],cwd=here).strip()).absolute()
        # Mirror the pinned Lake dynamic-library search path when launching
        # Lean directly from Python. Preserve any caller-specific locations.
        if sys.platform == "win32":
            key, extra = "PATH", [prefix/"bin"]
        else:
            key = "DYLD_LIBRARY_PATH" if sys.platform == "darwin" else "LD_LIBRARY_PATH"
            extra = [prefix/"lib/lean",prefix/"lib"]
        env[key] = os.pathsep.join([*map(str,extra), *([env[key]] if env.get(key) else [])])
    src = here/"src"
    report = dict(lean=version, public_commit=manifest["public_commit"], roots=manifest["roots"],
                  rebuilt=[], borrowed={}, audit={}, completed=False)
    if acceleration:
        report["native_acceleration"] = acceleration
    cache = {}
    for package, source, objects in a.public_cache:
        cache.setdefault(package, []).append((Path(source).resolve(), Path(objects).resolve()))
    reused = set()
    report_file = dest/"report.json"
    def save():
        report_file.write_text(json.dumps(report, indent=2, ensure_ascii=False)+"\n", encoding="utf8")
    save()
    for name, meta in mods.items():
        rel = Path(*name.split("."))
        target = (out/rel).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        # Recompile any published consumer of a staged/shadowed module.
        if meta["origin"] != "staged" and all(dep in reused for dep in meta["imports"] if dep in mods):
            for directory, objects in cache.get(meta["origin"].split("/")[0], []):
                csrc = (directory/rel).with_suffix(".lean")
                obj = (objects/rel).with_suffix(".olean")
                if not csrc.is_file() or not obj.is_file() or sha(csrc) != meta["sha256"]:
                    continue
                for suffix in [".olean", ".olean.private", ".olean.server", ".olean.ir", ".ir", ".ir.sig"]:
                    companion = obj.with_suffix(suffix)
                    if companion.exists():
                        copy = target.with_suffix(suffix)
                        try:
                            os.link(companion, copy)
                        except OSError:
                            shutil.copyfile(companion, copy)
                report["borrowed"][name] = sha(target)
                reused.add(name)
                break
        if name in reused:
            continue
        print(f"Compiling {name}", flush=True)
        plugin_args = []
        if plugin and fast_group(name, meta):
            if sha(plugin) != acceleration["library_sha256"]:
                raise ValueError("native library changed during replay")
            plugin_args = ["--plugin=" + str(plugin)]
        cmd = [lean, f"-j{a.jobs}", "-DwarningAsError=true", *plugin_args, "-R", str(src), "-o", str(target),
               str((src/rel).with_suffix(".lean"))]
        text = run(cmd, env=env, cwd=here)
        (logs/f"{name}.txt").write_text(text, encoding="utf8")
        report["rebuilt"].append(name)
        if plugin_args:
            acceleration["loaded_by"].append(name)
        save()
    decls = manifest["theorems"]
    audit = dest/"InspectFrozen.lean"
    audit.write_text("".join(f"import {root}\n" for root in manifest["roots"]) +
                     "".join(f"\n#print {name}\n" for name in manifest.get("definitions", [])) +
                     "".join(f"\n#check @{t}\n#print axioms {t}\n" for t in decls), encoding="utf8")
    text = run([lean, f"-j{a.jobs}", "-DwarningAsError=true", "-R", str(dest), str(audit)], env=env, cwd=here)
    (dest/"theorems.txt").write_text(text, encoding="utf8")
    for theorem in decls:
        match = re.search("'" + re.escape(theorem) + r"' depends on axioms:\s*\[([^\]]*)\]", text)
        if match:
            axioms = [s.strip() for s in match[1].split(",") if s.strip()]
        elif f"'{theorem}' does not depend on any axioms" in text:
            axioms = []
        else:
            raise ValueError(f"could not read transitive axiom audit for {theorem}")
        standard = {"propext", "Classical.choice", "Quot.sound"}
        native = [s for s in axioms if re.search(r"\._native\.native_decide\.ax_\d+(?:_\d+)*$", s)]
        unexpected = sorted(set(axioms)-standard-set(native))
        report["audit"][theorem] = dict(axioms=axioms, native_count=len(native), unexpected=unexpected)
        if unexpected:
            save()
            raise ValueError(f"unexpected axioms in {theorem}: {unexpected}")
    if a.kernel:
        checker = Path(lean).with_name("leanchecker"+Path(lean).suffix)
        if not checker.is_file():
            checker = shutil.which("leanchecker") or "leanchecker"
        for root in manifest["roots"]:
            print(f"Kernel replay {root}", flush=True)
            log = run([str(checker), "-v", root], env=env, cwd=here)
            (logs/f"{root}-kernel.txt").write_text(log, encoding="utf8")
    report["kernel_replayed_roots"] = manifest["roots"] if a.kernel else []
    report["completed"] = True
    save()
    print(f"Passed {len(mods)} project modules, {len(decls)} statements. Full record: {report_file}")


if __name__ == "__main__":
    main()
