"""Build the optional FastCubeMachine plugin directly from a frozen Lean bundle."""
import argparse
import hashlib
import json
import os
import platform
import shutil
import subprocess
import sys
from pathlib import Path


TAG = "leanprover/lean4:v4.33.1"
COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
SOURCE = "023ae790118ca27e303211b2ef2aa2d2bce4e809512e1e7c172e50e5582be6f7"
LIB_SUFFIX = {"win32": ".dll", "linux": ".so", "darwin": ".dylib"}


def digest(path):
    with path.open("rb") as stream:
        h = hashlib.sha256()
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            h.update(chunk)
        return h.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", type=Path, required=True, help="directory with src/ and closure.json")
    parser.add_argument("--out", type=Path, required=True, help="new directory for this build")
    parser.add_argument("--lean", default="lean", help="pinned Lean compiler or its launcher")
    args = parser.parse_args()
    if sys.platform not in LIB_SUFFIX:
        parser.error(f"no shared-library recipe for {sys.platform}")
    bundle, output = args.bundle.resolve(), args.out.resolve()
    if "=" in str(output):
        parser.error("choose an output path without '='; Lean reserves it for plugin initializer names")
    manifest = bundle / "closure.json"
    source = bundle / "src/FastCubeMachine.lean"
    smoke = Path(__file__).with_name("PluginSmoke.lean").resolve()
    if ((bundle/"lean-toolchain").read_text().strip() != TAG or digest(source) != SOURCE or
            json.loads(manifest.read_text(encoding="utf-8"))["modules"]["FastCubeMachine"]["sha256"] != SOURCE):
        parser.error("the toolchain or frozen FastCubeMachine source differs from the published recipe")
    selected = shutil.which(args.lean)
    if selected is None:
        parser.error(f"could not find Lean: {args.lean}")
    # An elan shim must retain argv[0]=lean even when the executable is a symlink.
    lean = Path(selected).absolute()
    env = os.environ.copy()
    env.pop("LEAN_CC", None)
    env.pop("LEAN_SYSROOT", None)
    env.pop("LEAN_PATH", None)

    def probe(argv):
        return subprocess.check_output([str(x) for x in argv], cwd=bundle, env=env,
                                       stderr=subprocess.STDOUT).decode("utf-8").strip()

    version = probe([lean, "--version"])
    if "version 4.33.1," not in version or COMMIT not in version:
        parser.error(f"toolchain mismatch: {version}")
    prefix = Path(probe([lean, "--print-prefix"])).resolve()
    suffix = ".exe" if sys.platform == "win32" else ""
    toolbin = prefix / "bin"
    leanc = toolbin / ("leanc" + suffix)
    real_lean = toolbin / ("lean" + suffix)
    env["PATH"] = str(toolbin) + os.pathsep + env.get("PATH", "")
    if sys.platform in {"linux", "darwin"}:
        var = "LD_LIBRARY_PATH" if sys.platform == "linux" else "DYLD_LIBRARY_PATH"
        search = [str(prefix/"lib/lean"), str(prefix/"lib")]
        if env.get(var):
            search.append(env[var])
        env[var] = os.pathsep.join(search)
    if not leanc.is_file() or not real_lean.is_file():
        parser.error("Lean's reported prefix lacks the matching lean/leanc binaries")

    output.mkdir(parents=True, exist_ok=False)
    env["LEAN_PATH"] = str(output)
    c = output / "FastCubeMachine.c"
    olean = output / "FastCubeMachine.olean"
    lib = output / ("FastCubeMachine" + LIB_SUFFIX[sys.platform])
    local_smoke = output / smoke.name
    shutil.copyfile(smoke, local_smoke)
    log_path = output / "native-build.log"
    receipt = {
        "format": 1, "complete": False, "platform": sys.platform, "machine": platform.machine(),
        "lean_version": version, "lean_commit": COMMIT, "closure_sha256": digest(manifest),
        "source_file": "src/FastCubeMachine.lean", "source_sha256": SOURCE,
        "builder_sha256": digest(Path(__file__)), "smoke_sha256": digest(local_smoke),
        "lean_executable_sha256": digest(real_lean), "leanc_sha256": digest(leanc),
        "compiler_version": "\n".join(line for line in probe([leanc, "--version"]).splitlines()
                                      if not line.startswith("InstalledDir:")),
        "library": lib.name, "commands": []
    }
    bundled_clang = toolbin / ("clang" + suffix)
    if bundled_clang.is_file():
        receipt["bundled_clang_sha256"] = digest(bundled_clang)
    receipt_path = output / "native-build.json"

    def save():
        receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    def execute(cmd):
        argv = [str(x) for x in cmd]
        # Keep the receipt portable, without recording private workstation paths.
        public = []
        for arg in argv:
            if arg == str(lean):
                arg = "lean"
            for base, label in [(output, "$OUT"), (bundle, "$BUNDLE"), (prefix, "$LEAN_PREFIX")]:
                arg = arg.replace(str(base), label)
            public.append(arg.replace("\\", "/"))
        proc = subprocess.run(argv, cwd=bundle, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT)
        transcript = proc.stdout.decode("utf-8", errors="replace")
        with log_path.open("a", encoding="utf-8") as f:
            f.write(json.dumps(public) + "\n" + transcript + f"\nexit={proc.returncode}\n")
        receipt["commands"].append({"argv": public, "exit": proc.returncode})
        save()
        if proc.returncode:
            raise RuntimeError(f"build command failed ({proc.returncode}): {transcript}")

    save()
    execute([lean, "-j1", "-DwarningAsError=true", "-R", source.parent,
             "-o", olean, "-c", c, source])
    flags = ["-O3", "-DLEAN_EXPORTING", "-shared"]
    if sys.platform != "win32":
        flags.append("-fPIC")
    execute([leanc, *flags, "-o", lib, c])
    execute([lean, "-j1", "-DwarningAsError=true", "--plugin=" + str(lib), "-R", output, local_smoke])
    receipt.update(complete=True, generated_c_sha256=digest(c), olean_sha256=digest(olean),
                   library_sha256=digest(lib), build_log_sha256=digest(log_path))
    save()
    print(f"Built and tested {lib}\nReceipt: {receipt_path}")


if __name__ == "__main__":
    main()
