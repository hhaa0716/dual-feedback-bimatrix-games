"""Expand the published forest into kernel-reducible Lean proof obligations."""
import argparse
import gzip
import hashlib
from pathlib import Path
import tempfile

from emit_checked_forest import emit

HERE = Path(__file__).resolve().parent
TRACE_SHA = "afc933a43c0b1169c935ed90cc4c5584fb70b251e96643dd48b8b1f53b10c21a"


def generate(dest):
    raw = gzip.decompress((HERE / "cube-trace.txt.gz").read_bytes())
    if hashlib.sha256(raw).hexdigest() != TRACE_SHA:
        raise ValueError("trace checksum mismatch")
    with tempfile.TemporaryDirectory() as tmp:
        trace = Path(tmp) / "trace.txt"
        trace.write_bytes(raw)
        emit(trace, dest, per_tree=12, per_module=4)
    for source in (HERE / "initial").glob("*.lean"):
        (dest / source.name).write_bytes(source.read_bytes())
    finish = dest / "Finish.lean"
    text = finish.read_text(encoding="utf-8")
    finish.write_text(text.replace("import Feedback.Cube.Forest.", "import KernelForest."),
                      encoding="utf-8", newline="\n")
    files = sorted(dest.glob("CheckedPart*.lean"))
    leaves = sum(p.read_text(encoding="utf-8").count(".leaf (") for p in files)
    if (len(files), leaves) != (2903, 96236):
        raise ValueError((len(files), leaves))
    manifest = "".join(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.name}\n"
                       for p in [*files, finish])
    if manifest != (HERE / "GENERATED-SHA256.txt").read_text(encoding="ascii"):
        raise ValueError("generated Lean sources differ from the supplied hashes")
    print(f"Checked source manifests for {len(files)} proof modules and {leaves} leaves.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--dest", type=Path, default=HERE / "KernelForest")
    generate(cli.parse_args().dest)
