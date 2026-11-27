"""Translate the signed C++ trace to literal Lean trees with kernel-checked summaries."""
import argparse
from dataclasses import dataclass
from pathlib import Path


@dataclass(slots=True)
class Node:
    upper: int
    size: int
    axis: str = ""
    left: "Node | None" = None
    right: "Node | None" = None

    def postfix(self):
        if not self.axis:
            yield str(self.upper)
        else:
            yield from self.left.postfix()
            yield from self.right.postfix()
            yield self.axis


def parse(records):
    kind, token = next(records).split()
    if kind == "L":
        return Node(int(token), 1)
    if kind != "S" or token not in {"0", "1", "2"}:
        raise ValueError((kind, token))
    high = parse(records)
    low = parse(records)
    return Node(max(low.upper, high.upper), low.size + high.size, "zuv"[int(token)], low, high)


def emit(roots, directory):
    namespace = "namespace Feedback.CubeCover.Recorded\n"
    end = "\nend Feedback.CubeCover.Recorded\n"
    chunks = []

    def term(tree):
        if tree.size <= 200:
            name = f"packet{len(chunks):04d}"
            tokens = ",".join(tree.postfix())
            chunks.append(f'def {name} : RecordedPiece where\n'
                          f'  tree := tracePacket% "{tokens}"\n'
                          f'  count := {tree.size}\n  worst := {tree.upper}\n  correct := by rfl\n')
            return name
        return f"(.merge .{tree.axis} {term(tree.left)} {term(tree.right)})"

    trees = [term(node) for node in roots]
    directory.mkdir(exist_ok=True, parents=True)
    imports = []
    name = "CertificateData"
    imports.append(f"import Feedback.Cube.{name}")
    (directory / f"{name}.lean").write_text(
        f"import Feedback.Cube.TraceFormat\n\n{namespace}\n" + "\n".join(chunks) + end,
        encoding="utf-8", newline="\n")
    source = ["\n".join(imports), namespace, "set_option maxRecDepth 16000",
              "set_option maxHeartbeats 0", "", "def output : Branch → RecordedPiece"]
    source += [f"  | .b{i} => {t}" for i, t in enumerate(trees)]
    source += ["", "def trees (b : Branch) : Trace ℤ := (output b).tree", "",
               "theorem leaf_count : " + " + ".join(f"(output .b{i}).count" for i in range(5)) +
               " = 96236 := by decide", "",
               "theorem maximum_record : " +
               "max (output .b0).worst (max (output .b1).worst (max (output .b2).worst " +
               "(max (output .b3).worst (output .b4).worst))) = -1099537 := by decide", "",
               "theorem checked (br : Branch) :",
               "    check (fun _ _ q => decide (q ≤ (-1099537 : ℤ))) br (roots br) (trees br) = true := by",
               "  apply check_of_statistics", "  change (statistics (output br).tree).2 ≤ _",
               "  rw [(output br).correct]", "  cases br <;> decide", "",
               "/-- Combines the fixed tree and the checked maximum with pointwise bounds",
               "for the literal leaves. The premise is the objective-specific numerical task. -/",
               "theorem fullCube_of_recorded_enclosures (F : Point → ℝ)",
               "    (enclosed : ∀ br, ForLeaves (fun b q => ∀ p, b.Contains p → F p ≤ decode q)",
               "      (roots br) (trees br)) (p : Point) (hp : InsideCube p) : F p ≤ -(1 / 1000000) := by",
               "  apply le_trans (fullCube_of_recorded_bounds trees F (-1099537) checked enclosed p hp)",
               "  norm_num [decode, scale]", end]
    (directory / "RecordedTrace.lean").write_text("\n".join(source), encoding="utf-8", newline="\n")
    print("summaries (leaf count, largest reported integer endpoint) by branch",
          [(r.size, r.upper) for r in roots])
    print(len(chunks), "packets;", len(imports), "independent source modules")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("trace", type=Path)
    cli.add_argument("destination", type=Path)
    args = cli.parse_args()
    with args.trace.open(encoding="ascii") as records:
        roots = [parse(records) for _ in range(5)][::-1]
        if next(records, None) is not None:
            raise ValueError("Trailing node after the five trees")
    emit(roots, args.destination)
