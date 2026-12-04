"""Replay the 597 public games and the hard LP budgets on the rotating example.

Run from a release checkout with the NumPy and SciPy versions in short-horizon/README.md.
Pass --repo to use a different checkout, and --output to save a JSON receipt.
"""
import argparse
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

import numpy as np
import scipy
import scipy.optimize


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def base_panel(directory, calls):
    from linebench.run import gated, normal_form
    from panels import cases
    from solve_game import verify
    from solver import security

    rows = json.loads((directory / "linebench/certificates.json").read_text(encoding="utf8"))
    saved = {row["name"]: row["k1half"] for row in rows if row["set"] == "panel"}
    histogram = Counter()
    exits = Counter()
    seen = set()
    for name, _, row_matrix, col_matrix in cases():
        start = calls[0]
        require(name not in seen, f"Duplicate panel identifier: {name}")
        seen.add(name)
        row, col = normal_form(row_matrix), normal_form(col_matrix)
        initial = (*security(np.asarray(row, dtype=float)), *security(np.asarray(col, dtype=float).T))
        result = gated(row, col, 1, Fraction(1, 2), 4, initial, lp_cap=9, history_window=4)
        require(result == saved[name], f"Result differs from the released first-round run on {name}")
        count = calls[0] - start
        require(count == result["lp_calls"], f"LP counter disagrees with physical calls on {name}")
        verify(row, col, result["certificate"])
        histogram[count] += 1
        exits[result["stage"]] += 1
    require(saved.keys() == seen and len(seen) == 597, "Base panel membership differs")
    require(histogram == {2:14, 3:583}, "Unexpected LP count histogram")
    return {"games":len(seen), "physical_lp_counts":dict(sorted(histogram.items())),
            "exits":dict(sorted(exits.items()))}


def transposed(matrix):
    return [list(col) for col in zip(*matrix)]


def cli_boundary(directory, calls):
    cli = directory / "solve_game.py"
    fixture = directory / "linebench/linecounter/game.json"
    original = json.loads(fixture.read_text(encoding="utf8"))
    outcomes = []
    paired = {}
    with TemporaryDirectory() as tmp:
        temporary = Path(tmp)
        flipped = temporary / "swapped.json"
        flipped.write_text(json.dumps({"R": transposed(original["C"]),
                                       "C": transposed(original["R"])}), encoding="utf8")
        for label, game in (("original", fixture), ("swapped", flipped)):
            for window in (0, 3, 4, 8):
                for cap in (8, 9):
                    out = temporary / "result.json"
                    argv = [str(cli), str(game), "--history-window", str(window),
                            "--max-lps", str(cap), "--output", str(out)]
                    start = calls[0]
                    with patch.object(sys, "argv", argv):
                        runpy.run_path(str(cli), run_name="__main__")
                    entry = json.loads(out.read_text(encoding="utf8"))
                    got = entry["certificate"]
                    require(entry["lp_calls"] == calls[0]-start == cap, "Budget/call mismatch")
                    expect_hit = cap == 9 and window >= 4
                    require(bool(got) == expect_hit, f"Unexpected result for {label}, {window}, {cap}")
                    outcomes.append({"orientation":label,"window":window,"lp_calls":cap,
                                     "stage":entry["stage"],"certified":bool(got)})
                    if expect_hit:
                        raw = subprocess.check_output([sys.executable, "-I", "-S", "-B", str(cli),
                                                       str(game), "--verify", str(out)], text=True)
                        require(json.loads(raw) == {"status":"verified","regret":got["regret"]},
                                "Independent verify command failed")
                        if label == "original":
                            paired[window] = got
                        else:
                            forward = paired[window]
                            require(got["x"] == forward["y"] and got["y"] == forward["x"]
                                    and got["regret"] == list(reversed(forward["regret"])),
                                    "Transpose does not swap the returned strategies")
    return {"runs":outcomes, "nine_call_regrets":paired[4]["regret"]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    directory = (args.repo / "short-horizon").resolve()
    sys.path.insert(0, str(directory))
    real_linprog = scipy.optimize.linprog
    calls = [0]
    def measured(*pos, **kw):
        calls[0] += 1
        return real_linprog(*pos, **kw)
    # Install the wrapper before the solver imports linprog into its own modules.
    with patch.object(scipy.optimize, "linprog", measured):
        panel = base_panel(directory, calls)
        nine = cli_boundary(directory, calls)
    out = {"scipy":scipy.__version__, "numpy":np.__version__,
           "panel":panel, "rotating_example":nine, "total_physical_lp_calls":calls[0]}
    encoded = json.dumps(out, indent=2) + "\n"
    if args.output:
        args.output.write_bytes(encoded.encode("utf8"))
    print(encoded, end="")


if __name__ == "__main__":
    main()
