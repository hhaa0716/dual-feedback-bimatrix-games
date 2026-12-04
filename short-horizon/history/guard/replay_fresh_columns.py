"""Count physical LPs for the eleven-row fresh-column example and its transpose."""
import argparse
import json
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

import numpy
import scipy
import scipy.optimize


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def replay(repository, game, references=False):
    cli = (repository / "short-horizon/solve_game.py").resolve()
    sys.path.insert(0, str(cli.parent))
    data = json.loads(game.read_text(encoding="utf8"))
    check(len(data["R"]) == 11 and len(data["R"][0]) == 10, "Unexpected fixture size")
    flipped = {"R": list(zip(*data["C"])), "C": list(zip(*data["R"]))}
    original_linprog = scipy.optimize.linprog
    count = 0
    def linprog(*args, **kwargs):
        nonlocal count
        count += 1
        return original_linprog(*args, **kwargs)
    rows, certificates, secondary, reference_pair_certificates = [], {}, {}, {}
    settings = [(window, fresh, False, False, cap)
                for fresh in (False, True) for window in (0, 4) for cap in (4, 5)]
    if references:
        additional = [(False, False, False, 6), (False, True, False, 4), (False, True, False, 5),
                      (False, True, False, 6), (True, True, False, 5), (True, True, False, 6),
                      (False, False, True, 3), (False, False, True, 4),
                      (False, True, True, 4), (True, True, True, 6)]
        settings.extend((window, *test) for window in (0, 4) for test in additional)
    with patch.object(scipy.optimize, "linprog", linprog), TemporaryDirectory() as tmp:
        work = Path(tmp)
        swapped = work / "swapped.json"
        swapped.write_text(json.dumps(flipped), encoding="utf8")
        for orientation, fixture in (("original", game), ("swapped", swapped)):
            for window, fresh, reference, same_round, cap in settings:
                out = work / "result.json"
                argv = [str(cli), str(fixture), "--history-window", str(window), "--max-lps",
                        str(cap), "--output", str(out)]
                if fresh:
                    argv.append("--fresh-columns")
                if reference:
                    argv.append("--reference-history")
                if same_round:
                    argv.append("--reference-pair")
                before = count
                with patch.object(sys, "argv", argv):
                    runpy.run_path(str(cli), run_name="__main__")
                entry = json.loads(out.read_text(encoding="utf8"))
                cert = entry["certificate"]
                if same_round and cap >= 4:
                    stage, expected_calls, round_number = "reference_pair", 4, 1
                elif fresh and cap >= 5:
                    stage, expected_calls, round_number = "fresh_column", 5, 2
                elif reference and cap >= 6:
                    stage, expected_calls, round_number = "reference_history", 6, 2
                else:
                    stage, expected_calls, round_number = "cap", cap, None
                check(count - before == entry["lp_calls"] == expected_calls, f"Call count differs: {argv}")
                check(entry["stage"] == stage and bool(cert) == (stage != "cap"), f"Incorrect acceptance: {argv}")
                rows.append(dict(orientation=orientation, fresh_columns=fresh, history_window=window,
                                 lp_calls=expected_calls, round=entry["round"], stage=entry["stage"]))
                if references:
                    rows[-1].update(reference_history=reference, reference_pair=same_round, cap=cap)
                if cert:
                    check(entry["round"] == round_number, "Unexpected acceptance round")
                    receipt = subprocess.check_output(
                        [sys.executable, "-I", "-S", "-B", str(cli), str(fixture), "--verify", str(out)],
                        text=True)
                    check(json.loads(receipt) == {"status": "verified", "regret": cert["regret"]},
                          "Separate stdlib verification failed")
                    target = {"reference_pair": reference_pair_certificates,
                              "reference_history": secondary, "fresh_column": certificates}[stage]
                    target[orientation, window] = cert
    forward = certificates["original", 0]
    reverse = certificates["swapped", 0]
    check(forward == certificates["original", 4] and reverse == certificates["swapped", 4],
          "The history gate changed the returned fresh-column certificate")
    check(forward["x"] == reverse["y"] and forward["y"] == reverse["x"] and
          forward["regret"] == list(reversed(reverse["regret"])), "Swapped strategies differ")
    check(forward["x"] == ["0", "0", "14/107", "93/107"] + ["0"]*7
          and forward["y"] == ["0"]*8 + ["1", "0"]
          and forward["regret"] == ["0", "847/5350"], "Different rational witness")
    result = {"scipy": scipy.__version__, "numpy": numpy.__version__,
              "original_certificate": forward, "runs": rows, "total_physical_lp_calls": count}
    if references:
        positive, swapped = secondary["original", 0], secondary["swapped", 0]
        check(positive == secondary["original", 4] and swapped == secondary["swapped", 4],
              "Reference result changed with primary history window")
        check(positive["x"] == swapped["y"] and positive["y"] == swapped["x"]
              and positive["regret"] == list(reversed(swapped["regret"])), "Reference transpose mismatch")
        result["reference_certificate"] = positive
        pair, swapped_pair = reference_pair_certificates["original", 0], reference_pair_certificates["swapped", 0]
        check(pair == reference_pair_certificates["original", 4]
              and swapped_pair == reference_pair_certificates["swapped", 4], "Same-round certificate changed")
        check(pair["regret"] == ["21/200", "29/200"], "Unexpected same-round regret")
        check(pair["x"] == swapped_pair["y"] and pair["y"] == swapped_pair["x"]
              and pair["regret"] == list(reversed(swapped_pair["regret"])), "Same-round transpose mismatch")
        result["same_round_certificate"] = pair
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--game", type=Path, default=Path(__file__).with_name("game.json"),
                        help="11-by-10 JSON fixture")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--also-reference", action="store_true",
                        help="Include six-call reference history, disabled, and combined controls")
    args = parser.parse_args()
    report = json.dumps(replay(args.repo, args.game, args.also_reference), indent=2) + "\n"
    if args.output:
        args.output.write_bytes(report.encode("utf8"))
    print(report, end="")
