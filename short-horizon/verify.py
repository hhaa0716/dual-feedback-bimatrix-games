"""Recheck the released input tables, strategy certificates and analytic witnesses."""
from collections import Counter
from fractions import Fraction as Q
import gzip
import json
from pathlib import Path
import runpy
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
TARGET = Q(3967, 20000)


def read(name):
    return json.loads((ROOT / name).read_text(encoding="utf8"))


def matrix(encoded):
    denominator, numerators = encoded
    return [[Q(v, denominator) for v in row] for row in numerators]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b) if x and y)


def check_pair(game, profile, claimed):
    rows, cols = game
    x, y = [list(map(Q, profile[k])) for k in ("x", "y")]
    assert len(x) == len(rows) and len(y) == len(rows[0])
    assert sum(x) == sum(y) == 1 and min(x + y) >= 0
    a = [dot(row, y) for row in rows]
    b = [dot(x, col) for col in zip(*cols)]
    regrets = [max(a) - dot(x, a), max(b) - dot(y, b)]
    assert regrets == list(map(Q, claimed)) and max(regrets) <= TARGET


def replay():
    with gzip.open(ROOT / "data/matrices.json.gz", "rt", encoding="ascii") as f:
        games = {name: tuple(matrix(t) for t in pair) for name, pair in json.load(f).items()}
    native = read("results/bench-certs.json")
    extra = native["extended"]
    assert len(native["first"]) == 597 and len(games) == 663
    assert {n for n, r in native["first"].items() if r["stage"] == "cap"} == extra.keys()
    passes, caps = 0, 0
    for name, initial in native["first"].items():
        for record, limit in [(initial, 1), *((r, native["tmax"]) for r in extra.get(name, {}).values())]:
            stage, t, p = record["stage"], record["rounds"], record["certificate"]
            expected_calls = 2 if stage == "security" else 2 * t + 2 - (stage in {"primary", "pure"})
            assert 0 <= t <= limit and record["lp_calls"] == expected_calls
            if stage == "cap":
                assert t == limit and p is None
                caps += 1
            else:
                check_pair(games[name], p, [p["row_regret"], p["column_regret"]])
                passes += 1
    assert (passes, caps) == (610, 8)
    print(f"Native paths: {passes} exact output pairs; {caps} capped records passed bookkeeping checks.")

    line = read("linebench/certificates.json")
    assert len(line) == len(games) and {r["name"] for r in line} == games.keys()
    verified, panel = 0, Counter()
    for row in line:
        candidates = [row["security_minimizers"], row["fixed_first_row_lp"]]
        for schedule in ("k1half", "k1full", "k4half"):
            r = row[schedule]
            stage, t = r["stage"], r["round"]
            assert r["lp_calls"] == (2 if stage == "security" else 2*t+2-(stage in {"primary","pure","line"}))
            candidates.append(r["certificate"])
        unique = {json.dumps(p, sort_keys=True): p for p in candidates if p is not None}
        for p in unique.values():
            check_pair(games[row["name"]], p, p["regret"])
            verified += 1
        if row["set"] == "panel":
            panel[row["k1half"]["stage"]] += 1
            assert row["k1half"]["lp_calls"] <= 3
    assert panel == {"security": 14, "primary": 445, "line": 124, "pure": 14} and verified == 1480
    print(f"Line gate and controls: {verified} distinct strategy records on {len(games)} games.")


def main():
    if not __debug__:
        raise SystemExit("Rerun without Python's -O option to enable the exact assertions.")
    for script in ("obstruction/segment.py", "halfcycle/check_exact.py",
                   "linebench/linecounter/check_line_cycle.py"):
        subprocess.run([sys.executable, "-B", str(ROOT / script)], cwd=ROOT, check=True)
    seven = runpy.run_path(str(ROOT / "halfcycle/check_exact.py"))
    nine = runpy.run_path(str(ROOT / "linebench/linecounter/check_line_cycle.py"))
    board7 = [[seven["left"](seven["b"], seven[k])] + seven[k] for k in ("R", "C")]
    for folder, board in [("halfcycle", board7), ("linebench/linecounter", nine["physical_board"]())]:
        encoded = read(folder + "/game.json")
        assert board == [[[Q(v) for v in row] for row in encoded[k]] for k in ("R", "C")]
    native_wait = subprocess.check_output([sys.executable, "-B", str(ROOT / "obstruction/slow_anchor.py")], cwd=ROOT)
    assert json.loads(native_wait) == read("obstruction/slow_anchor_results.json")
    print("Slow-start primal and dual certificates, interval powers, and wait counts match.")
    robust = subprocess.check_output([sys.executable, "-B", str(ROOT / "obstruction/robust_slow.py")], cwd=ROOT)
    assert json.loads(robust)["5_by_4"]["line_gate_interval"] == ["4023/7990", "15977/22010"]
    print("The 5-by-4 example passes the interval and failed-precheck calculations.")
    window = subprocess.check_output([sys.executable, "-B", str(ROOT / "history/verify_windows.py"),
                                      "--game", str(ROOT / "linebench/linecounter/game.json")])
    assert json.loads(window) == read("history/windows.json")
    print("The nine-row history witnesses and three-round separation agree with the exact game.")
    guard = ROOT / "history/guard"
    for name in ("check.py", "audit_phases.py", "check_pure_segments.py", "secondary_feedback.py"):
        subprocess.run([sys.executable, "-B", str(guard / name)], cwd=guard, check=True)
    fixture = runpy.run_path(str(guard / "check.py"))["serialized_game"]()
    assert fixture == read("history/guard/game.json")
    small = runpy.run_path(str(ROOT / "history/row-pool/check.py"))
    small["check"]()
    stored = read("history/row-pool/game.json")
    assert stored == {k: [list(map(str,row)) for row in small[k]] for k in ("R","C")}
    profile = read("history/row-pool/cli-result.json")["certificate"]
    check_pair((small["R"],small["C"]), profile, profile["regret"])
    replay()


if __name__ == "__main__":
    main()
