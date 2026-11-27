"""Repeat the paired LP comparisons from saved TS strategies without requiring CPLEX."""
import csv
import json

from compare import ROOT, compare_case, load_games, profile


def main():
    directory = ROOT / "results/fis_ts001"
    public = {name: (R, C) for name, R, C, _ in load_games()}
    saved = json.loads((directory / "strategies.json").read_text(encoding="utf-8"))
    with (directory / "paired.csv").open(encoding="utf-8-sig", newline="") as f:
        rows = {r["game"]:r for r in csv.DictReader(f)}
    for d in saved:
        R, C = public[d["game"]]
        p = profile(R, C, d["before"]["x"], d["before"]["y"])
        new, _ = compare_case(d["game"], R, C, d["baseline"], d["start"], p, "", 3)
        for key in ["base_eps","direct_eps","paper_before_eps","paper_after_eps"]:
            assert abs(new[key] - float(rows[d["game"]][key])) < 1e-8
        print(d["game"], "OK", new["paper_after_eps"])


if __name__ == "__main__":
    main()
