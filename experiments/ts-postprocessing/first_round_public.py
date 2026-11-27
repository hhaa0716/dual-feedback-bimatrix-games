"""Actual cold-start first iteration, without seeding from an external solver."""
import json
import sys
from statistics import median
from compare import ROOT, load_games

sys.path.insert(0, str(ROOT / "original_control"))
from control import run_first_round


if __name__ == "__main__":
    out = {}
    for name, R, C, _ in load_games():
        run_first_round(R, C)
        samples = [run_first_round(R, C) for _ in range(15)]
        out[name] = samples[-1]
        out[name]["total_ms_median_15"] = median(s["total_ms"] for s in samples)
        print(name, out[name]["stage"], out[name].get("oriented_regrets"))
    (ROOT/"recomputed").mkdir(exist_ok=True)
    (ROOT/"recomputed/first_round_public.json").write_text(json.dumps(out, indent=1), encoding="utf-8")
