"""Check archived inputs and reports for the two finite interval certificates."""
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import re


def check_hashes(root):
    entries = (root / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    for entry in entries:
        expected, name = entry.split("  ", 1)
        if sha256((root / name).read_bytes()).hexdigest() != expected:
            raise ValueError(f"Corrupt frozen input or report: {root.name}/{name}")
    return len(entries)


def check():
    here = Path(__file__).resolve().parent
    scaled = here.parent / "target-19836"
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    counts = [check_hashes(root) for root in (here, scaled)]
    for root, s in [(here, F(3967, 20000)), (scaled, F(4959, 25000))]:
        assert F(json.loads((root / "candidate.json").read_text())["s"]) == s
    cap = -F(8, 10**8)
    binary = (here / "completed.log").read_text()
    fp_worst = F(re.search(r"binary binary64-nextafter, .* worst=(\S+) ", binary)[1])
    assert fp_worst < cap
    partition = (here / "completed-shards.log").read_text()
    completion = re.search(r"all fixed-point shards passed\. roots (\d+) nodes (\d+) leaves (\d+) largest upper bound (\S+)", partition)
    rows = re.findall(r"shard (\d+) initial (\d+) nodes (\d+) leaves (\d+) upper (\S+)", partition)
    assert sorted(int(row[0]) for row in rows) == list(range(12))
    assert all(sum(int(row[i]) for row in rows) == int(completion[i]) for i in (1, 2, 3))
    assert int(completion[1]) == 40960 and max(F(row[4]) for row in rows) == F(completion[4]) < cap
    ledger = (scaled / "totals.txt").read_text()
    summaries = re.findall(r"^(binary|integer) 80/80 roots \d+ nodes \d+ leaves max endpoint (\S+)", ledger, re.MULTILINE)
    assert {kind for kind, _ in summaries} == {"binary", "integer"}
    assert all(F(worst) < cap for _, worst in summaries)
    print(f"Frozen hashes: {counts[0]} (0.19835), {counts[1]} (0.19836). Both report pairs passed.")


if __name__ == "__main__":
    check()
