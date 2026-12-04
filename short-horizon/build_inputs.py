"""Recreate the portable rational matrix fixtures from the published panel generators."""
import gzip
import json
from fractions import Fraction
from math import lcm
from pathlib import Path

from linebench.run import structured
from panels import cases


def integer_table(values):
    rows = [[Fraction(v) for v in row] for row in values]
    denominator = lcm(*(v.denominator for row in rows for v in row))
    return [denominator, [[int(v * denominator) for v in row] for row in rows]]


if __name__ == "__main__":
    root = Path(__file__).resolve().parent
    games = {name: [integer_table(R), integer_table(C)]
             for name, group, R, C in [*cases(), *structured()]}
    if len(games) != 663:
        raise ValueError("Expected the 597 base and 66 additional inputs")
    packed = json.dumps(games, separators=(",", ":")).encode("ascii")
    target = root / "data" / "matrices.json.gz"
    with target.open("wb") as output:
        with gzip.GzipFile(filename="", fileobj=output, mode="wb", mtime=0) as stream:
            stream.write(packed)
    print(f"Serialized {len(games)} exact input pairs to {target.name}.")
