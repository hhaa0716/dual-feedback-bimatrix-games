"""Check the exact local Lean sources pinned by this resource project."""

from __future__ import annotations

import csv
import hashlib
from pathlib import Path


def main() -> None:
    resource = Path(__file__).resolve().parent
    manifest = resource / "verification" / "source-sha256.tsv"
    problems = []
    count = 0
    with manifest.open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            count += 1
            path = resource / row["path"]
            if not path.is_file():
                problems.append(f"{row['module']}: source is missing")
                continue
            actual = hashlib.sha256(path.read_bytes()).hexdigest()
            if actual != row["sha256"]:
                problems.append(f"{row['module']}: source fingerprint differs")
    if problems:
        raise SystemExit("\n".join(problems))
    print(f"Verified {count} local Lean sources.")


if __name__ == "__main__":
    main()
