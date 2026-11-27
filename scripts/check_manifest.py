"""Check the distributed SHA256SUMS from any working directory."""
from hashlib import sha256
from pathlib import Path, PurePosixPath


def main():
    root = Path(__file__).resolve().parents[1]
    entries = (root / "SHA256SUMS").read_text(encoding="utf8").splitlines()
    seen = set()
    for line in entries:
        expected, name = line.split("  ", 1)
        rel = PurePosixPath(name)
        if (len(expected) != 64 or any(c not in "0123456789abcdef" for c in expected)
                or name in seen or rel.is_absolute() or ".." in rel.parts
                or "\\" in name or ":" in name):
            raise SystemExit(f"Invalid manifest line: {line!r}")
        seen.add(name)
        path = root / rel
        if not path.is_file():
            raise SystemExit(f"Missing file: {name}")
        if sha256(path.read_bytes()).hexdigest() != expected:
            raise SystemExit(f"SHA-256 mismatch: {name}")
    print(f"Verified {len(entries)} distributed files.")


if __name__ == "__main__":
    main()
