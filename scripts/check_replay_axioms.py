"""Compare a new 0.19835 Lean declaration log against the published axiom lists."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re


BUNDLE = Path(__file__).resolve().parents[1] / "formalization-19835"
HEADER = re.compile(r"^'([^'\r\n]+)' (?=depends on axioms|does not depend on any axioms)", re.M)
BODY = re.compile(r"(?:depends on axioms:\s*\[([^\[\]]*)\]|does not depend on any axioms)[ \t]*$", re.M)


def axiom_lists(path):
    text = path.read_text(encoding="utf-8")
    declarations = {}
    for header in HEADER.finditer(text):
        theorem = header[1]
        if theorem in declarations:
            raise ValueError(f"{path}: duplicate declaration record for {theorem}")
        body = BODY.match(text, header.end())
        if body is None:
            raise ValueError(f"{path}: malformed axiom record for {theorem}")
        names = [s.strip() for s in body[1].split(",")] if body[1] else []
        if any(not name or any(c.isspace() for c in name) for name in names):
            raise ValueError(f"{path}: malformed axiom name in {theorem}")
        duplicates = [name for name, count in Counter(names).items() if count > 1]
        if duplicates:
            raise ValueError(f"{path}: duplicate axioms in {theorem}: {', '.join(duplicates)}")
        declarations[theorem] = set(names)
    return declarations


def differences(expected, actual):
    for name in sorted(expected - actual):
        yield f"missing {name}"
    for name in sorted(actual - expected):
        yield f"unexpected {name}"


def compare(path):
    frozen = BUNDLE / "audit" / "theorems.txt"
    review = json.loads((BUNDLE / "audit" / "review.json").read_text(encoding="utf-8"))
    if hashlib.sha256(frozen.read_bytes()).hexdigest() != review["theorems_sha256"]:
        raise ValueError("the frozen declaration log differs from its published review digest")
    expected = axiom_lists(frozen)
    manifest = json.loads((BUNDLE / "closure.json").read_text(encoding="utf-8"))
    if set(expected) != set(manifest["theorems"]):
        raise ValueError("the frozen declarations differ from the bundle manifest")
    actual = axiom_lists(path)
    problems = [f"declaration: {issue}" for issue in differences(expected.keys(), actual.keys())]
    for theorem in expected.keys() & actual.keys():
        for issue in differences(expected[theorem], actual[theorem]):
            problems.append(f"{theorem}: {issue}")
    if problems:
        raise ValueError("\n".join(sorted(problems)))
    for theorem in manifest["theorems"]:
        print(f"{theorem}: all {len(actual[theorem])} axiom names match")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("theorems", type=Path, help="theorems.txt from the new replay directory")
    args = parser.parse_args()
    try:
        compare(args.theorems)
    except (OSError, ValueError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
