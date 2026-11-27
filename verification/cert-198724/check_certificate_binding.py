"""Bind the three certified representations of the published 0.19874 instance."""
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent / "cert-19874"
TARGET = F(9937, 50000)
BOUND = -F(1, 40000)
KNOTS = [F(4 + j, 4) for j in range(5)]
# In the potential basis documented by verify_transfer.py.  Zero terms are
# included: the specialized fixed-point implementation omits exactly these.
COEFFICIENTS = list(map(F, (
    "0", ".0051227", ".0014483", ".0143149", ".0106634", ".0122542",
    "0", "0", "0", "0", ".0069119", "0", "0", "0", "0", "0", "0",
    "-.0006494", "-.0055885", "-.0023507", "0", "0",
)))
PUBLISHED = [F(1, 5) - TARGET, BOUND, F(1), F(21, 20), F(13, 20),
             F(43, 25), F(1, 2), F(33, 200), *COEFFICIENTS]
# LF-normalized hash of the reviewed specialized evaluator, including the
# hard-coded A, B, 1/(12*gamma), gate, potentials and acceptance threshold.
FIXED_HASH = "c4130705684a61b33fe711118e5088e317bb34ccdb7e7b9aa3ae59293a186048"


def validate(design, binary_pairs, fixed_source):
    fields = [F(1, 5) - F(design["s"]), BOUND, F(design["slope"]),
              F(design["mid"]), F(design["ending"]), F(design["cap"]),
              F(design.get("width", "1/2")), F(design["gamma"]), *map(F, design["coeffs"])]
    if fields != PUBLISHED or list(map(F, design.get("knots", KNOTS))) != KNOTS:
        raise ValueError("The rational transfer design differs from the published instance.")
    # The binary64 reader accepts signed-int numerator/denominator pairs.
    # Require its original reduced pairs to avoid overflow before conversion.
    if binary_pairs != [(x.numerator, x.denominator) for x in PUBLISHED]:
        raise ValueError("The binary64 parameter file differs from the published instance.")
    if sha256(fixed_source.encode("utf-8")).hexdigest() != FIXED_HASH:
        raise ValueError("The specialized fixed-point source has changed; audit its formulas first.")


def read_inputs():
    design = json.loads((HERE / "transfer_19874.json").read_text(encoding="utf8"), parse_float=str)
    pairs = [tuple(map(int, line.split())) for line in
             (HERE / "binary_19874.txt").read_text(encoding="ascii").splitlines()]
    return design, pairs, (HERE / "cube_19874.cpp").read_text(encoding="utf8")


def check():
    validate(*read_inputs())


def test_mutations():
    design, pairs, source = read_inputs()
    validate(design, pairs, source)
    for index in range(len(pairs)):
        wrong_pairs = pairs.copy()
        n, d = pairs[index]
        wrong_pairs[index] = (n + 1, d)
        try:
            validate(design, wrong_pairs, source)
        except ValueError:
            continue
        raise AssertionError(f"Accepted a change in binary64 field {index}.")
    altered = [({**design, "s": "9936/50000"}, source),
               ({**design, "knots": [1, 1, 1, 1, 1]}, source),
               ({**design, "coeffs": ["0"] * 22}, source),
               (design, source.replace("target_den = 40000", "target_den = 39999"))]
    for wrong_design, wrong_source in altered:
        try:
            validate(wrong_design, pairs, wrong_source)
        except ValueError:
            continue
        raise AssertionError("Accepted a mutation of the transfer or fixed-point design.")
    print("Exact design binding passed; all 34 mutations rejected.")


if __name__ == "__main__":
    test_mutations()
