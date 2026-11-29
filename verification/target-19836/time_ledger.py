"""Exact finite-horizon allowance and tensor-hat Lipschitz bounds."""
import argparse
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[1]
DEFAULT = Path(__file__).resolve().with_name("candidate.json")
BASE = Path(__file__).resolve().parent / "base"
Z = list(map(F, [".25",".5",".6875",".8125",".9375","1.0625","1.25","1.5","2","4"]))
V = list(map(F, [".25",".5",".6875",".8125","1","1.25","1.5","2","4"]))


def upper13(value):
    return F(-(-value*10**13 // 1),10**13)


def audit(file):
    data = json.loads(file.read_bytes())
    s, gamma = F(data["s"]), F(data["gamma"])
    assert F(data["mix"]) == 1
    eps = s / (1-s)
    k = 4*eps
    assert 1/s-F(5,4) < 4*k and k <= 1
    A = upper13(5*(F(1,5)-s)/4)
    B = upper13(F(1,5)-k*s)
    assert 0 < A < F(1,4) and 0 < B < F(1,5) and gamma > F(5,48)
    design = BASE / "design.json"
    ledger = BASE / "ledger.py"
    assert sha256(design.read_bytes()).hexdigest() == "de6158872359d948bc3e8281d1f769be63aee37c3d2f952110234e0c08b40488"
    assert sha256(ledger.read_bytes()).hexdigest() == "bf1fb215aeb5edc96687ecba712e9dce89a0f8eacf036398fbec8f737502f04f"
    coeffs = list(map(F, json.loads(design.read_bytes())["coeffs"]))
    shifts = [F(x,10**7) for x in data["shifts"]]
    assert len(shifts) == 22 + len(Z)*len(V)
    coeffs = [v + e for v,e in zip(coeffs,shifts[:22])]
    p,lp,lp2,q,lq,curv = runpy.run_path(str(ledger))["potential_bounds"](
        coeffs, [F(i,4) for i in range(4,9)], F(1,2), B)
    assert curv <= -2*gamma
    h = {(i,j):shifts[22+i*len(V)+j] for i in range(len(Z)) for j in range(len(V))}
    # On a rectangle the tensor hats interpolate the four corner coefficients.
    # Derivatives in each coordinate interpolate its two adjacent edge slopes.
    p += max(map(abs,h.values()))
    lz = max(abs((h[i+1,j]-h[i,j])/(Z[i+1]-Z[i])) for i in range(len(Z)-1) for j in range(len(V)))
    lv = max(abs((h[i,j+1]-h[i,j])/(V[j+1]-V[j])) for i in range(len(Z)) for j in range(len(V)-1))
    lp += max(lz,lv)
    lp2 += lv
    K = 3*2**72
    H, J, mu = F(1,2**36), F(1,64**20), F(1,2**30)
    assert (1+F(11,10)+72*F(7,10))/K < (5*H)**2
    err = (6*mu+360*H+450*J+F(16600,K)+3000*H+
           (12*A+24*B)*(H+J)+(16*p+12*q)*H+(48*lp+16*lq)*J+
           (180*lp2+48*q)*F(20,K))
    print(file.name, sha256(file.read_bytes()).hexdigest())
    print("A, B (rounded up)", A, B, "head (M,Lz,Lv)", p,lp,lp2)
    print("extra hat maximum and coordinate Lipschitz",max(map(abs,h.values())),lz,lv)
    print("curvature",curv,"required", -2*gamma)
    print("time error",err,float(err))
    assert err < F(55,10**9)
    return err


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser()
    parser.add_argument("record",nargs="?",type=Path,default=DEFAULT)
    audit(parser.parse_args().record)
