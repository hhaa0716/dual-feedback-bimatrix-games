"""Full-domain audit for native-kite clipped slopes at s=0.198620."""
from fractions import Fraction as F
import json
from math import factorial
from pathlib import Path
import subprocess
import tempfile

from check_certificate_binding import validate
from verify_transfer import potential_bounds

HERE = Path(__file__).resolve().parent
S = F(9931, 50000)
TARGET = -F(1, 100000)


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise ValueError(f"Review required for source marker {old}")
    return text.replace(old, new)


def audit(design):
    r = F(1, 5)
    s = S
    assert F(4, 21) <= s < r
    scale = F(7, 4)/(2-s/(1-s))
    slope_deficit = s*(F(1, 4)-s/(1-s))
    short = r-scale*s
    A = F(5, 4)*short + F(16, 15)*scale*slope_deficit
    B = short - F(4, 15)*scale*slope_deficit
    assert 0 <= A <= F(1, 4) and 0 <= B < r and 0 < scale <= 1
    gamma = F(design["gamma"])
    coeff = list(map(F,design["coeffs"]))
    knots = [F(4+j,4) for j in range(5)]
    MP,LP,LP2,MQ,LQ,curvature = potential_bounds(coeff,knots,F(1,2),B)
    assert gamma == F(33,200) and curvature <= -2*gamma, (curvature,gamma)
    K, ell = 3*2**56, 20
    T0,T1 = F(1,2**30),F(1,64**ell)
    mu = F(1,2**24)
    root = F(15, 2**30)
    assert sum(F(7,10)**i/factorial(i) for i in range(4)) > 2
    assert sum(F(11,10)**i/factorial(i) for i in range(6)) > 3
    assert (1+F(11,10)+56*F(7,10))/K < root**2
    trajectory = 360*T0 + 450*T1 + F(600+800*ell,K) + 600*root
    moments = 6*mu + (12*A+24*B)*(T0+T1)
    potentials = (16*MP+12*MQ)*T0+(48*LP+16*LQ)*T1+(180*LP2+48*MQ)*ell/K
    total = trajectory+moments+potentials
    assert total < -TARGET
    print(f"s={s}, kappa={scale}, A={A}, B={B}",flush=True)
    print(f"curvature={curvature}, gamma={gamma}",flush=True)
    print(f"full-input analytic error < {float(total):.14g}; "
          f"positive slack={-TARGET-total}",flush=True)
    return A,B


def run():
    design = json.loads((HERE/"transfer_19874.json").read_text(encoding="utf8"))
    rows = [tuple(map(int,line.split())) for line in
            (HERE/"binary_19874.txt").read_text(encoding="utf8").splitlines()]
    fixed = (HERE/"cube_19874.cpp").read_text(encoding="utf8")
    validate(design, rows, fixed)
    A,B = audit(design)
    rows[:2] = [(q.numerator,q.denominator) for q in (F(1,5)-S,TARGET)]
    fixed = replace_once(fixed,"c(17373969,8021600000), qb=c(18,10027)",
                         f"c({A.numerator},{A.denominator}), qb=c({B.numerator},{B.denominator})")
    fixed = replace_once(fixed,"constexpr int N = 12","constexpr int N = 24")
    fixed = replace_once(fixed,"target_den = 40000","target_den = 100000")
    binary = (HERE/"binary_19874.cpp").read_text(encoding="utf8")
    binary = replace_once(binary,
        "  A r2 = 10*d/(7+15*d);\n  A r1 = r2+d*(33+35*d)/(16*(7+15*d));",
        """  A s=A(q(1,5))-d, scale=7*(1-s)/(4*(2-3*s));
  A shortfall=A(q(1,5))-scale*s;
  A deficit=s*(A(q(1,4))-s/(1-s));
  A r1=A(q(5,4))*shortfall+scale*16*deficit/15;
  A r2=shortfall-scale*4*deficit/15;""")
    with tempfile.TemporaryDirectory(prefix="native-kite-") as tmp:
        dest = Path(tmp)
        cfg = dest/"config.txt"
        cfg.write_text("".join(f"{n} {d}\n" for n,d in rows))
        for stem,source,flags,args in (
            ("fixed",fixed,["-ftrapv"],[]),
            ("binary64",binary,["-fno-fast-math","-ffp-contract=off"],[cfg])):
            cpp = dest/(stem+".cpp")
            exe = dest/(stem+".exe")
            cpp.write_text(source,encoding="utf8")
            subprocess.run(["g++","-std=c++17","-O2",*flags,cpp,"-o",exe],check=True)
            subprocess.run([exe,*args],check=True)
    print("Both complete cube covers and the analytic ledger passed.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    run()
