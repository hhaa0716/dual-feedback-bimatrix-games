"""Exact boundary-point comparisons for the published 0.198530 certificate.

Run beside cube.cpp, binary.cpp and binary.cfg, or pass their directory with
--source.  The scalar expression follows the printed formulas.  Both interval
programs must enclose separately the scalar before subtracting the head gain
and the head gain itself.  The complete box proofs are run by replay.py.
"""
import argparse
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import os
import random
import shutil
import subprocess
import tempfile


def pos(t):
    return max(F(0), t)


def paper_values(z, u, v, slab, refined):
    f = min(F(43, 25), 1 + pos(z-F(7, 8)) - F(7, 20)*pos(z-F(11, 10)))
    a0, a1 = (v + f*u - 2*f)/2, (v - f*u)/2
    endpoints = [pos(((24-i)*a0 + i*a1)/24) for i in range(25)]
    trap = sum((x+y for x, y in zip(endpoints, endpoints[1:])), F(0))/(16*24)
    d = pos(v-u)
    w = d/(4*v)
    k = w*(2-3*w)/(12*F(33, 200))
    tail = d*d*((1+w)**2 + (1-4*w)*(1+k))/(64*((1-w)**2 - w*w*k))
    F0 = (f*u-v)/8 + (3*(v+f*u)**2 + pos(v+f*u-2*f)**2 - 4*pos(v-f*u)**2)/(64*f)
    F0 += trap + tail - (f*u*u + v*v)/10
    lam = f/8 + (3*(v+f*z) + pos(v+f*z-2*f) + 4*pos(v-f*z))/32
    lam += -pos(v-z)/8 - f*z/5 + f*min(1,8*pos(z-F(7,8)))*(1+min(1,4*pos(v-z)))/128
    P = F("-.0427485")*(z-v) - F(".0013913") - F(".0031323")*(z-1)
    P += F(".0454358")*pos(z-1) + F(".0159892")*pos(z-F(5,4))
    P += F(".0069119")*pos(v-1) - F(".0543551")*pos(v-F(5,4))
    def spline(t):
        return pos(v-t+F(1,4))**2 - pos(v-t-F(1,4))**2
    Q = F(".0168372") + F(".0120799")*(v-1) - F(".005266")*spline(1)
    Q -= F(".0013165")*spline(F(5,4)) + F(".0070612")*spline(F(3,2))
    var = F(5,1536) if slab<=1 else 5*f/6144
    if refined:
        var = min(var, F(5,162)*pos((u+v)/2-F(1,4))**3)
    A = F(682393773789,257615340160000)
    B = F(515628573789,322019175200000)
    raw = F0 - (lam+P)*(u-z) - (F(1,8)-v/80+Q)*(z-v)
    raw += var/(1-5*B) + A*(f*u+v)/2 + B*(f*u*u+v*v)/2
    start, span, m = 3*(v-f*u)/8, 3*f*u/4, 3*f/4
    edges = [start + span*i/32 for i in range(33)]
    gap = low = high = F(0)
    for left, right in zip(edges, edges[1:]):
        a_low = max(0, (left-start)/4, m-4*(edges[-1]-left))
        a_high = min(m, 4*(right-start), m-(edges[-1]-right)/4)
        # Force Fraction zeros so that 3*d_low/4 etc. stay rational.
        d_low, d_high = max(F(0),left), max(F(0),right)
        e, q = max(F(0),a_low-d_high), max(F(0),d_low-a_high)
        gap += max(e,q)
        low += min(3*d_low/4,5*e/4)
        high += min(3*F(a_low)/4,5*q/4)
    scale, b = F(80147,80252), F(79412,400735)
    gain = 2*u/96*((1-scale)*gap + scale*b*min(low,high))
    if type(raw) is not F or type(gain) is not F:
        raise ArithmeticError("Scalar comparison must remain rational")
    return raw, gain


def cases():
    # Test gate, variance, spline, and partition boundaries on both sides.
    eps = F(1, 10000)
    levels = {F(1,4), F(4)}
    for z in (F(3,4), F(7,8), F(1), F(11,10), F(5,4), F(121,65), F(15,8), F(2)):
        levels.update((z-eps,z,z+eps))
    pairs = [(F(1,4),F(1,4)), (F(4),F(4)), (F(4),F(1,4)), (F(1,4),F(4)),
             (F(1),F(1)), (F(3,4),F(5,4)-eps), (F(3,4),F(5,4)), (F(3,4),F(5,4)+eps)]
    pts = {(z,u,v) for z,(u,v) in product(levels,pairs)}
    pts.add((F("1.51"),F("1.53"),F("1.38")))
    rng = random.Random(198530)
    pts.update(tuple(F(rng.randint(25,400),100) for _ in range(3)) for _ in range(64))
    data = []
    for z,u,v in sorted(pts):
        cuts = [F(3,4),F(7,8),F(1)]
        slab = next((i for i,cut in enumerate(cuts) if z<=cut),3)
        refined = slab==0 and u+v<=2
        modes = {(slab,refined)}
        if refined:
            modes.add((0,False))   # whole-box envelope can be coarser at the center
        if z in cuts:
            modes.add((slab+1,False))
        # In slabs >= 2 both expressions are identical; map each program's
        # final (purely geometric) separator as in its actual initialization.
        for br,sm in sorted(modes):
            if br==3:
                bfix = 3 + int(z>F(15,8))
                bflt = 3 + int(z>2)
            else:
                bfix = bflt = br
            data.append((z,u,v,bfix,bflt,sm))
    return pts, data


def run_interval(source, tmp, name, body, rows):
    cpp = name + ".cpp"
    shutil.copyfile(source / cpp, tmp / cpp)
    probe = tmp / ("probe_" + cpp)
    probe.write_text('#define main verifier_main\n#include "' + cpp + '"\n#undef main\n' + body, encoding="utf-8")
    exe = tmp / (name + (".exe" if os.name == "nt" else ""))
    flags = ["-ftrapv"] if name=="cube" else ["-fno-fast-math", "-ffp-contract=off", "-frounding-math"]
    subprocess.run(["g++","-std=c++17","-O2",*flags,str(probe),"-o",str(exe)], check=True)
    args = [str(source / "binary.cfg")] if name=="binary" else []
    input_data = []
    for z,u,v,bi,bf,sm in rows:
        numbers = [val for t in (z,u,v) for val in (t.numerator,t.denominator)]
        numbers += [bi if name=="cube" else bf, int(sm)]
        input_data.append(" ".join(map(str,numbers))+"\n")
    proc = subprocess.run([str(exe),*args], input="".join(input_data),text=True,capture_output=True,check=True)
    return [line.split() for line in proc.stdout.splitlines()]


FIXED = r"""
int main() {int a,b,c,d,e,f,br,refined;
  while(cin>>a>>b>>c>>d>>e>>f>>br>>refined) {
    array<V,3> x{cn(a,b),cn(c,d),cn(e,f)};
    V raw=calc(x,br,24,refined).v, g=gain(x);
    cout<<raw.l<<" "<<raw.h<<" "<<g.l<<" "<<g.h<<"\n";
  }
}
"""
BINARY = r"""
int main(int argc,char **argv) {int a,b,c,d,e,f,br,refined;
  auto cfg=read_config(argv[1]);
  while(scanf("%d%d%d%d%d%d%d%d",&a,&b,&c,&d,&e,&f,&br,&refined)==8) {
    array<I,3> x{q(a,b),q(c,d),q(e,f)};
    I raw=evaluate(x,br,refined,cfg).f, g=common_gain(x,cfg);
    printf("%.17g %.17g %.17g %.17g\n",raw.lo,raw.hi,g.lo,g.hi);
  }
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=Path(__file__).resolve().parent)
    source = parser.parse_args().source.resolve()
    pts, rows = cases()
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        fixed = run_interval(source,tmp,"cube",FIXED,rows)
        binary = run_interval(source,tmp,"binary",BINARY,rows)
    if len(fixed)!=len(rows) or len(binary)!=len(rows):
        raise ValueError("Missing comparison rows")
    for case, ints, floats in zip(rows,fixed,binary):
        z,u,v,br,_,refined = case
        raw, gain = paper_values(z,u,v,br,refined)
        for bounds in ([F(int(t),2**40) for t in ints], [F.from_float(float(t)) for t in floats]):
            rlo,rhi,glo,ghi = bounds
            if not(rlo <= raw <= rhi and glo <= gain <= ghi):
                raise ValueError((case,bounds,raw,gain))
    print(f"0.198530: {len(pts)} points, {len(rows)} point/branch cases, two separate enclosures per solver passed.")


if __name__ == "__main__":
    main()
