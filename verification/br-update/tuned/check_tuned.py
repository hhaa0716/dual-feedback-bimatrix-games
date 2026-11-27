"""Independently verify the rational parameters, potentials, curvature and error ledger.

Run inside a certificate directory with ``python check_tuned.py``. The three
inputs can also be named explicitly with --design, --config and --cube.
Requires Python 3.10 or newer and only the standard library.
"""
import argparse
import ast
from fractions import Fraction as F
from itertools import pairwise
from pathlib import Path
from hashlib import sha256
from math import factorial
import json
import re
import operator


def positive(x):
    return max(F(0),x)


def shared_separator(cpp, binary, s, scale):
    """Bind the two-half scale sum, and check the extremal coefficients exactly."""
    fixed='return cn(2,3*32)*h*((one-kk)*scale_loss+kk*b*mn(low_half,high_half));'
    floating='return q(2,3*n)*h*((I(1)-scale)*normal+b*scale*pmin(small,large));'
    assert (fixed in cpp)==(floating in binary)
    if fixed not in cpp:
        return
    sequences=(
        (cpp,['for (int i=0;i<32;i++)',
              'low_half=low_half+mn(cn(3,4)*blo,cn(5,4)*aminus);',
              'high_half=high_half+mn(cn(3,4)*alo,cn(5,4)*bminus);',
              'scale_loss=scale_loss+interval_max(aminus,bminus);',fixed]),
        (binary,['I b=q(4,5)*(q(1,5)-d)*recip(q(4,5)+d);',
                 'I scale= q(7,4)*recip(I(2)-q(5,4)*b);','constexpr int n=32;',
                 'for(int k=0;k<n;k++)','small=small+pmin(v*bl,q(5,4)*ab);',
                 'large=large+pmin(v*al,q(5,4)*ba);','normal=normal+pmax(ab,ba);',floating])
    )
    for source, statements in sequences:
        ordered=[source.index(statement) for statement in statements]
        assert ordered==sorted(ordered)
    r=F(1,5); b=s*(1-r)/(1-s)
    assert scale*(2-b/(1-r))==F(7,4)
    # Let m=min(A,B). On A>=B in the lower half eta<=1/2, the
    # two linear support costs after removing 5m/4 are bounded below by
    # 5(A-B)/4 and 3B/4. For A<B the claimed lower bound is zero.
    assert 1/(1-r)==F(5,4) and 1/F(1,2)-1/(1-r)==F(3,4)
    assert r<=F(1,2)<=1-r and 0<b<=r
    print('Both solvers bind the same separator across the 32 head panels.')


def cpp_expression(source):
    """Parse the small C++ arithmetic-expression grammar used for the two potentials."""
    operations = {ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul}
    functions = {'c': F, 'sq': lambda x: x*x, 'pos': positive, 'mn': min}

    def parse(node):
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return lambda z, v: node.value
        if isinstance(node, ast.Name) and node.id in ('z', 'b'):
            return (lambda z, v: z) if node.id == 'z' else (lambda z, v: v)
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            val = parse(node.operand)
            return lambda z, v: -val(z, v)
        if isinstance(node, ast.BinOp) and type(node.op) in operations:
            lhs, rhs = parse(node.left), parse(node.right)
            op = operations[type(node.op)]
            return lambda z, v: op(lhs(z, v), rhs(z, v))
        if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
                and node.func.id in functions and not node.keywords):
            fn, args = functions[node.func.id], [parse(a) for a in node.args]
            return lambda z, v: fn(*(a(z, v) for a in args))
        raise ValueError(f'Unexpected C++ arithmetic: {ast.dump(node)}')

    return parse(ast.parse(source, mode='eval').body)


def check(path, cfg_path, cpp_path, chord=None, binary_path=None):
    d=json.loads(path.read_text())
    s=F(d['s']); cf=list(map(F,d['coeffs']))
    slope,mid,ending,cap,gamma=[F(d[n]) for n in ('slope','mid','ending','cap','gamma')]
    assert len(cf)==22 and 0<=slope<=1 and 0<=ending<=1 and F(7,8)<mid<4
    assert 1<cap<=F(9,5) and gamma>F(1,48) and F(4,21)<=s<F(1,5)
    knots=[F(i,4) for i in range(4,9)]
    assert list(map(F,d.get('knots',knots)))==knots and F(d.get('width','0.5'))==F(1,2)
    raw=cfg_path.read_text().splitlines()
    cfg=[F(*map(int,line.split())) for line in raw]
    assert cfg==[F(1,5)-s,-F(1,100000),slope,mid,ending,cap,F(1,2),gamma,*cf]
    assert all(abs(int(a))<2**31 and 0<int(b)<2**31 for a,b in (line.split() for line in raw))
    ell=F(1,4); R=F(4)

    def p(z,v):
        basis=[z-v,1,z-1,0,0,*[positive(z-i) for i in knots],*[positive(v-i) for i in knots],positive(v-z),min(1,4*positive(v-z)),*([0]*5)]
        return sum(a*b for a,b in zip(basis,cf))

    zcuts=sorted({ell,R,*knots,*[i-ell for i in [ell,R,*knots] if ell<i-ell<R]})
    def vcuts(z):
        return sorted({ell,R,*knots,*[v for v in [z,z+ell] if ell<v<R]})

    mp=max(abs(p(z,v)) for z in zcuts for v in vcuts(z))
    lz=lv=F(0)
    for a,b in pairwise(zcuts):
        z=(a+b)/2
        for l,r in pairwise(vcuts(z)):
            v=(l+r)/2
            h=min((b-a)/4,(r-l)/4)
            lz=max(lz,abs((p(z+h,v)-p(z,v))/h))
            lv=max(lv,abs((p(z,v+h)-p(z,v))/h))
    lp=max(lz,lv)

    def q(v):
        return cf[3]+cf[4]*(v-1)+sum(w*(positive(v-i+ell)**2-positive(v-i-ell)**2) for w,i in zip(cf[17:],knots))

    rem=s*(ell-s/(1-s)); scale=F(7,4)/(2-s/(1-s)); short=F(1,5)-scale*s
    choices={'full':R,'short':1/s-F(5,4)}
    cpp=cpp_path.read_text(encoding='utf8') if cpp_path else ''
    def transferred(chord):
        end=choices[chord]
        cost=scale*rem/(end-ell)
        return F(5,4)*short+end*cost,short-cost
    if chord is None:
        def written(c):
            u,v=transferred(c)
            return f'D qa = c({u.numerator},{u.denominator}), qb=c({v.numerator},{v.denominator});' in cpp
        matches=[c for c in choices if written(c)]
        assert len(matches)==1, 'The fixed certificate must bind a verified slope chord.'
        chord=matches[0]
    A,B=transferred(chord)
    assert 0<A<ell and 0<B<F(1,5) and ell<1/s-F(5,4)<=choices[chord]<=R
    def psi(v,z):
        return -(F(1,5)-B)*v*v-(ell-v/40+2*q(v))*(z-v)

    cuts=sorted({ell,R,*[i+j for i in knots for j in (-ell,ell)]})
    mq=lq=F(0); curv=F(-10)
    for a,b in pairwise(cuts):
        h=(b-a)/2
        vals=[q(a+i*h) for i in range(3)]
        # One-sided derivatives of a quadratic interpolated at its endpoints and midpoint.
        left=(-3*vals[0]+4*vals[1]-vals[2])/(2*h)
        right=(vals[0]-4*vals[1]+3*vals[2])/(2*h)
        lq=max(lq,abs(left),abs(right)); mq=max(mq,abs(q(a)),abs(q(b)))
        if left*right<0:
            mq=max(mq,abs(q(a-(b-a)*left/(right-left))))
        for z in (ell,R):
            h=(b-a)/3
            vals=[psi(a+i*h,z) for i in range(4)]
            # For a cubic: endpoint second derivatives extrapolate from the two interior midpoints.
            s1=(vals[0]-2*vals[1]+vals[2])/(h*h)
            s2=(vals[1]-2*vals[2]+vals[3])/(h*h)
            curv=max(curv,2*s1-s2,2*s2-s1)
    assert curv<=-2*F(d['gamma'])
    H=F(1,2**30); tiny=F(1,64**20); K=3*2**56
    assert sum(F(7,10)**i/factorial(i) for i in range(4))>2
    assert sum(F(11,10)**i/factorial(i) for i in range(6))>3
    assert F(1+F(11,10)+56*F(7,10),K)<(15*H)**2
    total=(6*F(1,2**24)+360*H+450*tiny+F(16600,K)+600*15*H
           +(12*A+24*B)*(H+tiny)+(16*mp+12*mq)*H+(48*lp+16*lq)*tiny+(180*lv+48*mq)*F(20,K))
    assert total<F(1,100000)
    if cpp_path:
        assert f'D qa = c({A.numerator},{A.denominator}), qb=c({B.numerator},{B.denominator});' in cpp
        weight=1/(12*gamma)
        assert f'D k=w*(c(2)-c(3)*w)*c({weight.numerator},{weight.denominator});' in cpp
        halfspace=F(4,5)*s/(1-s)
        assert (f'const V b=cn({halfspace.numerator},{halfspace.denominator}), '
                f'kk=cn({scale.numerator},{scale.denominator});') in cpp
        assert 'constexpr int target_den = 100000;' in cpp
        if binary_path:
            shared_separator(cpp,binary_path.read_text(encoding='utf8'),s,scale)
        gate=cpp_expression(re.search(r'^  D f=(.+);$',cpp,re.M)[1])
        gain_gate_expr=re.search(r'^    const V f=(.+);$',cpp,re.M)[1].replace('cn(','c(').replace('one','c(1)')
        gain_gate=cpp_expression(gain_gate_expr)
        breaks={ell,F(7,8),mid,R}
        if slope:
            breaks.add(min(mid,F(7,8)+(cap-1)/slope))
        if ending:
            breaks.add(min(R,max(mid,mid+(cap-1-slope*(mid-F(7,8)))/ending)))
        def expected_gate(z):
            return min(cap,1+slope*min(mid-F(7,8),positive(z-F(7,8)))+ending*positive(z-mid))
        for l,r in pairwise(sorted(breaks)):
            for z in (l,r,(l+r)/2): assert gate(z,0)==gain_gate(z,0)==expected_gate(z)
        # Read coefficient lines from the generated C++ itself. Verify the
        # independent basis against all cells' corners and several interiors.
        assignments=[(name,cpp_expression(expr)) for name,expr in re.findall(r'^  (lam|tail_multiplier)=\1\+(.+);$',cpp,re.M)]
        def native_value(label,z,v):
            return sum(expr(z,v) for name,expr in assignments if name==label)
        for zl,zr in pairwise(zcuts):
            for z in (zl,zr,(zl+zr)/2):
                for vl,vr in pairwise(vcuts(z)):
                    for v in (vl,vr,(vl+vr)/2):
                        assert native_value('lam',z,v)==p(z,v)
        for vl,vr in pairwise(cuts):
            for v in (vl,vr,(vl+vr)/2):
                assert native_value('tail_multiplier',0,v)==q(v)
        print('Fixed C++ and rational ledger agree on all potential cells.')
    print('s, A, B, chord upper endpoint:',s,A,B,choices[chord],'\n(sup|P|,Lip P,Lip_v P,sup|Q|,Lip Q):',*(str(k) for k in (mp,lp,lv,mq,lq)))
    print('worst one-sided curvature:',curv,'; rounded ledger total:',f'{float(total):.15g}','; rounded slack:',f'{float(F(1,100000)-total):.15g}')
    print('design source SHA:',sha256(path.read_bytes()).hexdigest())


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to retain exact verification assertions.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--design', type=Path, default=Path('design.json'))
    parser.add_argument('--config', type=Path, default=Path('binary.cfg'))
    parser.add_argument('--cube', type=Path, default=Path('cube.cpp'))
    parser.add_argument('--binary', type=Path, help='binary64 source; defaults to binary.cpp next to cube.cpp when available')
    parser.add_argument('--ledger-only', choices=['full','short'], help='verify formulas and input only, without binding a C++ certificate')
    args = parser.parse_args()
    binary=args.binary or args.cube.with_name('binary.cpp')
    check(args.design,args.config,None if args.ledger_only else args.cube,args.ledger_only,
          binary if args.binary or binary.exists() else None)
