"""Integrate the scale witness for nonuniform, non-monotone rational gates."""
from fractions import Fraction as F
from random import Random

def test(s,z,values):
    gamma=z*z
    a=1-gamma
    lam=1-s/(1-s)
    if z>=lam/(1+lam):
        h=1/(1+z)
        x=1-lam*(1-z)/z
        expected=z*z+lam*(1-z)**2
    else:
        h=1/(a*(1+lam))
        x=0
        expected=lam/(1+lam)
    assert 0<=x<=1 and 0<=h<=1
    assert s*1+(1-s)*lam==1-s and s*x<=1-s
    gs=[F(n)*len(values)/sum(values) for n in values]
    grid=sorted({F(i,len(gs)) for i in range(len(gs)+1)}|{h})
    cumul=F(0)
    total=F(0)
    for lo,hi in zip(grid,grid[1:]):
        v=(lo+hi)/2
        g=gs[int(v*len(gs))]
        G=cumul+(v-lo)*g
        A=g-a*(G+v*g)
        B=a*(1-G-v*g)
        X,Y=(1,lam) if v<h else (x,0)
        # A and B are affine on this interval; midpoint integration is exact.
        total+=(hi-lo)*(A*X+B*Y)
        cumul+=(hi-lo)*g
    assert cumul==1 and total==expected
    low=lam-2*s-lam**2/(1+lam-s)
    assert total-(2+gamma)*s>=low
    assert low==(1-7*s+10*s*s-2*s**3)/((1-s)*(1+lam-s))
    return low

if __name__=="__main__":
    rng=Random(1583)
    n=0
    for i in range(1,21):
        for j in range(17):
            g=[rng.randrange(31) for _ in range(23)]
            test(F(i,100),F(j,16),g)
            n+=1
    s=F(3,20)
    lam=1-s/(1-s)
    z=lam/(1+lam-s)
    assert test(s,z,[5,2,0,13,1,1,6])==F(673,5690)
    print(n,"exact gates and anchors, plus equality of the witness at .15:",
          F(673,5690))
