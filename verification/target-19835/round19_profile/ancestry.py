"""Finite-horizon rational ledger for the low-slope obstruction."""
from fractions import Fraction as F


def ledger(s):
    rho, g = F(1,4), F(3,4)
    ell=s/(1-s)
    k = 3*2**56         # smaller of the two published schedules
    slow_steps = 2**30   # lower bound on T times the slowest update probability
    nu=F(1,10**9)        # dominates both pointwise and time-average rounding errors
    length=64
    weights=[g**(l-1) for l in range(1,length+1)]
    assert sum(weights)<4 and sum((l+1)*a for l,a in enumerate(weights,1))<20
    miss=F(0)
    for l,a in enumerate(weights,1):
        conv=F(l*(l+1)*65,2*63*k)
        boundary=F(l,slow_steps)
        miss+=a*(nu+((l+2)*nu+g*conv)/4+(1+ell+5*s)*boundary)
    miss+=g**length*(1+4*ell+4*s*5)
    miss+=nu/g+ell/slow_steps+(5+1/g)*nu/ell
    assert miss<F(1,100000)
    A=(5+1/g)*(1-s)/ell-4*s
    B=(s+5*ell-1-A*(F(1,4)-ell)-F(1,100000))/(4+A)
    assert A>0 and B>0
    top=1/s-F(5,4)
    ratio=min(F(1),F(15,4)/(top-F(1,4)))
    return miss,B,F(1,4)+ratio*B


def small_test():
    # Direct exact discrete convolutions on a finite prefix. The total-variation
    # estimate in the proof is for the untruncated laws, including their tails.
    from itertools import product
    rates=[F(1,2),F(1,8),F(1,32),F(1,128)]
    length=160
    laws=[[F(0)]+[p*(1-p)**(d-1) for d in range(1,length)] for p in rates]
    W=[sum(z)/len(laws) for z in zip(*laws)]
    conv=W[:]
    for l in (2,3):
        conv=[sum(conv[u]*W[d-u] for u in range(1,d)) for d in range(length)]
        slow=[sum(laws[max(t)][d] for t in product(range(4),repeat=l))/4**l
              for d in range(length)]
        assert all(s<=l*w for s,w in zip(slow,W))
        # The positive variation on any prefix cannot exceed the full TV distance.
        pair=sum(min(p,q)/max(p,q) for p,q in product(rates,repeat=2))/16
        assert sum(max(0,a-b) for a,b in zip(conv,slow))<=l*(l-1)*pair/2


def rearrangement():
    s,nu,g=F('.1899'),F(1,10**9),F(3,4)
    ell=s/(1-s)
    cap=F('.0045')
    largest_D=F(1,4)-ell+cap
    e=((1-s)*largest_D+nu)/ell+nu
    assert 0<e<F(1,4) and (1-s)/(ell*g)>4*s
    q=1-e/g
    H=g*(4-q*q/(1-g*q))
    gap=s+5*ell-1-(H/4+e/g-4*s*largest_D+4*cap)
    assert gap>F(1,100000)>ledger(s)[0]
    raw_max=1/s-F(5,4)
    lower_mean=F(1,4)+min(F(1),F(15,4)/(raw_max-F(1,4)))*cap
    print('rearranged bound at s=.1899: excluded B<=',cap,
          'gap before error',float(gap),'clipped mean >',float(lower_mean))


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run with assertions enabled')
    small_test()
    for s in map(F,('.1899','.19','.19836','.19845')):
        err,B,avg=ledger(s)
        print('s',float(s),'finite error <',float(err),'raw excess >',float(B),
              'mean clipped slope >',float(avg))
    rearrangement()
