"""Rational checks for the localized tail-mean and two joint restrictions."""
from fractions import Fraction as F


def check(s):
    g, rho = F(3, 4), F(1, 4)
    ell = s / (1-s)
    K = 3 * 2**72
    nu = F(1, 10**9)
    bad = F(2*67, 10**16) + F(32*(66+6), K)
    coupling = F(66*65*65, 2*63*K)
    tau = nu + 2*coupling + 2*bad + F(1,K)
    assert tau < F(11,10**10)
    # The geometric/continuous interface includes moving within one time cell.
    box_error = F(15,4)*F(3,2)*F(1,40*2**30)
    assert box_error < F(1,10**8)
    prefix_fraction = F(10**16+1, 2**36*64**32)
    assert prefix_fraction < F(1,10**50)
    mistakes = 4*(3*nu+tau*5+4*bad+coupling)+g**64*(1+4*ell)+tau*8
    assert mistakes < F(1,10**5)
    for name, growth, cap in [('tail', F(1,6), F('.0164')),
                              ('head+tail or buffer+tail', F(1,3), F('.0146'))]:
        D = rho-ell+cap
        e = ((1-s)*D+4*tau)/ell+nu
        assert 0 < e < rho
        q = 1-e/g
        H = g*(4-q*q/(1-g*q))
        gap = s+5*ell-1 - e/g-H/4-(4+16*growth)*cap
        assert gap > F(1,10**5)
        print(name, 'b>',float(cap),'strict surplus',float(gap),
              'continuous floor',float(rho+cap-box_error-5*bad))
    print('burn fraction <',float(prefix_fraction),'coupling <',float(coupling))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run with assertions')
    for target in map(F, ('.19835', '.19836')):
        print('s=',target)
        check(target)
