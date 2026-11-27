"""Exact-arithmetic checks of the sharp tail formula and its rational envelope."""
from fractions import Fraction as Q


def cumulative_weight(t):
    # Integral of w from 2/3 to t.
    return 1/(4-3*t)-Q(1,2)


def check_case(M, u, rho):
    v=(M+u)*rho*rho-M
    assert 0<u<v<=M and rho>1
    q=Q(3,2)/M
    slope=(v-u)/2
    curvature=3*(M+v)/(4*M)
    sigma=(1-1/rho)/q
    pivot=Q(2,3)+sigma/M
    assert Q(2,3)<pivot<1
    beta=2*cumulative_weight(pivot)
    rest=(v-M*beta)/(1-beta)
    assert beta==rho-1 and u<=rest<=v
    assert beta*M+(1-beta)*rest==v
    assert slope-2*curvature*sigma+q*curvature*sigma*sigma==0
    U=2*u/3+sigma
    V=v/2-M*cumulative_weight(pivot)
    w=3/(16*(1-3*pivot/4)**2)
    assert V-w*U==0
    result=Q(3,4)*(U*V-u*v/3)
    assert result == M*(M+u)*(rho-1)**2/4
    assert result == Q(3,4)*(slope*sigma-curvature*sigma**2)/(1-q*sigma)
    if M==4:
        a,b=4+u,4+v
        assert result <= (v-u)**2*(a+b)/((a+b)**2+4*a*b)
        assert result <= (v-u)**2/(16+4*u+Q(11,6)*(v-u)) < (v-u)**2/16
    print('M, u, v, maximum, tail switch:',M,u,v,result,pivot)


if __name__=='__main__':
    check_case(Q(4),Q(1),Q(6,5))
    check_case(Q(4),Q(1,4),Q(4,3))
    check_case(Q(2),Q(1,2),Q(11,10))
