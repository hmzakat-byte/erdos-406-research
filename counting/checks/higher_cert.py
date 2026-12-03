"""A telescoping Fourier majorant. Python + NumPy.
The final checks are rational. Disable neither Python assertions nor int64 checks."""
from fractions import Fraction as Q
from math import isqrt, prod
from transfer import log_bounds, atan_sum
import numpy as np
if not __debug__:raise RuntimeError("Assertions required")
T=Q('2.69375')
V=[3263520,1783757,112781,1822170,515023,22870,187785,0,617829,1877569,589240,0,707108,58279,0,38580,0,26592,0,56590,0,0,11823,46013,452509,0,492438,1448030,408373,56516,539603,147582,0,79503,0,85724,425675,126737,0,0,0]
G=[-15192,-6352]
assert len(V)==41 and min(V)>=0 and sum(V)<17*10**6
assert 16*Q(V[0],10**6)<T**4
assert sum(abs(x) for x in G)<22000
pi=3141592653589
S=10**12
assert Q(pi,S)<16*atan_sum(Q(1,5),11)-4*atan_sum(Q(1,239),4)
assert Q(pi+1,S)>16*atan_sum(Q(1,5),12)-4*atan_sum(Q(1,239),5)
def coslo(i,D):
    # cosine of pi*i/D, argument reduced to [0, pi/2].
    # Midpoint approximation at angle x=floor(pi_low*i/D) in 10^-12 units.
    # The angle error is <2/S. Eight term recursions drop <1/S each
    # with propagation factors <=1 for k>=2. Sum error <=36/S.
    # Degree-16 remainder <= (1.571)^18/18! < 1/S.
    x=pi*i//D
    term=v=S
    for k in range(1,9):
        term=term*x*x//(S*S*(2*k-1)*2*k)
        v+=(-1)**k*term
    return v-50
def table(D):
    val=[coslo(i,D) for i in range(D//2+1)]
    def lower(i):
        sign=1
        if i>=D: i-=D;sign=-1
        if 2*i>D:i=D-i;sign=-sign
        return val[i] if sign>0 else -val[i]-100
    return [lower(i) for i in range(2*D)]
def polynomial():
    # Verify V(y) >= |16 prod cos(pi 3^j y)| exp(g(y)-g(81y)).
    D=131072
    lo=table(D)
    gap=10**40
    nz=[(j,v) for j,v in enumerate(V) if v]
    for i in range(D//2+1):
        v=sum(t*lo[2*j*i%(2*D)] for j,t in nz)//10**6
        h=sum((-a)*(lo[2*81*i*j%(2*D)]+100-lo[2*i*j%(2*D)]) for j,a in enumerate(G,1))
        assert -S//20*10**6 < h < S//20*10**6
        # exp(h/(10^6 S)) through degree 4, remainder < 4e-9.
        u=S
        for j in (4,3,2,1): u=S-((-u*h)//(10**6*S*j))
        u+=4000
        w=16*prod(abs(lo[i*j%(2*D)])+100 for j in (1,3,9,27))
        gap=min(gap,v-(u*w+S**4-1)//S**4)
    print('majorant margin in 1e-12 units:',gap,flush=True)
    assert gap*8*D*D>2*10**6*S
if __name__=="__main__":
    polynomial()
