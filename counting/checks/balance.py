"""Exact exponent bounds. Run with assertions enabled beside transfer.py."""
from fractions import Fraction as Q
from transfer import log_bounds
if not __debug__: raise RuntimeError("Enable assertions")
A,U,T,Z=map(Q,['3.1881','2.6881','2.69375','2.624'])
J=U*T/Z
rho=Z*T/J**2
tau=U*T*T/A**3
assert A>J and 0<tau<rho<1
assert min(A*tau**2,J*rho**2)>1
def log3(x):
    x=Q(x)
    # Scale to [1,2] by a power of two, keeping the atanh remainder small.
    if x<1:
        a,b=log3(1/x)
        return -b,-a
    k=0
    while x>2:
        x/=2
        k+=1
    a,b=log_bounds(x); c,d=log_bounds(Q(2)); e,f=log_bounds(Q(3))
    return (a+k*c)/f,(b+k*d)/e
al,ah=log3(2)
def show(name,l,h):
    assert l<=h and h-l<Q('1e-20')
    floor=int(l*10**12)
    assert h*10**12<floor+1
    print(name,'between',floor,'and',floor+1,'in units of 10^-12')
l,h=log3(3*rho); g,k=log3(Q(9,4)*J*rho**2)
bl,bh=2*l/k,2*h/g
assert Q(6,5)<bl<bh<Q(5,4)
show('suffix depth multiplier',bl,bh)
lo,hi=1-(1-al)*bh,1-(1-ah)*bl
show('suffix count exponent',lo,hi)
assert hi<Q('.549230931')
p=Q(6,5)
for mode,base in [('ordinary and translated',U*T**2)]:
    fl,fh=[x/5 for x in log3(base)]
    ul=(1-(1-al)*p-fh)/(1-al/2)
    uh=(1-(1-ah)*p-fl)/(1-ah/2)
    assert 0<ul<uh<Q('.028')
    el,eh=1-(1-al)*(p+uh),1-(1-ah)*(p+ul)
    show(mode+' leading depth multiplier',ul,uh)
    show(mode+' count exponent',el,eh)
    assert eh<Q('.548324470')
    # sum of the first floor(r X) binomial coefficients is at most
    # (1+x)^L x^(-r X) for L <= (p+u)X+O(1) and 0<x<1.
    r=Q('.009'); x=Q(1,135)
    loss=(p+uh)*log3(1+x)[1]+r*log3(1/x)[1]
    assert eh+loss<Q('.598')
    print('sparse count exponent below .598')
    # Progression step at most N^.035.
    delta=al-log3(A)[1]/2
    assert (1-al/2)*uh<delta*(1-Q('.02')-Q('4.12')*Q('.035'))/Q('5.12')


assert Q(7,2)**111<Q(3)**35*U**111
assert 16*Q(3263520,1000000)<T**4
print('All rational comparisons passed.')
assert (1-al/2)*uh+Q('.0005')<delta*(1-Q('.02'))/Q('5.12')
assert uh<Q('.028')
print('Near-miss spacing slack passed.')
# Strict savings for windows after the tested suffix.
Us=Q('2.6880')
assert Q(7,2)**111<Q(3)**35*Us**111
assert Z<Us*T and A>Us*T/Z
assert (Us*T*T/A**3)**2*A>1
assert (Z*T/(Us*T/Z)**2)**2*(Us*T/Z)>1
assert Q(0)<Us*T*T/A**3<Z*T/(Us*T/Z)**2<1
assert log3(U/Us)[0]/5>Q('.0000067')>Q('.000003')*log3(6)[1]
print("Extra window comparisons passed.")
# Rebalance at the stricter U for the upper-only optimization.
Js=Us*T/Z
rs=Z*T/Js**2
l,h=log3(3*rs); g,k=log3(Q(9,4)*Js*rs**2)
bl,bh=2*l/k,2*h/g
assert Q(6,5)<bl<bh<Q(5,4)
sl,sh=1-(1-al)*bh,1-(1-ah)*bl
show("rebalanced suffix exponent",sl,sh)
assert sh<Q('.549228181')
fl,fh=[x/5 for x in log3(Us*T**2)]
ul=(1-(1-al)*p-fh)/(1-al/2)
uh=(1-(1-ah)*p-fl)/(1-ah/2)
el,eh=1-(1-al)*(p+uh),1-(1-ah)*(p+ul)
show("rebalanced leading multiplier",ul,uh)
show("rebalanced whole exponent",el,eh)
assert 0<ul<uh<Q('.028') and eh<Q('.548320819')
assert (1-al/2)*uh+Q('.0005')<delta*(1-Q('.02'))/Q('5.12')
assert (1-al/2)*uh<delta*(1-Q('.02')-Q('4.12')*Q('.035'))/Q('5.12')
