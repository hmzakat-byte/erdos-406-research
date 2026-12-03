"""Balance all three slope classes. Python 3 with assertions beside transfer.py."""
from fractions import Fraction as Q
from transfer import log_bounds
if not __debug__: raise RuntimeError("Enable assertions")

def log3(x):
    x=Q(x)
    if x<1:
        a,b=log3(1/x)
        return -b,-a
    k=0
    while x>2:
        x/=2
        k+=1
    a,b=log_bounds(x)
    c,d=log_bounds(Q(2))
    e,f=log_bounds(Q(3))
    return (a+k*c)/f,(b+k*d)/e

def show(name,l,h):
    assert l<=h and h-l<Q('1e-20')
    floor=int(l*10**15)
    assert h*10**15<floor+1
    print(name,'between',floor,'and',floor+1,'in units of 10^-15')

A,Z=Q('3.1881'),Q('2.624')
al,ah=log3(2)
def classes():
    yield '1',Q('2.68563'),Q('2.6895')
    yield '2188 or 4375',Q('2.68481'),Q('2.69000')
    yield 'others',Q('2.68312'),Q('2.69058')

products=[]
depths=[]
for name,U,T in classes():
    print('Slope class up to sign',name)
    assert 16*Q('3.263520')<T**4
    assert Q(7,2)**93<3**29*min(U,T)**93
    J=U*T/Z
    rho=Z*T/J**2
    tau=U*T*T/A**3
    assert A>J and 0<tau<rho<1 and Z<U*T
    assert min(A*tau**2,J*rho**2)>1
    l,h=log3(3*rho)
    g,k=log3(Q(9,4)*J*rho**2)
    assert g>0 and l>0
    bl,bh=2*l/k,2*h/g
    assert Q(6,5)<bl<bh<Q(5,4)
    show('suffix depth multiplier',bl,bh)
    show('suffix count exponent',1-(1-al)*bh,1-(1-ah)*bl)
    products.append(U*T*T)
    depths.append((bl,bh))
    print('U T^2 =',float(U*T*T),'(display)')
bl,bh=depths[1]
assert bh<min(depths[0][0],depths[2][0])
assert 1-(1-ah)*bl<Q('.548902668')
assert products[1]>max(products[0],products[2])
fl,fh=[x/5 for x in log3(products[1])]
p=Q(6,5)
ul=(1-(1-al)*p-fh)/(1-al/2)
uh=(1-(1-ah)*p-fl)/(1-ah/2)
assert 0<ul<uh<Q('.028')
el,eh=1-(1-al)*(p+uh),1-(1-ah)*(p+ul)
show('leading depth multiplier',ul,uh)
show('whole count exponent',el,eh)
assert eh<Q('.5479308')
r=Q('.009')
x=Q(1,135)
loss=(p+uh)*log3(1+x)[1]+r*log3(1/x)[1]
assert eh+loss<Q('.598')
delta=al-log3(A)[1]/2
mu=Q('4.12')
xi=Q('.009')
assert (1-al/2)*uh<min(delta,2*xi,delta*(1-xi-mu*Q('.035'))/(1+mu))
# For the smoothed asymptotic retain xi=.02 and H=N^(u+.001) rounded up.
assert (1-al/2)*uh+Q('.0005')<min(delta,Q('.04'),delta*Q('.98')/(1+mu))
# Keep the old depths fixed, increase the extra prescribed word length.
for U in (Q('2.6881'),Q('2.6880')):
    gain=log3(U*Q('2.69375')**2/products[1])[0]/5
    assert gain>Q('.00044')*log3(6)[1]
print('All rational comparisons passed.')
# Larger window by using d=j-D, retaining (2/U)^b in the truncated moment.
for name,U,T in classes():
    J=U*T/Z
    rho=Z*T/J**2
    lo,hi=log3(36*J*rho**2/U**2)
    for old in (Q('2.6881'),Q('2.6880')):
        gain=log3(old*Q('2.69375')**2/(U*T**2))[0]/5
        assert 0<lo<=hi and Q('.00064')*hi/2<gain
print('All .00064 window comparisons passed.')
