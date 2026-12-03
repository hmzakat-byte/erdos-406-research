"""Balance the uniform improved moments. Python 3 with assertions beside transfer.py."""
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

A,U,T,Z=map(Q,('3.1881','2.68284','2.68814','2.624'))
J=U*T/Z
rho=Z*T/J**2
tau=U*T*T/A**3
assert 16*Q('3.263520')<T**4
# Worst cap summation at n=15. Then 2(p-1)/p=2/31.
assert Q(7,2)**93<3**29*min(U,T)**93
assert A>J and 0<tau<rho<1 and Z<U*T
assert min(A*tau**2,J*rho**2)>1
al,ah=log3(2)
l,h=log3(3*rho)
g,k=log3(Q(9,4)*J*rho**2)
assert g>0 and l>0
bl,bh=2*l/k,2*h/g
assert Q(6,5)<bl<bh<Q(5,4)
show('suffix depth multiplier',bl,bh)
sl,sh=1-(1-al)*bh,1-(1-ah)*bl
show('suffix count exponent',sl,sh)
assert sh<Q('.548731256')

p=Q(6,5)
fl,fh=[x/5 for x in log3(U*T*T)]
show('large-denominator exponent',fl,fh)
ul=(1-(1-al)*p-fh)/(1-al/2)
uh=(1-(1-ah)*p-fl)/(1-ah/2)
assert 0<ul<uh<Q('.028')
el,eh=1-(1-al)*(p+uh),1-(1-ah)*(p+ul)
show('leading depth multiplier',ul,uh)
show('whole count exponent',el,eh)
assert eh<Q('.547722972')

r=Q('.009')
x=Q(1,135)
loss=(p+uh)*log3(1+x)[1]+r*log3(1/x)[1]
assert eh+loss<Q('.59614')
print('Sparse count exponent below .59614')

# Individual primitive coefficient bound from primitive_extra.py and its proof.
# Its last displayed spacing test only goes to .0254. Check the actual larger u.
assert T<Q('2.69375') and 3*A*Q('5.33')*T**3<10**3
delta=al-log3(10)[1]/4
assert delta>Q('.1069')
mu=Q('4.12')
assert (1+mu)/(2*mu)>ah-log3(10)[0]/4
xi=Q('.009')
assert (1-al/2)*uh<min(delta,2*xi,delta*(1-xi-mu*Q('.035'))/(1+mu))
# Smoothing uses xi=.02 and H=N^(u+.001) rounded up.
assert (1-al/2)*uh+Q('.0005')<min(delta,Q('.04'),delta*Q('.98')/(1+mu))
print('Progression step and smoothed spacing checks passed')

# Keep the two below-055 leading depths fixed, retaining the cost of free trits.
window=Q('.00098')
assert Q(1,5)-Q(3,2)*window>window
lo,hi=log3(36*J*rho**2/U**2)
assert lo>0
for old in (Q('2.6881'),Q('2.6880')):
    x,y=log3(old*Q('2.69375')**2)
    oldul=(1-(1-al)*p-y/5)/(1-al/2)
    olduh=(1-(1-ah)*p-x/5)/(1-ah/2)
    assert 0<oldul<olduh<ul
    show('previous leading multiplier',oldul,olduh)
    gain_lower=x/5-fh
    assert window*hi/2<gain_lower
    show('window rate threshold',2*gain_lower/hi,2*(y/5-fl)/lo)
print('Window rate .00098 verified at both previous depths')
print('All rational comparisons passed.')
