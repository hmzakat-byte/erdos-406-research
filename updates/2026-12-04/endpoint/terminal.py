"""Check the two terminal templates and the beyond-word obstruction."""
from itertools import combinations
from six import log_unit
if not __debug__:raise RuntimeError('assertions required')
def clean(x):
    assert x>=0
    while x:
        if x%3==2:return False
        x//=3
    return True
DATA={
  1:(105,2087312996375335169073829577546412693392594602606,
     54618802007853882697470889724713618063343440319005,
     2080862997074380019093662697175853364388193126335,
     18613246498545451192032839030280906903458532913275),
  2:(63,572280367540636152444189387136,
     367261337219193492336347513847,
     529365323910871827487136088064,
     4712552551413161666589235609)}
for c,(k,x,V,t,z) in DATA.items():
    q=3**k
    U=log_unit(k)
    assert U==(pow(-2,q,3*q*q)-1)//(3*q)
    assert all(0<=a<q for a in (x,V,t,z))
    assert x%3==1 and all(map(clean,(x,t,z)))
    E=c*c*U*U*x*pow(2,-1,q)%q
    w={1:104,2:61}[c]
    for h in range(12):
        P=3**h-1
        assert clean((t+P*c*U*x)%3**w)==(h<6)
        assert clean((z+P*V+P*P*E)%q)==(h<6)
    print('exactly six pass at center',c)
U=log_unit(73)
def depth(D):
    factors=[(3**d-1)*U for d in D]
    A=[1]
    for i in range(1,73):
        p=3**i
        A=[x for a in A for x in (a,a+p) if all(f*x//p%3!=2 for f in factors)]
        if not A:return i+1
    raise AssertionError(D)
print('worst triple',max((depth(d),d) for d in combinations(range(1,12),3)))
n=55889828914938523250095360470461988455064351655344
s=n//2
assert n==2*3**21*(1+2*3+3**14+2*3**19+3**21+3**40+3**45+3**53+2*3**77+2*3**82)
y=pow(2,n,3**113)
assert y//3**112==2 and clean(y%3**112)
print('example first hit 112')
