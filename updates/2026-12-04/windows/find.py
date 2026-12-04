# Deterministic example search. The verifier is independent of this search.
from bisect import bisect_left
from decimal import Decimal as D, getcontext
getcontext().prec=95
a=D(2).ln()/D(3).ln()
def clean(x):
    while x:
        if x%3==2:return False
        x//=3
    return True
J=103
K=117
b=58
M=3**(K+1)
r=123456789
for i in range(b):
    if pow(4,r,3**(i+2))//3**(i+1)==2:r+=3**i
r%=3**b
X=pow(4,r,M)
q=3**(K-b)
h=(pow(4,3**b,M)-1)//3**(b+1)
inv=pow(h*X,-1,q)
start=-inv*(X//3**(b+1))%q
def sums(first,count):
    out=[0]
    for i in range(first,first+count):
        w=inv*3**i%q
        out += [(x+w)%q for x in out]
    return out
tab=sorted(sums(0,19))
wrap=tab+[x+q for x in tab]
def first(y):
    i=0
    while y%3!=2 and y:i+=1;y//=3
    return i if y else 1000
def isolated(n,k):
    # Test every even one- or two-position edit of the actual exponent.
    ds=[]
    for i in range(J+1):
        v=n//3**i%3
        new=[(w-v)*3**i for w in range(3) if w!=v]
        for d in new:
            for f in [0]+ds:
                z=n+d+f
                if z%2==0 and first(pow(2,z,3**k))>=k:return False
        ds.extend(new)
    return True
def find(c):
    lo=(c*3**J-2*r+2*3**b-1)//(2*3**b)
    hi=((c+1)*3**J-2*r+2*3**b-1)//(2*3**b)
    count=0
    for yy in sums(19,21):
        y=(yy+start)%q
        l=(lo-y)%q
        for z in wrap[bisect_left(wrap,l):bisect_left(wrap,l+hi-lo)]:
            n=2*(r+3**b*((y+z)%q))
            count+=1
            mid=pow(2,n,3**218)//3**198
            if not clean(mid):continue
            ph=n*a
            leading=int(D(3)**(ph-int(ph)+5))
            if not clean(leading):continue
            k=first(pow(2,n,3**160))
            assert k>K
            if k==1000 or not isolated(n,k):continue
            print(c,n,k,mid,leading,count,flush=True)
            return
    print('no match',c,count,flush=True)
for c in (1,2):find(c)
