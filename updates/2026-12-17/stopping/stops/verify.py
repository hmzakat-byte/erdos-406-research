"""Independent modular and arithmetic checks for the two bounded numerator traversals."""
from pathlib import Path
from random import Random
root=Path(__file__).parent
if not __debug__:
    raise RuntimeError("Enable assertions")
rng=Random(40617)
def first(x,limit):
    for i in range(limit):
        x,u=divmod(x,3)
        if u==2:return i
    return limit
def length(x):
    assert x>0
    k=0
    while x:k+=1;x//=3
    return k
def power(a,r,t,den,h):
    return pow(-2,a+3**r*((t*pow(den,-1,3**h))%3**h),3**(r+1+h))
def check(a,r,t,den):
    assert 0<abs(t)<3**32 and t%3
    z=power(a,r,t,den,128)
    f=first(z,r+129)
    assert r<f<r+129
    mod=3**(f-r)
    u=t*pow(den,-1,mod)%mod
    if (u+a)%2:u+=mod
    n=a+3**r*u
    if n<=8:n+=2*mod*3**r
    assert n>8 and n%2==0 and first(pow(2,n,3**(f+1)),f+1)==f
    return f-r,n
def spot(a,r,q,den):
    # Compare every term in the two output block calculation to direct powers.
    D,F=3**(r+19),3**7
    Q=3**q;B=Q//3
    M=Q//F;T=3**14;L=T//F
    h=18+2*q-1
    H=(power(0,r,3**18,den,h)-1)//D
    for _ in range(12):
        j=3*rng.randrange(3**17)+rng.choice((1,2))
        w=rng.choice([0,2*T-1,T, T-1,rng.randrange(2*T)])
        X=power(a,r,j-3**32,den,h)
        low=X%D
        x1=(X//D)%Q
        x2=X//(D*Q)
        b0=(X*H)%Q
        b1=X*H//Q%B
        change=b0*H*(D//Q)%B
        y1=(x1+b0*w)%Q
        y2=(x2+(x1+b0*w)//Q+b1*w+change*w*(w-1)//2)%B
        assert low+D*(y1+Q*y2)==power(a,r,j-3**32+3**18*w,den,h)
        I=pow(b0,-1,Q)
        y=I*(y1%F-x1)%Q
        z=I*(y1//F)%M
        step=(z+y//F)%M
        assert w==y%F+F*step and step<2*L
        cell,e=divmod(M-1-y//F,L)
        b,t=divmod(z,L)
        assert ((b-cell)%(M//L),t)==divmod(e+1+step,L)
def checkrows(name,den):
    data=[tuple(map(int,l.split())) for l in (root/name).read_text().splitlines()]
    coverage=sorted((a,r) for a in [0,2,8,-1,-3] for r in range(3 if a in (8,-1) else 2,129))
    assert [z[:2] for z in data]==coverage
    reps=[z for z in data if z[1]<=68+int(z[0]==-3)]
    print("Denominator",den,"rows",len(data),"jobs",len(reps))
    print("Distinct prefix, middle, extra 12, extra q-1 counts",*[sum(z[i] for z in reps) for i in range(3,7)])
    print("Full checks counting all scales",sum(z[6] for z in data))
    for a,r,q,c,d,e,l,h,x,g,y in data:
        assert q==min(26,19+r) and c==2**17 and d>e>l>0
        assert h>18+2*q-1 and g>=18+q-1
        assert check(a,r,x,den)[0]==h and check(a,r,y,den)[0]-length(abs(y))==g
        spot(a,r,q,den)
    for a in [0,2,8,-1,-3]:
        part=[z for z in data if z[0]==a]
        x=max(part,key=lambda z:z[7])
        y=max(part,key=lambda z:z[9])
        print("a, relative max, r, numerator, additive max, r, numerator:",a,x[7],x[1],x[8],y[9],y[1],y[10])
        print("Even witness for relative max:",check(a,x[1],x[8],den)[1])
    print("All",2*len(data),"witnesses and",len(data)*12,"block identities verified.")
if __name__=="__main__":
    checkrows('results.txt',1)
    checkrows('fraction.txt',728)
