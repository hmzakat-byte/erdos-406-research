"""Small exact checks for the collision tradeoff. Python 3."""
from fractions import Fraction as Fr

def words(L):
    vals=[0]
    for i in range(L):
        vals+=[v+3**i for v in vals]
    return vals

def val3(k):
    t=0
    while k%3==0:
        k//=3
        t+=1
    return t

def poly_count(L,r):
    # Coefficients of product of chain weights with variable z.
    def add(a,b):
        return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
                for i in range(max(len(a),len(b)))]
    def mul(a,b):
        c=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                c[i+j]+=x*y
        return c
    p=[1]
    for i in range(r):
        a,b=[1],[1]
        for j in range(i,L,r):
            c=mul([1,1],a)
            a,b=add(c,b),c
        p=mul(p,a)
    assert len(p)==L+1
    return p

def checks():
    n=m=0
    for L in range(1,8):
        top=3**L
        twos=[0]*top
        for i in range(1,top):twos[i]=twos[i//3]+int(i%3==2)
        for k in (1,2,3,4,5,6,8,9,11,12,16,18,27,54,81,162):
            M=2**k
            r=1+val3(k)
            assert val3(M-(-1)**k)==r
            A=poly_count(L,r)
            V=[M*x%top for x in words(L)]
            n+=top;m+=top*len(V)
            for a in range(top):
                cnt=[0]*(L+1)
                for x in V:
                    cnt[twos[(x+a)%top]]+=1
                assert all(x<=y for x,y in zip(cnt,A))
    print("Fixed carry cases",n,"clean word tests",m)

def ceiling():
    # log(2/lambda(1/10))/log(10) > .0619
    z=Fr(1,10); u=Fr(1734271929,10**9)
    assert u>1+z and u*u>(1+z)*(u+1)
    assert (2/u)**10000>10**619
    # .19291187 < log_3(2/phi) < .19291188
    # Logarithm enclosure by atanh series with outward remainder.
    def bound(x,r=16):
        t=(x-1)/(x+1)
        assert 0<t<1
        a=2*sum(t**(2*j+1)/(2*j+1) for j in range(r))
        return a,a+2*t**(2*r+1)/((2*r+1)*(1-t*t))
    a=Fr(16180339887,10**10);b=a+Fr(1,10**10)
    assert a*a<a+1 and b*b>b+1
    g,h=bound(Fr(3))
    assert bound(2/b)[0]>Fr(19291187,10**8)*h
    assert bound(2/a)[1]<Fr(19291188,10**8)*g
    # Sine-cosine influence bound in (5)
    t=Fr(17321,10000)
    assert t*t>3 and 2+t+Fr(22,7)/(4*(1-t/2))<10
    print("Constants certified by rational inequalities")

def dyadic(general=False):
    # Exact check of the weighted Cauchy step, using all starts in clean words.
    # Inputs here are general clean integers. Divisibility is unnecessary.
    cases=0
    for x in (range(1,3**7) if general else words(11)[1:]):
        digits=[]
        while 3**len(digits)<=x:digits.append(x//3**len(digits)%3)
        m=len(digits)
        for h in range(2,min(m,7)+1):
            N=m-h+1
            fr={}
            for j in range(N):
                w=x//3**j%3**h
                fr[w]=fr.get(w,0)+1
            A=sum(v*v for v in fr.values())
            for k in (1,2,3,4,6,8,9):
                M=2**k;s=1
                while 3**s<M:s+=1
                if s>=h:continue
                L=h-s
                B=sum(int((M*x//3**i)%3==2) for i in range(s,m))
                poly=poly_count(L,1+val3(k))
                Z=sum(a*10**(L-i) for i,a in enumerate(poly))
                left=(10**L*N*N)**N
                right=(A*2**(s+1)*Z)**N*10**(L*B)
                if general:
                    a=digits.count(2)
                    if 0<2*a<N:
                        left*=a**(h*a)*(N-a)**(h*(N-a))
                        right*=N**(h*N)
                    elif a:
                        right*=2**(h*N)
                assert left<=right
                cases+=1
    print("Exact collision inequalities",("general" if general else "clean"),cases)

if __name__=="__main__":
    checks()
    ceiling()
    dyadic()
    dyadic(True)
