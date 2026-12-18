"""Integer checks for labels.md, using general clean words and normalized products."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import gcd, lcm

def odd(a):
    return a//(a & -a)

def kth(a,K):
    lo,hi=0,1<<((a.bit_length()+K-1)//K)
    while hi-lo>1:
        v=(hi+lo)//2
        if v**K<=a:lo=v
        else:hi=v
    return lo**K==a

def word(m,k):
    # Choose the bottom trits to give the binary divisibility used in (1).
    mod=1<<((3**k).bit_length())
    b=m-k
    high=3**(m-1)+sum(3**i for i in range(b,m-1) if i%5 in (0,1))
    seen={1:1}
    for i in range(1,b):
        seen.update({(a+3**i)%mod:t+3**i for a,t in seen.items()})
        if -high%mod in seen: return high+seen[-high%mod]
    raise AssertionError('no binary match')

def pairs(X,m,k,h,test_lcm):
    assert X%3==1 and 3**(m-1)<=X<3**m
    b=m-k
    labels=[]
    for I,J in combinations(range(b,m-3),2):
        d=J-I
        A=3**d
        C=4+(X//3**I)%3
        U=A-1
        B=A*(X%3**(I-h))-X%3**(J-h)+C*3**J
        match=(X//3**(I-h))%3**h==(X//3**(J-h))%3**h
        assert match==((B-U*X)%3**J==0)
        if not match: continue
        T=3**(J-b)*(X//3**I-X//3**J-C)
        assert B==U*X-3**b*T and 0<T<T+U<3**(2*k)
        assert 3**J<B<3**(J+2)
        assert 7*3**I*U<2*B<16*3**I*U and B<U*X
        if test_lcm:assert odd(B)>3**(m-2*k)
        for B0,U0,T0 in labels:
            det=abs(U*T0-U0*T)
            assert 0<det<3**(3*k) and det%gcd(B,B0)==0
        labels.append((B,U,T))
    r=len(labels)
    assert r>=k-3-2**h
    if test_lcm and r:
        L=lcm(*(odd(B) for B,U,T in labels))
        assert L**(m-2*k+3*k*(r-1))>=3**(r*(m-2*k)**2)
    return [Fraction(odd(B),odd(U)*odd(X)) for B,U,T in labels]

def verify_products(vals,s,K):
    arr=[]
    for v in combinations_with_replacement([Fraction(1)]+vals,s):
        x=Fraction(1)
        for u in v:x*=u
        for y in arr:
            z=x/y
            assert not (kth(z.numerator,K) and kth(z.denominator,K))
        arr.append(x)
    print('K',K,'s',s,'multisets',len(arr))

if __name__=='__main__':
    total=0
    m=16;k=7
    for v in range(2**(m-2)):
        X=3**(m-1)+1+sum(3**(i+1) for i in range(m-2) if v>>i&1)
        for h in range(4):total+=len(pairs(X,m,k,h,False))
    print('Clean words',2**(m-2),'total retained pairs',total)
    for m,k in ((60,7),(84,8),(100,9)):
        X=word(m,k)
        assert X//odd(X)>3**k
        rows=[pairs(X,m,k,h,True) for h in range(5)]
        print('m',m,'k',k,'counts',*[len(row) for row in rows])
        for s,K,e in ((1,2,0),(2,3,1)):
            assert 3*k*s<=m-k and K*(m-k-e-1)>=s*(m+k)
            verify_products(rows[0],s,K)
