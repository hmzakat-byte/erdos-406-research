"""Finite tests of identities and counting steps. Python 3, no dependencies."""
from collections import Counter
from itertools import product,combinations
from math import factorial

def collisions():
    total=0
    for m in range(2,10):
        hist=Counter()
        for word in product(range(3),repeat=m):
            for h in range(1,m):
                B=m-h+1
                counts=Counter(word[t:t+h] for t in range(B))
                c=sum(k*(k-1)//2 for k in counts.values())
                z=sum(word[i:i+h]==word[j:j+h] and (i==0 or word[i-1]!=word[j-1])
                      for i,j in combinations(range(B),2))
                assert (c==0)==(z==0)
                hist[h,'c']+=c
                hist[h,'z']+=z
            total+=1
        for h in range(1,m):
            B=m-h+1
            assert hist[h,'c']==(B*(B-1)//2)*3**(m-h)
            assert hist[h,'z']==((B-1)*3+(B-1)*(B-2))*3**(m-h-1)
    print("Ordinary words of lengths 2 through 9",total)

def localized():
    # An arbitrary suffix z contributes an entire run of coincident zero digits.
    count=0
    for G in range(2,8):
        period=2*3**(G-1); q=3**G
        lam=(pow(2,period,q*q)-1)//q
        z=pow(lam,-1,q)
        n=0;x=1
        while x!=z:
            n+=1;x=(2*x)%(q*q)
            assert n<period*q
        for T in range(1,G):
            for t in range(3**T):
                y=pow(2,n+period*t,q*q)
                assert y==z+q*t and (y//3**(G+T))==0
                count+=1
        print("G",G,"suffix",z,"starting exponent",n)
    print("Progression identity instances",count)

def val(p,z):
    assert z
    j=0
    while z%p==0:
        z//=p;j+=1
    return j

def trit_power(p,g,G):
    # Check the step valuation and the Taylor denominators using exact modular logs.
    assert val(p,g-1)==G
    checked=0
    h=48;q=p**h
    for u in range(9):
        x=pow(g,p**u,q)-1
        assert val(p,x)==G+u
        y=0
        for j in range(1,2*h+1):
            t=p**val(p,j)
            y=(y+(-1)**(j+1)*(x**j//t)*pow(j//t,-1,q))%q
        assert val(p,y)==G+u
        for t in (1,2,7,26,1023):
            exp=1
            for j in range(1,2*h+1):
                f=factorial(j);w=p**val(p,f)
                a=(y**j//w)*pow(f//w,-1,q)%q
                v=j*(G+u)-val(p,f)
                assert (val(p,a) if a else h)==min(h,v)
                exp=(exp+a*t**j)%q
                checked+=1
            assert exp==pow(g,t*p**u,q)
    return checked

if __name__=="__main__":
    collisions()
    localized()
    print("Coefficient checks",sum(trit_power(3,4**(3**j),j+1) for j in range(5))
                                +trit_power(2,9,3))
