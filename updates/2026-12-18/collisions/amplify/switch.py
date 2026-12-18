"""Finite checks for switch.md. Standard Python 3."""
from collections import Counter, defaultdict
from itertools import product, permutations
from math import comb, factorial, gcd, isqrt, prod

def value(w):
    return sum(z*3**i for i,z in enumerate(w))

def hist(w,k):
    return Counter(w[i:i+k] for i in range(len(w)-k+1))

def cycles(p):
    seen=set()
    out=[]
    for i in range(len(p)):
        if i not in seen:
            row=[]
            while i not in seen:
                row.append(i)
                seen.add(i)
                i=p[i]
            out.append(row)
    return out

def zero_sum(changes,mods):
    zero=tuple(0 for _ in mods)
    state={zero:()}
    for i,g in enumerate(changes):
        next_state=dict(state)
        for t,inds in state.items():
            w=tuple((a+b)%m for a,b,m in zip(t,g,mods))
            if w==zero:
                return inds+(i,)
            next_state[w]=inds+(i,)
        state=next_state
    return ()

def reduced(changes,mods):
    D=sum(m-1 for m in mods)
    live=list(range(len(changes)))
    while len(live)>D:
        chosen=zero_sum([changes[i] for i in live],mods)
        assert chosen
        live=[i for j,i in enumerate(live) if j not in chosen]
    return set(live)

def apply(w,starts,h,p):
    z=list(w)
    for i,j in enumerate(p):
        a,b=starts[i],starts[j]
        z[a:a+h]=w[b:b+h]
    z=tuple(z)
    assert all(z[a:a+h]==w[starts[j]:starts[j]+h] for a,j in zip(starts,p))
    return z

def odd(a):
    return a//(a&-a)

def stat(w):
    return (value(w)%2,sum(i*i*z for i,z in enumerate(w))%2)

def test(w,b,s,h,r,L):
    starts=[b+i*(h-r) for i in range(s)]
    key=[w[i:i+r]+w[i+h-r:i+h] for i in starts]
    G=Counter(key)
    F=Counter(w[i:i+h] for i in starts)
    count=1
    for g in G.values():
        u,v=divmod(g,L)
        count*=factorial(g)//(L**u*factorial(u)*factorial(v))
    matches={}
    n=0
    for p in permutations(range(s)):
        if any(key[i]!=key[j] for i,j in enumerate(p)): continue
        C=cycles(p)
        if sum(len(c)==L for c in C)!=sum(g//L for g in G.values()):continue
        if any(len(c) not in (1,L) for c in C):continue
        n+=1
        z=apply(w,starts,h,p)
        if z in matches:continue
        for t in range(1,r+2):assert hist(z,t)==hist(w,t)
        changes=[]
        for c in C:
            pp=list(range(s))
            for i in c:pp[i]=p[i]
            W=apply(w,starts,h,pp)
            changes.append(tuple((a-b)%2 for a,b in zip(stat(W),stat(w))))
        reset=reduced(changes,(2,2))
        pp=list(p)
        for ind in reset:
            for i in C[ind]:pp[i]=i
        W=apply(w,starts,h,pp)
        assert stat(W)==stat(w)
        matches[z]=W
    assert n==count and len(matches)*prod(factorial(f) for f in F.values())>=n
    loss=sum(comb(s,i)*2**((h-2*r)*i) for i in range(min(s,L*2)+1))
    assert len(set(matches.values()))*loss>=len(matches)
    v=[odd(value(z)) for z in matches]
    for i,u in enumerate(v):
        for x in v[:i]:
            assert isqrt(x*u)**2!=x*u
    return len(matches),len(set(matches.values()))

if __name__=='__main__':
    count=0
    for mods in [(2,2),(4,2),(2,2,2)]:
        g=tuple(product(*(range(m) for m in mods)))
        for v in product(g,repeat=1+sum(m-1 for m in mods)):
            assert zero_sum(v,mods)
            count+=1
    print('Zero sum lists',count)
    for s,h,r,L in [(4,4,1,2),(4,5,2,3),(6,4,1,2)]:
        length=s*(h-r)+r
        b=length+4
        low=(1,)+(0,)*(b-1)
        if s==6:
            words=[(0,)+sum((tuple(chunk)+(0,) for chunk in parts),()) for parts in product([(0,0),(0,1),(1,0)],repeat=6)]
        else:
            words=product((0,1),repeat=length)
        cnt=before=after=0
        for digits in words:
            w=low+digits+(1,)
            assert b>=(len(w)+1)//2+1
            row=test(w,b,s,h,r,L)
            cnt+=1; before+=row[0]; after+=row[1]
        print('s h r L',s,h,r,L,'input words',cnt,'outputs',before,'after correction',after)
