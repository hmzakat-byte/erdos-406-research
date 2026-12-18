"""Finite Euler-list and entropy checks. Standard Python 3."""
from collections import defaultdict, Counter
from itertools import product, permutations
from math import prod
from fractions import Fraction as Q

def hist(w,k):return Counter(w[i:i+k] for i in range(len(w)-k+1))
def H(counts):
    v=list(counts)
    s=sum(v)
    return Q(s**s,prod(c**c for c in v))

def test(w,h,L):
    edges=defaultdict(list)
    for i in range(h,len(w)):
        edges[w[i-h:i]].append(w[i])
    t=w[-h:]
    lists=[]
    for v,row in edges.items():
        choices={a for a in permutations(row) if v==t or a[-1]==row[-1]}
        lists.append(choices)
    T=hist(w,L)
    W=sum(T.values())
    A=prod(H(Counter(row).values()) for row in edges.values())
    assert H(T.values())<=2**(h*W)*A**(L-h)
    words=set()
    for seq in product(*lists):
        buckets={v:list(a[::-1]) for v,a in zip(edges,seq)}
        u=w[:h]
        while buckets.get(u[-h:]):
            u+=(buckets[u[-h:]].pop(),)
        assert len(u)==len(w) and u[-h:]==t and u not in words
        assert all(hist(w,k)==hist(u,k) for k in range(1,h+2))
        words.add(u)
    assert w in words
    return len(words)

if __name__=='__main__':
    for a,h,L in [(10,2,3),(12,3,5),(12,4,6)]:
        counts=[test(w,h,L) for w in product((0,1),repeat=a)]
        print('a h L',a,h,L,'inputs',len(counts),'list realizations',sum(counts),'maximum',max(counts))
