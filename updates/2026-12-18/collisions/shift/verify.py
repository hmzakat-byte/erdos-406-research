"""Reconstruct genuine clean integers for every claimed lower witness."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from math import gcd

def low(s):
    Q=1<<s
    # (value,length) for the first available clean prefix ending in carry b
    w={0:(0,0)}
    active=[0]
    for b in active:
        z,k=w[b]
        for x in (0,1):
            v=(Q*x+b)//3
            if v not in w:
                w[v]=(z+x*3**k,k+1)
                active.append(v)
    return w

def build(s,bs,h):
    Q=1<<s
    d=low(s)
    U=[0]*len(bs);W=0;c=bs[:]
    for t in range(h):
        possible=set.intersection(*[{b%3,(b+Q)%3} for b in c])
        if not possible:return None
        w=min(possible);W+=3**t*w
        for j,b in enumerate(c):
            x=int(b%3!=w)
            assert (b+x*Q)%3==w
            U[j]+=3**t*x
            c[j]=(b+x*Q)//3
    # Build all occurrences in one clean integer. Before each prefix,
    # absorb the old carry by s zero trits.
    X=0;z=0;positions=[]
    for b,u in zip(bs,U):
        y,k=d[b];z+=s
        X+=3**z*(y+3**k*u)
        z+=k;positions.append(z);z+=h
    assert all(X//3**i%3!=2 for i in range(z))
    assert [(Q*X//3**i)%Q for i in positions]==bs
    assert all((Q*X//3**i)%3**h==W for i in positions)
    return W,U

def check(s):
    Q=2**s;P=Q//4
    C=low(s)
    R=Counter(C.keys())
    # independent all-carry recurrence by common output, grouping edges
    sets={tuple(sorted(C))}
    for t in range(P+1):
        if max(map(len,sets))<=3:return t
        sets={tuple(sorted((b+Q*x)//3 for b in S for x in (0,1) if (b+Q*x)%3==w))
              for S in sets for w in range(3)}
        sets={S for S in sets if len(S)>3}
        if not sets:return t+1
    raise AssertionError('No cutoff')

def robust(s):
    Q=1<<s; P=Q//4;count=0
    for y in range(2,Q,2):
        if y in (Q//2, (2-Q//2)%Q):continue
        n=0
        for j in range(P):
            a=pow(3,j,Q); b=a*y%Q
            n+=max(min(a,b),abs(a-b),Q-max(a,b))*1024<=511*Q
        assert n*16>P
        count+=1
    return count

def tr(z,h):return ''.join(str(z//3**i%3) for i in reversed(range(h)))
if __name__=='__main__':
    rows=Path(__file__).with_name('horizon.log').read_text().splitlines()[1:]
    for row in rows:
        L=row.split('|');s=int(L[0]);Q=1<<s
        assert len(low(s))==int(L[1])
        h=int(L[2].split('/')[1])
        bs=list(map(int,L[3].split()))
        W,U=build(s,bs,h-1)
        if 3**(h-1)>=Q//2:assert len(set(U))==4
        if s<=10:assert check(s)==h
        assert build(s,[0,Q//8,3*Q//8],80) is not None
        print('s',s,'length',h-1,'four carries',bs,'word',tr(W,h-1) or '(empty)')
        if s==8:print('input words',*[tr(v,h-1) for v in U])
    print('Independent carry enumeration matched s=3 through 10.')
    print('Checked nonspecial triple types',sum(robust(s) for s in range(3,12)))
