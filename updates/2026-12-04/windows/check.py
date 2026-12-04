"""Independent interval intersection and width checks."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import windows as w
if not __debug__: raise RuntimeError('enable assertions')
def intervals(H,i=0,l=-F(1,2),u=F(1,2),R=(0,)):
    if i==6:
        yield R[1:]
        return
    h=H[i]
    f=(3**(H[i+1]-h)-1)//2
    a=F(1,2)+F(1,2*3**h)
    for e in range(int(l*f)-2,int(u*f)+3):
        ll=max(l,(e-a)/f)
        uu=min(u,(e+a)/f)
        if ll<uu:
            yield from intervals(H,i+1,ll,uu,R+(R[-1]+3**h*e,))
patterns=[(0,)+h for h in combinations(range(1,12),6)]
total=0
for H in patterns:
    V=set(intervals(H))
    assert V and V==set(w.errors(H))
    total+=len(V)
print('rounding check passed',len(patterns),'patterns',total,'vectors')
# Independently compute log(1-3)/3 as a convergent 3-adic series.
s=0
for i in range(1,400):
    a=i
    v=0
    while a%3==0:a//=3;v+=1
    s-=pow(3,i-1-v,w.M)*pow(a,-1,w.M)
assert (s-w.U)%w.M==0
raw=Path('windows.txt').read_bytes()
txt=raw.decode('utf-16' if raw[:2]==b'\xff\xfe' else 'utf-8')
assert total==71998
fallback={(c,(0,q,7,8,9,10,11)) for c,q in [(1,4),(1,5),(1,6),(2,6)]}
seen=set()
for line in Path('fallback.txt').read_text().splitlines():
    ok,name,k,t,calls,depth=line.split()
    assert ok=='PASS' and int(k)==45 and int(calls)>0 and 0<=int(depth)<45
    c,q=map(int,name[5:7])
    h=(0,q,7,8,9,10,11)
    assert name==f'small{c}{q}.json' and int(t)==len(set(intervals(h)))
    assert (c,h) not in seen
    seen.add((c,h))
assert seen==fallback
data={}
for line in txt.splitlines():
    if line.startswith('PASS'):continue
    c,h,k=line.split()
    key=int(c),tuple(map(int,h.split(',')))
    if key in fallback:
        assert int(k)==0
        k=45
    assert key not in data and key[1][-1]<int(k)<=w.K
    data[key]=int(k)
assert set(data)=={(c,h) for c in [1,2] for h in patterns}
for c in (1,2):
    for m in range(7,13):
        print(c,m,[max(data[c,h]+f*(m-1-h[-1]) for h in patterns if h[-1]<m) for f in range(3)])
    assert [max(data[c,h]+f*(11-h[-1]) for h in patterns) for f in range(3)]=={1:[103,104,105],2:[59,61,63]}[c]
print('PASS')
