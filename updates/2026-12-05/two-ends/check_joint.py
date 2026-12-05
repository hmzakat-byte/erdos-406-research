"""Check the independent joint scan, compare its overlap and find sharp widths."""
from pathlib import Path
from collections import Counter
from ends import leading,BASE,ternary
if not __debug__:raise RuntimeError('enable assertions')
Q=3**22
U=3**15
def tail(n):
    w=ternary(pow(2,n,3**150))
    assert '2' in w
    return len(w)-w.rindex('2')
def nyx():
    x=4**180
    w=ternary(x)
    assert len(w)==228 and w[:3]=='101' and w[-3:]=='001'
    q=3**114
    u=x%(q-1)
    v=(x+q//2)%(q+1)-q//2
    assert (u%81,v%81)==(14,15)
    # Independently check both separate completions with prescribed ends.
    for plus in [True,False]:
        z=u if plus else v
        for i in range(114):
            A=[int(w[113-i])] if i>=111 else [0,1]
            B=[int(w[-1-i])] if i<3 else [0,1]
            val=z%3 if plus else (z+1)%3-1
            assert any((a+b if plus else b-a)==val for a in A for b in B)
            z=(z-val)//3
        assert z==0
    print('Separate completions and incompatible digit checked for 4^180.')
def main():
    nyx()
    overlap=set()
    for j in range(128):
        for row in Path('part%03d.txt'%j).read_text().splitlines()[:-1]:
            _,r,u=row.split()
            n=BASE+2*(int(r)+3**23*int(u))
            if leading(n)[0]>24:overlap.add(n)
    print('Expected intersection',len(overlap),flush=True)
    ownership=Counter()
    # Each possible low eight-trit prefix has one seed and 2^15 leaves.
    for r in range(3**7):
        z=pow(2,BASE+2*r,3**8)
        if '2' not in ternary(z):ownership[z%128]+=1
    assert sum(ownership.values())==128
    totals=[0,0,0]
    seen=set()
    frontier={}
    best=0
    both=0
    for j in range(128):
        *rows,end=Path('pair%03d.txt'%j).read_text().splitlines()
        tag,*vals=end.split()
        i,jobs,leaves,hits,num=map(int,vals)
        assert tag=='end' and (i,jobs)==(j,128) and leaves==ownership[j]*2**15 and num==len(rows)
        totals=[a+b for a,b in zip(totals,[leaves,hits,num])]
        for row in rows:
            tag,r,u=row.split()
            r,u=int(r),int(u)
            assert tag=='pair' and 0<=r<Q and 0<=u<U
            n=BASE+2*(r+Q*u)
            assert n not in seen and pow(2,n,3**8)%128==j
            seen.add(n)
            t=tail(n)
            assert t>46
            l=leading(n)[0]
            if l<=24:continue
            both+=1
            if t>72:overlap.remove(n)
            d=min(l,t)
            if d>best:best=d;records=[]
            if d==best:records.append((n,l,t))
            frontier[t]=max(frontier.get(t,(0,0)),(l,n))
    assert not overlap and totals[0]==2**22 and totals[2]==len(seen)
    assert best>46
    print('Leaves, 46-low survivors, reported',totals)
    print('Confirmed clean through 46 low and 24 high',both)
    print('Sharp symmetric width',best,'attained by',len(records),'exponent(s)')
    print('Extrema (n,left,right), one-based',sorted(records))
    print('For each trailing width below, this leading width suffices. Each row applies until the next. Leading widths >24 are sharp. The row with witness 0 gives only an upper bound. See ends.md from width 72 onward.')
    prev=None
    for w in range(46,103):
        l,n=max([v for t,v in frontier.items() if t>w]+[(24,0)])
        if l!=prev:print(w,l,n);prev=l
    print('The intersection matched. Last exponent including the next odd integer',BASE+2*3**37-1)
if __name__=='__main__':main()
