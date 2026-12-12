"""Independent integer interval exponentiation. Check tallied and borderline cases."""
from pathlib import Path
from collections import Counter
import sys
def leading(n):
    S=3**156
    def mul(pair1,pair2):
        a,b=pair1
        c,d=pair2
        p,q=a*c//S, (b*d+S-1)//S
        while p>=3*S:
            p//=3
            q=(q+2)//3
        assert S<=p<=q<3*S
        return p,q
    b=(2*S,2*S)
    a=(S,S)
    while n:
        if n&1:
            a=mul(a,b)
        b=mul(b,b)
        n//=2
    v=3**56
    x=a[0]//v
    assert x==a[1]//v
    return ternary(x)

def ternary(n):
    if n==0:return "0"
    w=""
    while n:
        n,r=divmod(n,3)
        w=str(r)+w
    return w

def carry(X,M):
    A,B=X%M,X//M
    return tuple(((A%q)+M*(B%q))//q for q in (1<<k for k in range(X.bit_length()+2)))
def collision():
    M=3**10
    X=2**18
    Y=264736
    A=X%M
    assert '2' in ternary(X) and '2' not in ternary(Y)
    assert A&(Y-X)==0 and A+Y-X<M and carry(X,M)==carry(Y,M)
    assert ((X-Y)%32==0 and (X-Y)%64!=0)
    print("Nyx example",X,ternary(X),Y,ternary(Y),"carry",carry(X,M))
    # Exhaustively check the carry-class formula in a small range.
    count=0
    for M in (3,9,27,81,243):
        for n in range(2,15):
            X=1<<n
            if M>=X:continue
            bits=n+2
            def path(v):
                return [((v%M)%(1<<k)+M*((v//M)%(1<<k)))>>k for k in range(bits)]
            pathX=path(X)
            A=X%M
            B=X//M
            for b in (B-1,B,B+1):
                for a in range(M):
                    y=a+M*b
                    if y>=1<<bits: continue
                    assert (path(y)==pathX)==(b==B and a>=A and A&(a-A)==0)
                    count+=1
    print("Finite carry-class comparisons",count)

def summary(name):
    lines=Path(name).read_text().splitlines()
    assert any(line.startswith('final survivors ') for line in lines)
    bounds={}
    for line in lines:
        if line.startswith("candidate "):
            _,n,bound=line.split()
            n=int(n)
            assert n>=400 and n<83130157078217
            bounds[n]=int(bound)
    records=[]
    for n,bound in sorted(bounds.items()):
        s=leading(n)
        assert '2' in s
        length=s.index('2')
        assert length<=bound
        records.append((length,n,s))
    print("Distinct flagged indices",len(records))
    print("Clean prefix length, count",sorted(Counter(x[0] for x in records).items()))
    assert len(records)==99
    assert max(records)[:2]==(78,28790143261335)
    assert max(x for x in records if x[1]%2==0)[:2]==(75,27665424814010)
    assert 'visits 2147483643' in lines and 'first filter survivors 552359157' in lines
    assert 'final survivors 0' in lines
    assert 'exclusive upper limit 83130157078217' in lines
    for filt in [False,True]:
        print("Maximum", "even exponents" if filt else "all exponents",max(x for x in records if not filt or x[1]%2==0))
    small=[(n,ternary(1<<n)) for n in range(400)]
    assert all(0<=w.find('2')<68 for n,w in small if n>8)
    half=[n for n,w in small if '2' not in w[:len(w)-(len(w)-1)//2]]
    print("Upper half clean",half)
    assert half==[0,2,5,8,10]
    for n in (5,10):
        X=1<<n
        M=3**((len(ternary(X))-1)//2)
        assert all('2' in ternary(X+i) for i in range(M-X%M) if not (i&(X%M)))
if __name__=="__main__":
    assert __debug__
    collision()
    summary(sys.argv[1] if len(sys.argv)>1 else 'leading.txt')
