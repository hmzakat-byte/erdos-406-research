"""Two exact finite checks for ternary digits of nearby powers of two.

Run with Python 3.10 or later and no extra packages. With no arguments
run both checks. The arguments graph and suffix select individual checks.

For the graph check, read a simultaneous window high digit first.
The vertex j at a cut k is floor(2^b * (X mod 3^k) / 3^k), with b
the largest shift. The digit z of 2^b X determines the next vertex
j' = (3j+z) mod 2^b. At every requested shift a<b the corresponding
digit is floor((3*(j mod 2^(b-a))+z)/2^(b-a)). Keep edges with all
digits in {0,1}. Any dirty digits outside the window are allowed.

For the suffix check, start with any ternary unit X ending in 1. Grow
its clean low digits one at a time. Track all even d up to the chosen
span for which 2^d X also survives. Odd d fail at the units position.
The final bound applies inside any exponent interval of this span by
starting at its smallest surviving exponent.
"""
from itertools import combinations
from functools import lru_cache
import sys

if not __debug__:
    raise RuntimeError("enable assertions")

def tile(m,width,total):
    while width<total:
        m |= m<<width
        width *= 2
    assert width==total
    return m

@lru_cache(maxsize=1)
def spread_masks(b):
    # Spread N=2^b adjacent bits to positions 0,3,...,3(N-1).
    # After step h, each h-bit chunk starts at a multiple of 3h.
    n = 1 << b
    return [(2*h, tile((1<<h)-1,3*h,3*n))
            for h in (1<<i for i in reversed(range(b)))]

def spread(x,b):
    # Send every bit j of x to bit 3j. At successive powers h from N/2
    # down to 1, each already spread 2h-bit chunk is split in half.
    # Its top h bits move right in position number by +2h.
    for shift,mask in spread_masks(b):
        x = (x | x<<shift) & mask
    return x

def allowed(b,shifts,z):
    n = 1 << b
    full = (1<<n)-1
    mask = full
    for a in shifts[:-1]:
        d = 1 << (b-a)
        # 3*(j mod d)+z < 2*d
        m = (2*d+2-z)//3
        mask &= tile((1<<m)-1,d,n)
    return mask

def edges(j,shifts):
    b = shifts[-1]
    for z in (0,1):
        w = 3*j+z
        if all((w >> (b-a)) - 3*(j >> (b-a)) < 2 for a in shifts[:-1]):
            yield w % (1<<b)

def core(shifts):
    # Simultaneously strip vertices with no incoming edges. Switch to
    # direct sparse enumeration once at most 4096 candidates remain.
    b = shifts[-1]
    n = 1<<b
    full = (1<<n)-1
    x = full
    if n>4096:
        a,b1 = [allowed(b,shifts,z) for z in (0,1)]
        while x.bit_count()>4096:
            # A set bit j gives positions 3j+z for the eligible digits.
            # Fold the three N-bit chunks to reduce those positions mod N.
            y = spread(x & a,b) | (spread(x & b1,b)<<1)
            y = (y | (y>>n) | (y>>(2*n))) & full
            assert not (y & ~x)
            if y==x: break
            x = y
    # Extract in small chunks so that each integer is converted once.
    live = set()
    raw = x.to_bytes((n+7)//8,'little')
    for i in range(0,len(raw),256):
        z = int.from_bytes(raw[i:i+256],'little')
        while z:
            t = z & -z
            live.add(8*i+t.bit_length()-1)
            z -= t
    g = {j:tuple(edges(j,shifts)) for j in live}
    while True:
        incoming = {k for j in g for k in g[j]}
        assert incoming <= g.keys()
        if len(incoming)==len(g): break
        g = {j:g[j] for j in incoming}
    return g

def components(g):
    # Kosaraju, iterative DFS.
    rev = {j:[] for j in g}
    for j,v in g.items():
        for k in v: rev[k].append(j)
    seen = set()
    order = []
    for j in g:
        if j in seen: continue
        stack = [j]
        while stack:
            v = stack.pop()
            if v<0:
                order.append(~v)
            elif v not in seen:
                seen.add(v)
                stack.append(~v)
                stack.extend(g[v])
    seen.clear()
    for j in reversed(order):
        if j in seen: continue
        todo = [j]
        c = set()
        while todo:
            v = todo.pop()
            if v not in seen:
                c.add(v)
                seen.add(v)
                todo.extend(rev[v])
        yield (len(c),sum(k in c for v in c for k in g[v]))

def test(shifts):
    assert shifts[0]==0 and list(shifts)==sorted(set(shifts))
    comps = list(components(core(shifts)))
    return [c for c in comps if c[1]>c[0]]

def norm(shifts):
    return tuple(a-shifts[0] for a in shifts)

def graphs():
    # Strong connectivity and as many internal edges as vertices imply
    # a simple directed cycle (except isolated acyclic vertices).
    # Stripping vertices without an incoming edge never loses a cycle.
    exceptional = set()
    for b in range(2,22):
        row = []
        for a in range(1,b):
            shifts = (0,a,b)
            if test(shifts):
                exceptional.add(shifts)
                row.append(a)
        print("triple span",b,"branching middle offsets",row,flush=True)
    assert len(exceptional)==20
    assert all(2*a!=b for _,a,b in exceptional)
    direct = []
    for rest in combinations(range(1,22),3):
        shifts = (0,*rest)
        if all(norm(t) in exceptional for t in combinations(shifts,3)):
            direct.append(shifts)
            assert not test(shifts)
    assert direct==[(0,2,j,j+2) for j in range(16,20)]
    print("PASS 210 triples, 1330 quadruples. Direct quadruple checks",direct,flush=True)

def trouble(rows):
    # Rows list surviving positive shifts in strictly increasing order.
    # A violation means at least three positive shifts, or two whose
    # triple with zero has neither gap 2, or has both gaps 2.
    if len(rows)<2:
        return False
    if rows[0][0]==2:
        return len(rows)>=3 or rows[1][0]==4
    return rows[-1][0]-rows[0][0]>=4

def extend(rows,digit):
    # p = 2^a mod 3^K. At width k carry = floor(p*X_k / 3^k),
    # where X_k is the chosen suffix. Since k<K the next trit of
    # 2^a*(X_k+digit*3^k) is (carry+p*digit) mod 3.
    if digit:
        return [(a,p,(x+p)//3) for a,p,x in rows if (x+p)%3!=2]
    return [(a,p,x//3) for a,p,x in rows if x%3!=2]

def suffix(span):
    assert span>=8
    K = 300
    mod = 3**K
    root = []
    p = 1
    for a in range(2,span+1,2):
        p = p*4 % mod
        root.append((a,p,p//3))
    todo = [(1,1,root)]
    depth = count = 0
    powers = [3**k for k in range(K)]
    while todo:
        k,x,rows = todo.pop()
        if not trouble(rows):
            continue  # Removing more shifts cannot create a violation.
        assert k<K, (k,x,[a for a,_,_ in rows])
        count += 1
        if k>depth:
            depth = k
            witness = (x,[a for a,_,_ in rows])
        todo.append((k+1,x,extend(rows,0)))
        todo.append((k+1,x+powers[k],extend(rows,1)))
    x,shifts = witness
    def clean(v):
        while v:
            if v%3==2:
                return False
            v //= 3
        return True
    assert x%3==1 and clean(x) and trouble([(s,) for s in shifts])
    assert all(clean((x<<s)%powers[depth]) for s in shifts)
    # Realize the sharpness witness as an actual power 4^m. Lifting by
    # 3^i changes trit i+1 by one since 4^(3^i) = 1+3^(i+1) mod 3^(i+2).
    m = 0
    for i in range(depth-1):
        q = powers[i+2]
        m += ((x-pow(4,m,q))%q//powers[i+1])*powers[i]
    assert pow(4,m,powers[depth])==x
    print("PASS span",span,"required low trits",depth+1,"expanded prefixes",count)
    print("One trit shorter fails at n",2*m,"with additional shifts",shifts)

if __name__=='__main__':
    mode = sys.argv[1] if len(sys.argv)>1 else "both"
    assert mode in ("both","graph","suffix")
    if mode in ("both","graph"):
        graphs()
    if mode in ("both","suffix"):
        suffix(int(sys.argv[2]) if len(sys.argv)>2 else 50000)
