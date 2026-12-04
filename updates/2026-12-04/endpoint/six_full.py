"""Six fully clean residues through the end of the quadratic window.

The coefficient varies in the indicated congruence class. The literal
coefficient examples, with only the endpoint required clean throughout,
are checked separately by six.py.
"""
from six import log_unit, trits

DATA = {
    1: (105,14666308506570541853408125424927332859385991636918,
        4528015847392772998806794964967110619153574413783),
    2: (63,184298169208774625829233217463,721469068335912434961635705230),
}


def translate(differences,k):
    z=0
    for i in range(k):
        signs={d%3 for d in differences}
        assert not {1,2}<=signs
        if 2 in signs:
            z+=3**i
        differences=[(d+1)//3 for d in differences]
    return z


def exponent(X,length):
    """Lift 4**m = X modulo 3**length one exponent trit at a time."""
    m,step=0,1
    for _ in range(length-1):
        modulus=9*step
        m=next(a for a in (m,m+step,m+2*step)
               if pow(4,a,modulus)==X%modulus)
        step*=3
    return 2*m,2*step


def check(c,s=116):
    k,x,v=DATA[abs(c)]
    assert s>=k+11
    p,q=3**s,3**k
    u=log_unit(s+k)
    sign=1 if c%3==2 else -1
    b=sign*c*u*x%q
    assert 2 not in trits(b)
    e=c*c*u*u*x*pow(2,-1,q)%q
    ds=[3**h-1 for h in range(12)]
    z=translate([d*v+d*d*e for d in ds[:6]],k)
    expected={1:[7,10,8,8,8,8],2:[8,10,9,9,9,9]}[abs(c)]
    blocks=[(z+d*v+d*d*e)%q for d in ds]
    assert all(2 not in trits(y) for y in blocks[:6])
    assert [list(trits(y)).index(2) for y in blocks[6:]]==expected
    t=b if sign==1 else (p-1)//2-b
    X=x+p*t+p*p*z
    C=(sign*b+p*v)*pow(u*X,-1,p*q)%(p*q)
    if c<0:
        C-=p*q
    assert C%q==c%q
    assert 2 not in trits(X)
    # Use independent modular powering for the actual twelve residues.
    modulus=p*p*q
    g=pow(-2,C*(p//3),modulus)
    hits=[]
    for d in ds:
        y=X*pow(g,d,modulus)%modulus
        pos=next((i for i,t in enumerate(trits(y)) if t==2),None)
        hits.append(pos)
    assert hits[:6]==[None]*6
    assert all(i is not None and 2*s<=i<2*s+k for i in hits[6:])
    print(f'c={c} s={s} k={k} first 2 within tested precision: {hits}')
    print('C =',C)
    print('X =',X)
    # Put the exponent itself in either target block. The midpoint leaves
    # more than enough room for the eleven shifts, of either sign.
    residue,period=exponent(X,2*s+k)
    J=2*s+k+13
    for center in (1,2):
        start=center*3**J
        midpoint=start+3**J//2
        n=midpoint+(residue-midpoint)%period
        for d in ds:
            nh=n+C*(p//3)*d
            assert start<=nh<start+3**J
            assert pow(2,nh,modulus)==X*pow(g,d,modulus)%modulus
        print('verified endpoint exponent for center',center,'J',J,'n',n)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    for c in (1,-1,2,-2):
        check(c)
