"""Verify concrete six-of-twelve witnesses, using only Python's standard library.

Run python six.py 2 or python six.py 1. The hexadecimal file contains the
entire clean positive integer X, not an exponent. Every power of two equal
to X modulo 3**(2*s+k) gives the same window results. Such powers exist by
the primitive root property of 2. The optional --direct check also computes
the shift multiplier by modular powering, which is slow at the larger scale.
"""
import argparse
from pathlib import Path

CASES = {1: (32873, 105, (103,104,105)), 2: (3647, 63, (59,61,63))}


def log_unit(k):
    """Compute U=log(-2)/3 using 2*atanh(3)/3, independently of the search."""
    # U = 2 sum_{i>=0} 9**i/(2*i+1).
    # For i>=k>=1, 2*i-v3(2*i+1) >= i >= k.
    def split(a,b):
        if b-a==1:
            return 1,2*a+1
        m=(a+b)//2
        x,y=split(a,m)
        z,w=split(m,b)
        return x*w+9**(m-a)*y*z,y*w
    a,b=split(0,k)
    # The denominator is the product of odds through 2k-1.
    n,m,v=2*k,k,0
    while n:
        n//=3
        m//=3
        v+=n-m
    f=3**v
    assert a%f==b%f==0
    q=3**k
    return 2*(a//f)*pow(b//f,-1,q)%q


def trits(x):
    while x:
        x,d=divmod(x,3)
        yield d


def check(c,direct):
    s,k,widths=CASES[c]
    p=3**s
    r=3**k
    modulus=p*p*r
    x=int(Path(__file__).with_name(f'six_{c}.hex').read_text(encoding='ascii'),16)
    assert 0<x<modulus and x%3==1 and 2 not in trits(x)
    assert s>k
    u=log_unit(s+k)
    if direct:
        g=pow(-2,c*(p//3),modulus)
    passed=[]
    print(f'C={c}  j={s-1}  s={s}  widths={widths}')
    for h in range(12):
        d=3**h-1
        v=c*d*u
        # The cubic and all later terms vanish modulo 3**(2*s+k),
        # since 3*s-1 >= 2*s+k.
        a=(1+p*v+p*p*(v*v*pow(2,-1,r)%r))%modulus
        if direct:
            assert a==pow(g,d,modulus)
        y=x*a%modulus
        blocks=(y%p,(y//p)%p,y//(p*p))
        hits=tuple(next((i for i,t in enumerate(trits(b%3**w)) if t==2),None)
                   for b,w in zip(blocks,widths))
        if all(i is None for i in hits):
            passed.append(h)
        print('h',h,'first 2 relative to each window',hits)
    assert passed==list(range(6))
    print('PASS. The endpoint residue is clean at the tested precision. Exactly h=0,...,5 pass all windows.')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    parser=argparse.ArgumentParser()
    parser.add_argument('c',type=int,choices=(1,2))
    parser.add_argument('--direct',action='store_true')
    args=parser.parse_args()
    check(args.c,args.direct)
