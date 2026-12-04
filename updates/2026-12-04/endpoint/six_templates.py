"""Reproduce the small integer templates used in the two six-survivor searches."""
from six import log_unit
from six_full import DATA, translate
from six_search import CASES


def extend(c,k,full):
    q=3**k
    d=c*log_unit(k)%q
    e=d*d*pow(2,-1,q)%q
    sign=1 if c==2 else -1
    shifts=[3**h-1 for h in range(1,6)]
    dead=set()

    def advance(carries,v,w):
        new=[]
        signs=set()
        for a,p in zip(carries,shifts):
            b,r=divmod(a+p*v+p*p*w+1,3)
            new.append(b)
            signs.add(r-1)
        return None if {1,-1}<=signs else tuple(new)

    def walk(m,x,v,linear,quadratic):
        if m==q:
            return x,v
        key=(m,x,quadratic)
        if key in dead:
            return None
        for y in ([1] if m==1 else [x+m,x]):
            if full and sign*d*y//m%3==2:
                continue
            a=advance(linear,d*y//m%3,0)
            if a is None:
                continue
            for digit in range(3):
                b=advance(quadratic,digit,e*y//m%3)
                if b is not None:
                    result=walk(3*m,y,v+digit*m,a,b)
                    if result is not None:
                        return result
        dead.add(key)
        return None

    x,v=walk(1,0,0,(0,)*5,(0,)*5)
    if full:
        assert DATA[c]==(k,x,v)
    else:
        t=translate([p*d*x for p in shifts],k)
        z=translate([p*v+p*p*e*x for p in shifts],k)
        assert CASES[c]==(k,x,v,t,z)
    print('Matched template',c,k,'full gaps' if full else 'literal coefficient')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    for c in (1,2):
        for flag in (False,True):
            extend(c,DATA[c][0],flag)
