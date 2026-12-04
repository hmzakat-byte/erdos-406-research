"""Small, independent witness checks. Full searches have separate replay commands."""
from pathlib import Path
from re import search
import subprocess,sys
if not __debug__:raise RuntimeError('enable assertions')
def hit(x,k):
    y=pow(2,x,3**(k+1))
    for i in range(k+1):
        if y%3==2:return i
        y//=3
    return None
def weight(x,bal):
    t=0
    while x:
        x,z=divmod(x+bal,3)
        t+=z!=bal
    return t
def logs():
    for name in ['strong','ordinary11','balanced11']:
        lines=Path(name+'.log').read_text().splitlines()
        assert len(lines)==5
        for line in lines:
            get=lambda key:int(search(r'\b'+key+r'=(-?\d+)',line)[1])
            a,r,i,v=map(get,('a','r','latest','v'))
            p=3**r
            if name=='strong':
                n=a+p*v
                assert weight(v,1)<=get('budget')
            else:
                s=(a+(a<0)*p)//2+p*v
                assert weight(s,name=='balanced11')<=11
                n=2*s
            assert (n-a)%p==0 and (n-a)%(3*p)!=0
            k=r+1+i
            step=3**k
            n=n%(2*step)
            if n%2:n+=step
            if n<=8:n+=2*step
            assert hit(n,k)==k
        print(name,'five witnesses passed')
logs()
n=685598783001904999431135195596365659361109127319221825344951120177258184171560
assert [hit(n+d,166) for d in (0,15222,28576)]==[166,164,166]
for h,k in [(934517084028,72),(-1365956390973,76)]:
    e=h if h%2==0 else h+3**(k+1)
    if e<0:e+=2*3**(k+1)
    assert hit(e,k)==k
for row in Path('bridge.log').read_text().splitlines():
    if not row[:1].isdigit():continue
    import ast
    j,tail=row.split(' ',1)
    j=int(j)
    for c,(f,h) in enumerate(ast.literal_eval('['+tail.replace(') (','), (')+']'),1):
        assert abs(h)<3**27 and hit(c*3**j+h,f)==f
for args in [['terminal.py'],['six.py','1'],['six.py','2','--direct'],['six_full.py']]:
    subprocess.run([sys.executable,'-B',*args],check=True,stdout=subprocess.DEVNULL)
    print('passed',*args)
print('PASS')
