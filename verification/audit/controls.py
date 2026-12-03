"""Independent controls for band.cpp at WIDTH=45. Python 3.9+, GCC, GMP.
This checks the code on sampled exact slices and adversarial positive cases.
It does not replace the full run or its mathematical correctness argument.
"""
from pathlib import Path
import tempfile, subprocess, sys, hashlib
from random import Random

assert __debug__
source=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent.parent/'range'/'band.cpp'
s=source.read_text()
print('instrumented source SHA256',hashlib.sha256(source.read_bytes()).hexdigest(),flush=True)
def change(old,new):
    global s
    assert s.count(old)==1, old
    s=s.replace(old,new)
# Preserve the computation and record stage hits without stopping on positives.
change('void finaltest(U r,U u){', '''U watched;
void finaltest(U r,U u){''')
change('cerr<<"UNRESOLVED r "<<r<<" u "<<u<<endl;need(false);','cout<<"OK "<<r<<" "<<u<<"\\n";')
change('++ct.test2;U u=v+B*delta;', '''++ct.test2;U u=v+B*delta;
   if(r==watched)cout<<"A "<<r<<" "<<u<<"\\n";''')
change('++ct.test3;if(!f.more(u))continue;', '''++ct.test3;if(r==watched)cout<<"B "<<r<<" "<<u<<"\\n";if(!f.more(u))continue;''')
change('++ct.exact;finaltest(r,u);','++ct.exact;cout<<"C "<<r<<" "<<u<<"\\n";finaltest(r,u);')
s=s[:s.index('int main(int argc,char**argv){')]
s+=r"""
int main(int argc,char**argv){
 need(argc==4&&L==45);
 setup();base0=Z(argv[1]);watched=stoul(argv[3]);roots(0,0,base0);
 need(jobs.size()==N);U key=stoul(argv[2]);Table tab;
 for(auto &job:jobs)if(job.r==key){
   U inv=inverse(small(job.x*step%M))%M;tab.build(inv);Count c;
   visit(j,job.r,job.x,inv,tab,c);
   need(c.bases==1024);return 0;
 }
 return 1;
}
"""
O=3**45;Q=3**27;J=3**17;H=3**176
base=pow(4,O,H);rng=Random(406)
def clean(x):
    while x:
        x,d=divmod(x,3)
        if d==2:return False
    return True
def call(initial,key,watch):
    lines=subprocess.check_output([str(binary),str(initial),str(key),str(watch)],text=True).splitlines()
    hits={k:set() for k in ['A','B','C','OK']}
    for row in lines:
        k,r,u=row.split();p=(int(r),int(u))
        assert p not in hits[k]
        hits[k].add(p)
    return hits
def chosen_key(which):
    # Pick a genuine surviving job from its low output digits.
    x=0
    for i in range(17):
        opts=[x+a*3**i for a in range(3) if clean(pow(4,O+x+a*3**i,3**(i+2)))]
        assert len(opts)==2
        x=opts[0 if which=='first' else -1 if which=='last' else rng.randrange(2)]
    return x
def all_suffixes(r):
    # Pure-integer enumeration to depth 46. Direct modular exponentiation in
    # the inner inspection deliberately avoids all binomial and phase formulas.
    M=3**46
    todo=[(0,r,pow(4,O+r,M))]
    for i in range(27,45):
        factor=[pow(4,a*3**i,M) for a in range(3)]
        place=3**(i+1);nxt=[]
        for u,s,x in todo:
            for a,d in enumerate(factor):
                z=x*d%M
                if z//place%3!=2:nxt.append((u+a*3**(i-27),s+a*3**i,z))
        assert len(nxt)==2*len(todo)
        todo=nxt
    for u,s,x in todo:
        assert s==r+Q*u
        yield u,x
def test_slice(which):
    key=chosen_key(which)
    prelim=call(base,key,Q)
    assert not prelim['OK']
    # Pick a test that actually reaches the final 88-digit check.
    exact88=[p for p in sorted(prelim['C']) if clean(pow(4,O+p[0]+Q*p[1],3**88))]
    assert exact88,which
    r=exact88[0][0]
    listed=call(base,key,r)
    assert listed['C']==prelim['C'] and not listed['OK']
    checked={key:{u for a,u in vals if a==r} for key,vals in listed.items()}
    wanted={j:set() for j in (53,64,76,88,176)}
    mod={j:3**j for j in wanted}
    for u,x in all_suffixes(r):
        # Direct evaluation with no Taylor expansion. This is independent of
        # the inverse table, cyclic interval lookup and every fixed-point mask.
        y=pow(4,O+r+Q*u,H)
        assert y%3**46==x
        for j in wanted:
            if not clean(y%mod[j]):break
            wanted[j].add(u)
    assert checked['C']<=checked['B']<=checked['A']<=wanted[53]
    for j,k in [(64,'A'),(76,'B'),(88,'C')]:assert wanted[j]<=checked[k]
    assert wanted[88] and wanted[176]==checked['OK']
    print('genuine slice',which,'r',r,'depth 46',2**18,'at 53,64,76,88,176',*(len(w) for w in wanted.values()),'mask hits',*(len(checked[k]) for k in 'ABC'),flush=True)
def positive(r,u,x):
    # Translate the starting multiplicative residue to plant a clean target
    # at r+Q*u. x=4**(r+Q*u) makes this the unshifted power search.
    assert 0<=r<Q and 0<=u<3**18 and 0<x<H and x%3==1 and clean(x)
    start=x*pow(4,-(r+Q*u),H)%H
    hits=call(start,r%J,r)
    for k in hits:assert (r,u) in hits[k]
    for a,b in hits['OK']:assert clean(start*pow(4,a+Q*b,H)%H)
    # The exact final tester is deliberately expected to admit planted hits.
    print('positive',r,u,'target',x,'PASS',flush=True)
with tempfile.TemporaryDirectory() as tmp:
    cc=Path(tmp)/'controls.cpp';cc.write_text(s);binary=Path(tmp)/'controls'
    subprocess.run(['g++','-std=c++17','-O2','-DWIDTH=45',str(cc),'-lgmpxx','-lgmp','-o',str(binary)],check=True)
    for a in [0,1,4]:positive(a,0,4**a)
    for r,u in [(Q-1,3**18-1),(0,3**18-1),(Q-1,0),(1,1),(3**17,3**8),(71,2)]:
        for x in [1,(H-1)//2,1+sum(rng.randrange(2)*3**i for i in range(1,176))]:positive(r,u,x)
    for which in ['first','random','last']:test_slice(which)
    print('All controls passed.')
