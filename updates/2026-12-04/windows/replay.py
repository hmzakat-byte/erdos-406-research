"""Recompute both parts of the finite certificate. Run from this directory."""
import sys,subprocess
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import windows as w
if not __debug__:raise RuntimeError('assertions required')
if __name__=='__main__':
    special={(c,(0,q,7,8,9,10,11)) for c,q in [(1,4),(1,5),(1,6),(2,6)]}
    cases=[(c,h) for h in w.patterns(12) for c in (1,2)]
    assert len(cases)==924
    rows=Path('windows.txt').read_text().splitlines()
    assert len(rows)==924
    expected={(int(c),tuple(map(int,h.split(',')))):int(k) for c,h,k in map(str.split,rows)}
    assert set(expected)==set(cases)
    assert {case for case,k in expected.items() if k==0}==special
    with ProcessPoolExecutor(max_workers=3) as pool:
        for c,h,k in pool.map(w.evaluate,[x for x in cases if x not in special],chunksize=2):
            assert 0<k==expected[c,h]
    print('First 920 passed',flush=True)
    logs=[]
    for c,h in sorted(special):
        q=h[1]
        subprocess.run([sys.executable,'short.py',str(c),str(q)],check=True)
        out=subprocess.check_output(['node','dfs.js',f'small{c}{q}.json'],text=True)
        logs.append(out.strip().splitlines()[-1])
        print(logs[-1],flush=True)
    assert logs==Path('fallback.txt').read_text().splitlines()
    subprocess.run([sys.executable,'check.py'],check=True)
    subprocess.run([sys.executable,'verify.py'],check=True)
