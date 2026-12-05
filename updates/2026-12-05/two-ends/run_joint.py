import subprocess,os,concurrent.futures as futures
from pathlib import Path
exe=Path('joint.exe' if os.name=='nt' else 'joint').resolve()
def run(i):
    out=subprocess.check_output([str(exe),str(i),'128'],text=True)
    if not out.splitlines()[-1].startswith('end '):raise RuntimeError(i)
    Path('pair%03d.txt'%i).write_text(out)
if __name__=='__main__':
    with futures.ThreadPoolExecutor(8) as p:
        list(p.map(run,range(128)))
