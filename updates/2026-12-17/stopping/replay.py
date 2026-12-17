"""Run in the stopping directory using Python 3.10+ without -O."""
from pathlib import Path
import os,subprocess,sys,tempfile,argparse
if not __debug__: raise RuntimeError("Enable assertions")
os.chdir(Path(__file__).resolve().parent)
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument("--full",action="store_true",help="also rerun the four large searches")
args=ap.parse_args()
os.environ.setdefault("OMP_NUM_THREADS","7")
os.environ["PYTHONDONTWRITEBYTECODE"]="1"
def check(cmd,log,ordered=True):
    print("Checking",log,flush=True)
    s=subprocess.check_output(cmd,text=True).splitlines()
    t=Path(log).read_text().splitlines()
    if not ordered: s,t=sorted(s),sorted(t)
    if s!=t:
        i=next((i for i,(a,b) in enumerate(zip(s,t)) if a!=b),min(len(s),len(t)))
        raise RuntimeError(f"{log}, line {i+1}, produced {s[i:i+1]}, expected {t[i:i+1]}")
def cpp(name,log,*flags):
    with tempfile.TemporaryDirectory() as td:
        target=str(Path(td)/"test")
        subprocess.run(["g++","-std=c++17","-O3","-fopenmp",*flags,name+".cpp","-lgmpxx","-lgmp","-o",target],check=True)
        check([target],log,False)
if args.full:
    cpp("stops/stop","stops/results.txt")
    cpp("stops/rational","stops/fraction.txt","-DDIVISOR=728")
    cpp("twist/coupled","twist/rows.txt")
    cpp("twist/recode","twist/recode.txt")
cpp("stops/small","stops/small.txt")
for script,log in [
        ("stops/verify","stops/checks"),("twist/verify","twist/checks"),
        ]:
    check([sys.executable,script+".py"],log+".txt")
subprocess.run([sys.executable,"tables.py"],check=True)
print("Full run passed." if args.full else "Default checks passed. Use --full for the four large searches.")
