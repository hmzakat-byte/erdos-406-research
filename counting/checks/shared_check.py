"""Run the numerical checks for the refined count in the assembled directory."""
from pathlib import Path
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
here=Path(__file__).resolve().parent
scripts=('transfer higher_cert shared_small leadnew extra_plain extra_lifts '
         'shared_next shared_anchor primitive_extra shared_balance').split()
for script in scripts:
    print('Checking',script,flush=True)
    subprocess.run([sys.executable,'-B',str(here/(script+'.py'))],cwd=here,check=True)
print('All numerical checks for the refined count passed.')
