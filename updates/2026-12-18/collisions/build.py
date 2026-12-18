from pathlib import Path
import os, re, subprocess
os.chdir(Path(__file__).resolve().parent)
files=['intro.md','trial/energy.md','formal/collision.md','nyx/runs.md','shift/shift.md','shift/finite.md','point/trade.md','point/law.md','average/average.md','amplify/labels.md','amplify/switch.md','amplify/trails.md']
parts=[]
for i,f in enumerate(files):
    s=Path(f).read_text().strip()
    s=re.sub(r'^# (.+)$',r'# \1 {#part'+str(i)+'}',s,count=1,flags=re.M)
    for j,g in enumerate(files):
        s=s.replace(']('+os.path.relpath(g,Path(f).parent)+')','](#part'+str(j)+')')
    s=re.sub(r'\\tag\{(\d+)\}',r'\\qquad (\1)',s)
    parts.append(s)
subprocess.run(['pandoc','-f','markdown','--standalone','-M','lang=en','-M',
    'pagetitle=Erdős 406 · Counting repeated ternary blocks','--mathml','--toc','--toc-depth=1',
    '-H','style.html','-B','lab.html','-o','../Erdos406-collisions.html'],
    input='\n\n'.join(parts)+'\n',text=True,check=True)
