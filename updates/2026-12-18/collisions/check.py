from pathlib import Path
from html.parser import HTMLParser
from collections import Counter
import re
class Check(HTMLParser):
 def __init__(self):
  super().__init__()
  self.ids=[];self.href=[];self.tags=Counter()
 def handle_starttag(self,tag,attrs):
  self.tags[tag]+=1
  d=dict(attrs)
  if 'id' in d:self.ids.append(d['id'])
  if 'href' in d:self.href.append(d['href'])
  assert 'src' not in d
C=Check()
raw=Path('../Erdos406-collisions.html').read_text()
C.feed(raw);C.close()
assert not set(x[1:] for x in C.href if x.startswith('#')).difference(C.ids)
assert len(C.ids)==len(set(C.ids))
assert C.tags['math']>250 and C.tags['h1']==12 and C.tags['script']==1
assert '<merror' not in raw
print('Internal links, unique IDs, offline dependencies and MathML passed', C.tags['math'], 'math elements')
