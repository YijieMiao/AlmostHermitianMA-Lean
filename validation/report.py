"""Compare file, declaration and replay inventories. Run from the project's root."""
from pathlib import Path
import json, collections, re, sys, csv
def require(cond,text):
    if not cond: raise SystemExit(text)
logs=Path(sys.argv[1]); out=Path(sys.argv[2]); out.mkdir(exist_ok=True,parents=True)
roots=['MAKH','DiniEndpoint','Geometry','Paper']
modules=set(roots)
for name in roots:
    modules.update('.'.join(p.with_suffix('').parts) for p in Path(name).rglob('*.lean'))
decls=[]; seen={}
for s in (logs/'Inventory.log').read_text().splitlines():
    if s.startswith('MODULE\t'):
        _,name,k=s.split('\t')
        require(name not in seen,name); seen[name]=int(k)
    elif s.startswith('DECL\t'): decls.append(json.loads(s[5:]))
    else: raise SystemExit(s[:160])
require(modules==set(seen), str(modules.symmetric_difference(set(seen))))
require(collections.Counter(d['module'] for d in decls)==collections.Counter({m:n for m,n in seen.items() if n}),"Declaration counts do not match")
for d in decls:
    require(d['ok'] and set(d['axioms']) <= {'propext','Classical.choice','Quot.sound'} and d['kind']!='axiom', d['declaration'])
replay={}
for line in (logs/'finalreplay.log').read_text().splitlines():
    if line.startswith('replayed '):
        _,m,k=line.split()
        require(m not in replay,m); replay[m]=int(k)
    if line.startswith('runtime '):raise SystemExit(line)
require(set(replay)==modules,"Missing replay entries")
require(all(replay[m]==seen[m] for m in seen),"Replay count mismatch")
require('Accepted %d modules including the root, %d declarations'%(len(seen),sum(replay.values())) in (logs/'finalreplay.log').read_text(),"No final kernel result")
with (out/'modules.tsv').open('w') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n')
    w.writerow(['module','declarations','kernel replay'])
    for m in sorted(modules): w.writerow([m,seen[m],replay[m]])
with (out/'declarations.tsv').open('w') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n')
    w.writerow(['module','line','name','kind','private','internal','axioms'])
    for d in decls:
        w.writerow([d['module'],d['line'],d['declaration'],d['kind'],d['private'],d['internal'],','.join(sorted(d['axioms']))])
print('Source files matched exactly.',len(seen),'modules,',len(decls),'module entries,',sum(replay.values()),'replayed,','without exclusions.')
