"""Run after verify.py with lake env python3 scripts/replay.py.
Each proof module is checked in a fresh checker process, against its imports.
The import-only root contains no new constants.
"""
import concurrent.futures as fut
from pathlib import Path
import subprocess, os, csv, hashlib
os.chdir(Path(__file__).resolve().parents[1])
sources=sorted(Path('MAKH').glob('*.lean'))
assert all(not s.strip() or s.startswith(('module','public import ')) for s in Path('MAKH.lean').read_text().splitlines())
def digest(p):
    olean=Path('.lake/build/lib/lean')/p.with_suffix('.olean')
    return hashlib.sha256(b''.join(q.read_bytes() for q in [p,olean,Path(str(olean)+'.private'),Path(str(olean)+'.server')])).hexdigest()
assert set('MAKH.'+p.stem for p in sources)=={'MAKH.OneChart'} | {s.split()[-1] for s in Path('MAKH.lean').read_text().splitlines() if s.startswith('public import MAKH.')}
before={p:digest(p) for p in sources}
def check(p):
    m='MAKH.'+p.stem
    rc=subprocess.run(['leanchecker','-v',m],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                      env={**os.environ,'LEAN_NUM_THREADS':'1'},text=True)
    return m,rc.returncode,rc.stdout.strip()
with fut.ThreadPoolExecutor(max_workers=3) as executor, Path('audit/kernel.tsv').open('w',encoding='utf-8') as out:
    w=csv.writer(out,delimiter='\t',lineterminator='\n')
    w.writerow(['module','exit','message'])
    rows=[]
    for row in executor.map(check,sources):
        print(row,flush=True)
        rows.append(row)
        w.writerow(row)
        out.flush()
if any(r[1] or ('replaying '+r[0]) not in r[2] for r in rows):
    raise SystemExit(1)
with Path('audit/replayed.sha256').open('w') as out:
    for p in sources:
        assert digest(p)==before[p]
        print(before[p],'MAKH.'+p.stem,file=out)
print('Replayed',len(rows),'proof modules successfully.')
