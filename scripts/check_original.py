"""Check the two displayed estimates with the exterior-power equations expanded."""
import subprocess, json, os, pathlib, hashlib, re
from pathlib import Path
os.chdir(Path(__file__).resolve().parents[1])
out=Path('audit')
out.mkdir(exist_ok=True)
reports=[]
for test, index in [('OriginalHolder','1'), ('OriginalDini','2')]:
    path=Path('scripts')/(test+'.lean')
    code=path.read_text()
    assert 'import MAKH\n' in code
    assert not re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe|opaque)\b',code)
    assert all(x in code for x in ['realWedge','ContMDiff','sSup (Set.range u) = 0','∃! w'])
    entry='MAKH.PaperOne.theorem_1_'+index
    log=out/(test+'.log')
    args=['lake','env','lean','-j1','-DautoImplicit=false','-DwarningAsError=true',str(path)]
    with log.open('wb') as f:
        sub=subprocess.run(args,stdout=f,stderr=subprocess.STDOUT)
    if sub.returncode:
        print(log.read_text()[-1200:])
        raise SystemExit(sub.returncode)
    assert "'"+entry+"' depends on axioms: [propext, Classical.choice, Quot.sound]" in log.read_text()
    reports.append(dict(entry=entry, command=' '.join(args),exit=sub.returncode,
                        sha256=hashlib.sha256(path.read_bytes()).hexdigest(),output=log.name))
    print(entry,'PASS',flush=True)
(out/'original.json').write_text(json.dumps(reports,indent=2)+'\n')
