#!/usr/bin/env python3
"""Check pinned source bytes and the recorded import inventory; use Audit.lean for axioms."""
from pathlib import Path
import hashlib, json, re, sys
R = Path(__file__).resolve().parents[1]
F = R/'formal'
imp = re.compile(r'^(?:public\s+|private\s+)?import\s+([\w.]+)', re.M)
def digest(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def blob(p):
    b=p.read_bytes()
    return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def check(ok, message):
    if not ok: raise SystemExit('SOURCE-FAIL: '+str(message))
src=json.loads((R/'source-rank/UPSTREAM_PROVENANCE.json').read_text())
originals=src['files']+src['mathematical_source']
doc=src.get('documentation',{})
if isinstance(doc,dict) and doc.get('local_path'): originals.append(doc)
for x in originals:
    p=R/'source-rank'/x['local_path'];check(blob(p)==x['blob_sha'],p)
ii=json.loads((R/'source-paperii/SOURCE_MANIFEST.json').read_text())
for x in ii['files']:
    p=R/'source-paperii/upstream'/x['path'];check(blob(p)==x['sha'],p)
active=set();counts={}
for name,orig,compat in [('UPSTREAM_COMPAT_MANIFEST.json','source-rank/upstream','upstream-compat'),('PAPERII_COMPAT_MANIFEST.json','source-paperii/upstream','paperii-compat')]:
    m=json.loads((F/name).read_text());declared=set()
    for x in m['files']:
        p=R/orig/x['path'];q=F/compat/x['path']
        check(digest(p)==x['original_sha256'],p)
        if x['compat_sha256'] is None: check(not q.exists(),q)
        else:
            check(digest(q)==x['compat_sha256'],q);declared.add(q)
    check(set((F/compat).rglob('*.lean'))==declared,compat)
    active|=declared;counts[compat]=len(declared)
roots=sorted((F/'PSDHighGirth').rglob('*.lean'));pending=roots[:];seen=set()
while pending:
    p=pending.pop()
    if p in seen:continue
    seen.add(p)
    for m in imp.findall(p.read_text()):
        if m.startswith('PSDHighGirth.'):d=F
        elif m.startswith('OAI.'):d=F/'upstream-compat'
        elif m.startswith('MatchingPolytope.'):d=F/'paperii-compat'
        else:continue
        q=d/Path(*m.split('.')).with_suffix('.lean');check(q.exists(),q);pending.append(q)
check(active<=seen,'unused active compatibility copy')
agg=F/'PSDHighGirth.lean'
expected={'.'.join(p.relative_to(F).with_suffix('').parts) for p in roots}
check(expected<=set(imp.findall(agg.read_text())),'aggregate omits local modules')
out={'status':'PASS','scope':'Pinned source bytes and import closure; kernel axioms checked separately.','original_openai_files_verified':len(originals),'original_paperii_files_verified':len(ii['files']),'project_modules':len(roots),'compatibility_modules':counts,'active_lean_files':len(seen),'files':[{'path':p.relative_to(R).as_posix(),'sha256':digest(p)} for p in sorted(seen,key=lambda p:p.relative_to(R).parts)],'aggregate_sha256':digest(agg),'axiom_audit_sha256':digest(F/'Audit.lean')}
record=F/'SOURCE_INTEGRITY.json'
if '--write' in sys.argv:
    record.write_text(json.dumps(out,indent=2)+'\n')
else:
    check(record.is_file(),'missing SOURCE_INTEGRITY.json; use --write only after reviewed source edits')
    check(json.loads(record.read_text())==out,'current source inventory differs from SOURCE_INTEGRITY.json')
print(json.dumps({k:v for k,v in out.items() if k!='files'},indent=2))
