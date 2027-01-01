from pathlib import Path
import hashlib, json, re
p=Path(__file__).resolve().parents[1]
def require(ok,msg):
    if not ok: raise SystemExit(str(msg))
def check(k,digest):
    f=p/k
    require(f.is_file() and hashlib.sha256(f.read_bytes()).hexdigest()==digest,k)
manifest=p/'04_integrity/SHA256SUMS.txt'
paths=set()
for row in manifest.read_text(encoding='utf8').splitlines():
    d,k=row.split('  ',1)
    require(k not in paths and (p/k).resolve().is_relative_to(p),k)
    paths.add(k)
    check(k,d)
require(paths=={x.relative_to(p).as_posix() for x in p.rglob('*') if x.is_file() and x!=manifest and not {'.git','.lake','__pycache__'}.intersection(x.relative_to(p).parts)},'Unexpected file inventory')
cert=json.loads((p/'05_formalization/CERTIFICATE.json').read_text(encoding='utf8'))
for tag,key in [('build','log'),('kernel_audit','log'),('execution_record','path'),('source_integrity','record')]:
    check(cert[tag][key],cert[tag]['sha256'])
check(cert['independent_replay']['archive'],cert['independent_replay']['archive_sha256'])
coverage=(p/'02_validation/MANUSCRIPT-COVERAGE.md').read_text(encoding='utf8')
for lang,sd in [('en','sections'),('es','sections-es')]:
    tex=''.join(x.read_text(encoding='utf8') for x in (p/'01_manuscript'/sd).glob('*.tex'))
    labels=set(re.findall(r'\\label\{((?:lem|cor|prop|thm):[^}]+)\}',tex))
    require(len(labels)==28 and all('`'+x+'`' in coverage for x in labels),(lang,len(labels),labels-set(re.findall('`([^`]+)`',coverage))))
    for suffix in ('.md','.tex'):
        text=(p/'01_manuscript'/('paper-'+lang+suffix)).read_text(encoding='utf8')
        require('https://doi.org/10.5281/zenodo.25880075' in text and 'https://github.com/jtraverso/robust-psd-high-girth' in text,lang)
print('PASS:',len(paths),'SHA-256 entries, both sets of 28 labels, citation links and replay evidence.')

