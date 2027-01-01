from pathlib import Path
import sys, subprocess, shutil
work = Path(sys.argv[1]).resolve()
shutil.copytree(Path(__file__).resolve().parents[1]/'01_manuscript',work)
for lang in ('en','es'):
    for tool in ('xelatex','bibtex','xelatex','xelatex'):
        args = ['-no-shell-escape','-halt-on-error','-interaction=nonstopmode'] if tool=='xelatex' else []
        subprocess.run([tool,*args,'paper-'+lang],cwd=work,check=True)
