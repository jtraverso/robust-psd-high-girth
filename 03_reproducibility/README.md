# Reproducing Preprint 1.0

Run the following checks from the root of an unmodified checkout or an extracted release ZIP with Python 3.10 or later.

~~~sh
python -X utf8 03_reproducibility/verify_package.py
python -X utf8 05_formalization/scripts/verify_sources.py
python -X utf8 02_validation/verify_additive_completion.py --output ../finite-replay.json
~~~

Compare the last report with [the finite report](../02_validation/finite-verification.json) as JSON. The finite tests cover 16 constructed instances and 117 parameter cases. They do not prove asymptotic claims.

## Lean

On Linux with Git, Bash and elan, use a new directory outside this checkout. The script downloads pinned dependencies and builds the target and audit. The archived logs are in [independent-replay](../04_integrity/independent-replay/).

~~~sh
python -X utf8 03_reproducibility/rebuild_formal.py --workspace ../psd-replay --get-cache
~~~

Alternatively, in 05_formalization/formal run the commands below. The project pins Lean 4.35.0-rc3 and Mathlib c55e6e786f49471c72fbddbec5415808896aec1e.

~~~sh
bash lakew exe cache get
bash lakew build PSDHighGirth
bash lakew env lean Audit.lean
~~~

## Manuscripts

With XeLaTeX, BibTeX, Latin Modern, unicode-math, enumitem and TikZ installed, run the following command from the release root. It builds both PDFs in a new directory. PDF bytes may vary with the TeX distribution and build time.

~~~sh
python -X utf8 03_reproducibility/build_manuscript.py ../psd-pdf
~~~

The original receipt records the unpublished state at the time of the independent build. It is preserved byte for byte. The edition is identified in [the publication metadata](../04_integrity/PUBLICATION-METADATA.json).
