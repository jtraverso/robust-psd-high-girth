# Reproducible Lean environment — Preprint 1.0



The current project pins Lean `4.35.0-rc3` (compiler commit
`470d5ce1400764999581fd26d5d72b00d990b0f4`) and Mathlib
`c55e6e786f49471c72fbddbec5415808896aec1e`. Every other dependency revision
is fixed in `lake-manifest.json`. The source distribution excludes `.lake`,
compiler installations, dependency caches, and generated local objects.
Caches are build artifacts, never theorem hypotheses.

The current aggregate contains 150 local modules and 23 active OpenAI/Paper II
compatibility modules.

See the [reproduction instructions](../../03_reproducibility/README.md) and [execution receipt](../../04_integrity/independent-replay/REBUILD_RECEIPT.json).
