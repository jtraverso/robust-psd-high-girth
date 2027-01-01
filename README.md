# Robust PSD complexity on cubic high-girth graphs

**Juan Pablo Traverso Gianini** · Preprint 1.0 · January 1, 2027  
[DOI 10.5281/zenodo.25880075](https://doi.org/10.5281/zenodo.25880075) · [Release and complete archive](https://github.com/jtraverso/robust-psd-high-girth/releases/tag/v1.0)

How hard is it to approximate the matching polytope of a graph with just three edges at each vertex and no short cycles?

For arbitrarily large $N$, there is a simple cubic, 2-vertex-connected graph on $N$ vertices of girth at least $\log_2 N-1$ for which every multiplicative outer approximation of relative error $1/N$ requires a real affine positive semidefinite lift of matrix order at least

$$2^{\Omega(\sqrt{N/\log N})}.$$

The paper also gives bounds for each fixed inverse-polynomial accuracy and a construction that works simultaneously for all such accuracies. The proof uses the shifted matching-matrix theorem of OpenAI at shift $1/2$.

| Manuscript | PDF | Markdown | LaTeX |
|---|---|---|---|
| English | [Read](01_manuscript/paper-en.pdf) | [Text](01_manuscript/paper-en.md) | [Source](01_manuscript/paper-en.tex) |
| Español | [Leer](01_manuscript/paper-es.pdf) | [Texto](01_manuscript/paper-es.md) | [Fuente](01_manuscript/paper-es.tex) |

## Proofs and reproduction

The [statement index](02_validation/MANUSCRIPT-COVERAGE.md) maps all 28 numbered results to the [Lean companion](05_formalization/README.md). The [archived replay](04_integrity/independent-replay/REBUILD_RECEIPT.json) built 150 project modules and 23 active dependency modules. The [axiom audit](04_integrity/independent-replay/logs/axiom-audit-1.log) checked 3,337 declarations, including generated auxiliaries, against the three standard Lean axioms.

[Reproduction instructions](03_reproducibility/README.md) · [File hashes](04_integrity/SHA256SUMS.txt) · [Citation](CITATION.cff) · [Attribution](NOTICE.md) · [Licenses](LICENSE.md)
