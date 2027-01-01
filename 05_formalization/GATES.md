# Preprint 1.0 — Formal verification gates

**January 1, 2027 · Certified scope.**

The compiled formal scope passes the current build, transitive axiom audit,
and source-integrity checks. Manuscript-to-Lean equivalence is reviewed
separately in `../02_validation/MANUSCRIPT-COVERAGE.md`; the table below does
not infer that equivalence from declaration counts.

The current records are `CERTIFICATE.json`, `formal/SOURCE_INTEGRITY.json`,
and the independent receipt and logs in `../04_integrity/independent-replay/`.
The independent GitHub-hosted run completed 3,829 jobs and reproduced the
archived audit byte for byte. No formal source changes follow that replay.

| Gate | Status | Certified scope |
|---|---|---|
| Required shifted source S | CERT PASS | Exponential PSD rank of the actual odd-cut/perfect-matching matrix at fixed shift 1/2; internally proved |
| General additive completion | CERT PASS | Arbitrary eligible finite G; exact order card(V)+2^g; cubicity, girth, connectivity, and fixed exterior matching |
| Exposed faces | CERT PASS | Real affine maps, exact images in both full and perfect matching polytopes, and both inverses; properness in the full polytope |
| Selector classification | CERT PASS | Every actual perfect matching projects to K_n; unique extension; real graph and coordinate interfaces |
| Completion trace | CERT PASS | Exact count (d+2^g−4)/2 of real augmentations and invariants at every state |
| Robust transfer | CERT PASS | Full matching polytope; arbitrary affine PSD lifts; finite test factorization of order q+1 without Slater |
| Exact complementary-row tolerance | CERT PASS | Sufficiency and necessity for the actual selected tests, via a concrete tight matching |
| Theorem A | CERT PASS | Inverse-polynomial error, logarithmic girth, optimized exponent, every large even source index, same family for a≥1 |
| Theorem B | CERT PASS | One family chosen before every fixed a>0; explicit lower bound and every-polynomial consequence |
| Critical asymptotics | CERT PASS | Quantified O_b(1) girth remainder, bilateral order scale, and three Tendsto limits for B |
| Restricted parameter optimality | CERT PASS | Finite source-size ceiling derived from validity of the actual tests; no PSD-complexity upper bound asserted |
| Powered sparse PSD hulls | CERT PASS | Matrix identity for r≥2 and A/B in original intrinsic edge coordinates |
| Degree relaxation | CERT PASS | Actual affine constraints, error ≤1/(g−1)≤2/g, and exactly 5N/2 inequalities in cubic graphs |
| Central manuscript wrapper | CERT PASS | Literal error 1/N and exponent sqrt(N/log N); `Manuscript.central_barrier_inverse_order` |
| Expanded source wrapper | CERT PASS | Actual odd-cut/perfect-matching entries and arbitrary real PSD factor order; `ManuscriptSourceAudit.actual_factor_order_exponential` |
| Exact complete-graph consequence | CERT PASS | Every arbitrary real affine PSD lift of the ordinary perfect-matching polytope of K_n has exponential order; no symmetry assumption |
| Fixed target girth | CERT PASS | Arbitrarily large cubic, 2-connected hosts of girth at least fixed g≥4; error 1/N and rate 2^{c_g√N} |
| Faster common family | CERT PASS | One host sequence chosen before a>0; exact rate 2^{N^{1/(2 log₂ log₂ N)}}; order tends to infinity; every-polynomial endpoint |
| New intrinsic powered consequences | CERT PASS | Faster common and fixed-girth families in H.edgeSet coordinates, for all real powers r≥2 |
| Aggregate compilation | PASS | 150 local modules, 23 active imported proof modules, 3,829 build jobs |
| Transitive axiom audit | PASS | 3,337 declarations, including 2,736 theorem declarations/auxiliary proofs; private declarations included |
| Original source provenance | PASS | 105 originals: 80 OpenAI source/reference files and 25 Paper II sources verified against pinned Git blobs |

Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`. No additional
axiom or unsafe declaration survives the audit. The fixed-half source and
main endpoints introduce no unproved external research input; no solver or
Certo certificate is a trusted Lean premise. The declaration counts include generated
auxiliaries and do not measure the number of novel theorems.

## Scope boundaries

The source proof certifies the fixed shift 1/2 used by the paper; it does not
assert the source theorem for every ρ in (0,1). The transfer/tolerance lemmas
can use a general shift without implying that broader source result.

Constant-error hardness and the sharp transition toward inverse-logarithmic
accuracy remain OPEN research directions. Priority/novelty review is a
publication question, not a proved theorem. The other six routes from the
original research note remain outside this formalization. No public release
has been made.
