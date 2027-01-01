# Source S: fixed positive shift, real PSD rank

## Conclusion

The exponential source theorem at the fixed positive shift rho=1/2 is
**CLOSED in this Lean development**. The file
`formal/PSDHighGirth/ShiftedRankSource.lean` compiled successfully with
`./lakew build PSDHighGirth.ShiftedRankSource` (3,674 targets in its dependency
closure). Its theorem `fixed_half_exponential` has only the standard axioms
`propext`, `Classical.choice`, and `Quot.sound`. No rank lower bound has been
introduced as a hypothesis, axiom, or opaque imported fact.
The selected OpenAI126 formalization proves an unshifted superpolynomial
theorem. Its mathematical manuscript proves a stronger positive-shift statement
by a substantially different argument; that argument is not its exported Lean
theorem.

In the definitions of PSDHighGirth/ShiftedMatchingModel.lean, the proved statement is:

    ∃ β : ℝ, 0 < β ∧
      ∃ n₀ : ℕ, ∀ n ≥ n₀, Even n →
        (2 : ℝ) ^ (β * n) ≤ (shiftedPsdRank n (1/2) : ℝ).

Rows are actual odd subsets of Fin n, columns are actual perfect matchings, and
the entry is the natural crossing count minus one plus one half. The theorem
is `PSDHighGirth.ShiftedRankSource.fixed_half_exponential`. Its proof constructs
the local channels, expanding parity graph, signed functional, Fourier square
representation, and matching realization before obtaining the contradiction.
The proof also gives `shifted_rank_gt_power`, the strict integer bound
`2^(cellCount sourceCellSize n) < shiftedPsdRank n (1/2)`.

## Pinned evidence

Upstream paths below are relative to
[openai/math at a2bbc6fd79ca59f967fa6599169d1e688ca75185](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185).
The main head observed during this audit is the same commit.

- Exact lean/docs/126.md is saved as UPSTREAM_126.md. It explicitly says that
  the selected formalization gives superpolynomial lower bounds and does not
  state the paper's exponential bound for every fixed positive shift.
- All 66 modules under lean/OAI/Combinatorics/MatchingPSD/ have been recovered
  verbatim under upstream/OAI/Combinatorics/MatchingPSD/.
- Seven TeX sections are saved under mathematical-source/, originating in
  preprints/Exponential-PSD-rank-of-positively-shifted-matching-matrices-October-5-2026/build/source/sections/.
- Five PortMatching modules and BooleanFunctions/Walsh.lean were additionally
  recovered. Blob identities are in UPSTREAM_PROVENANCE.json.

Retrieval is not a claim that every recovered file has compiled. Compiler
results and axiom audits are separate. Original sources remain intact; any
compatibility copies with narrower imports are separately identified.

## The selected proof's actual scope

MatchingPSD/Model.lean has edge rows and odd-cut rows. The odd-cut entry is
crossingCount - 1, without a shift. Its MainClaim is:

    ∀ C > 0, ∃ n₀ ≥ 4, ∀ n ≥ n₀, Even n → n^C < psdRank n.

Main.lean proves main_nat and then main : MainClaim. Its approximation degree
depends on the requested polynomial exponent. Two concrete dependencies prevent
reading this as the requested source theorem:

1. CellDecoder.cutValue_p proves an exact zero entry. The resulting zero trace
   pairings are supplied to DominationDecoder.domination_decoder as hzero.
   That decoder uses them to eliminate terms from the domination sum. Adding a
   positive shift destroys this hypothesis. In the new concrete model all
   entries are at least rho; singleton-cut entries equal rho exactly.
2. Parameters.blockSize d t = 4*(d+1)*t^4 and
   vertexSize d t = 2*blockSize d t*(t+2)+2. The proof further uses a bound by
   t^6. Thus an exponential estimate in its cell count is not an exponential
   estimate in the actual number of matching vertices. The manuscript instead
   requires an even cell size k independent of the number of cells.

These are proof dependencies, not missing syntax or theorem renaming.

## Obligations of the stronger mathematical proof

| Block | Required statement | Work that must be proved in Lean |
| --- | --- | --- |
| Local restrictions | Balanced subsets with prescribed terminal bits and equal bits on each internal matched pair have uniform marginal and variance factor tending to zero. | **CLOSED:** LocalChannels, LocalRestrictions, SliceMultiplicity, SliceSpectral, LocalTrace, LocalBinomialBounds, and LocalAveraging construct the actual finite channel and prove arbitrarily small scalar variance. FiniteMatrixAverages lifts it to matrices with exactly the same constant. |
| Orthogonal splitting | L PSD matrices admit an orthogonal projection partition with total wrongly assigned compression energy at most 2^(L-1) times the ordered overlap sum. | **CLOSED:** BinaryPSDSplitting.lean constructs the spectral split and its supported version; PSDSplitting.lean proves pinching, overlap control, and the full induction on L. The theorem exists_splitting compiled successfully. |
| Product square smoothing | Coordinate averaging admits an exact sum of matrix squares with mean fourth-order weighted Gram potential at most 2^t B^2. | **CLOSED:** TaggedFourierGram proves the actual overlap identities; MatrixFourierSquares proves square realization and weighted Gram identities; ProductSquareSmoothing proves the full product induction. ProductPSDSmoothing constructs roots of PSD input and extracts Fourier mass. ProductCubeSmoothing transports it to the actual Boolean block cube. |
| Expanding parity graph | Every sufficiently large even t admits the specified 100-regular bipartite multigraph. | **CLOSED:** Expanders/Existence and ExpandingIncidence construct the graph from 100 permutations, retaining parallel edges and ordered incidences. |
| Low-degree functional | A signed functional D has norm at most L^t, is nonnegative on squares of block degree at most t/1000, and sends disagreements minus epsilon to minus epsilon. | **CLOSED:** CutMomentMatrix and ParityFunctional prove positivity from actual small-cut Gram matrices. ParitySystem packages the internally constructed incidence graph, charges and functional with its exact evaluations and norm bound. |
| Matching realization | Fixed-size cells and auxiliary terminals realize the disagreement function as the shifted cut/matching pairing. | **CLOSED:** MatchingRealization and ConcreteMatchingBridge construct actual perfect matchings and odd cuts, prove the support crossing identity and exact averaged trace pairing, including a paired remainder. |
| Quantitative contradiction | Rank at most 2^t yields a low-degree square sum whose error contradicts the fixed negative functional value. | **CLOSED:** CubeMatrixTruncation, QuantifiedSquareApproximation, UniformSquareApproximation and ApproximationObstruction construct the approximation with explicit error. ShiftedRankParameters proves padding and t-to-n bounds; ShiftedRankSource closes the actual rank theorem. |

The manuscript chooses d=100, L=2^99, expansion coefficient 1/100 and degree
fraction tau=1/1000. Choose lambda with lambda^tau >= 64*L^4, then an even
constant k with L*lambda^2*2^(L-1)*theta_d(k) <= 1.

For epsilon = 1-rho its final bounds are:

    ||f-f_*||∞ <= 2*n*(4*L)^(-t) + n*(4*L)^(-2*t),
    |D(f-f_*)| <= 2*n*4^(-t) + n*(16*L)^(-t).

The right side tends to zero. At rho=1/2 the contradiction margin is 1/2.
Taking t the largest even integer with k*t <= n gives n < k*(t+2) and eventually
t >= n/(2*k). Hence beta can be 1/(2*k). The old growing block size cannot
justify this last conversion.

The new Lean proof uses the regularized normalization bound B=n+1. It chooses
the fixed weight `lambda=(64*L^4)^1000` and degree `D=t/1000` using natural
division. If an integer distance exceeds D, then 1000 times that distance
exceeds t; this proves the required tail estimate using only natural powers.
The final error is `2*B*(4*L)^(-t)+B*(4*L)^(-2*t)`. The signed-functional error
is less than 1/2 whenever `t >= 12*(k+1)+2` and
`B <= (k+1)*(t+2)`. This gives an explicit threshold inequality without a
separate limit theorem.

`ShiftedRankParameters` fixes theta as the inverse of
`L*lambda^2*2^(L-1)`, proves theta positive, and obtains a single common channel
radius from the proved local-channel theorem. The fixed cell size is
`k=4*sourceRadius+100`, the source exponent is `1/(2*k)`, and a certified
vertex threshold is `2*k*max(1000,12*(k+1)+2)`. The radius is specified by
classical choice from a proved finite threshold theorem; a useful numerical
value is not computed.

## Reusable results, with limits

- MatchingPSD/DeterminantNormalization.lean normalizes actual finite PSD
  factors. Its regularized row trace bound is B+1; the new proof can carry this
  harmless change of constants. It proves neither the cut channel nor Gram bound.
- MatchingPSD/PSDDuality.lean and its cone/normalization dependencies support
  the affine-test factorization bridge, developed independently of S.
- BooleanFunctions/Walsh.lean proves finite character kernel identities,
  Fourier inversion, degree bounds for sums/products and coordinate dependence.
  It can support new Fourier/parity proofs, but has no shifted matching theorem.
- PortMatching/Reduction.lean proves preservation of existence of perfect
  matchings, maximum degree three and vertex count 4*|E|-|V| under positive
  original degrees. It does not supply arbitrary stretching/girth or the affine
  face equivalence of the proposed paper.

## Search beyond the 66 selected modules

The audit inspected OAI's import index and registry, targeted trees of
BooleanFunctions, ParityLifts, PortMatching, Graphs, SparsestCut and MatrixRemoval,
and relevant tree metadata in InformationTheory, LinearAlgebra, Optimization,
Probability and RepresentationTheory. Relevant main/model sources of
BooleanFunctions, ParityLifts, PortMatching and SparsestCut were read.

ParityLifts concerns Weisfeiler–Leman equivalence; SparsestCut concerns the
Goemans–Linial gap. Neither provides the parity-functional argument above.
The independent Boolean Fourier file is the directly reusable analytic
component found.

Repository-wide code search for psdRank returned five files: MatchingPSD's
comparator, Model, Main, AffineLift and FiniteFactorization. Searches for Tseitin,
Gram potential and shiftedSlack did not locate S. Search indices are not a proof
of nonexistence of a differently named formal result. The scope conclusion
rests on actual retrieved theorem statements and dependencies.

## Concrete new Lean layer

PSDHighGirth/ShiftedMatchingModel.lean defines the actual shifted matrix, generic
real PSD factorizations and rank. Its elementary proofs cover:

- endpoint counting and positivity of odd-cut crossing counts;
- nonnegativity for rho >= 0, strict positivity for rho > 0 and entry bound n
  for rho <= 1;
- singleton-cut entries equal to rho;
- complement invariance and, for even n, a representative row of size <= n/2;
- exact equivalence of factorizations at every order after complementary-row
  restriction and therefore equality of ranks;
- diagonal factorizations of arbitrary finite nonnegative matrices, rank
  positivity and attainment;
- edge-indexed diagonal factorization at rho=1, hence rank <= n squared for
  n >= 2.

The endpoint result checks the theorem's range: a positive-shift exponential
statement cannot include rho=1. None of these model results is relabeled as S.

## Additional analytic block proved

PSDHighGirth/BinaryPSDSplitting.lean and PSDHighGirth/PSDSplitting.lean prove the
full orthogonal splitting lemma for arbitrary finite real matrices. The proof
constructs the two complementary projections from an eigenbasis of A-B. It
also proves a supported split by applying this construction to A+(I-R), B and
using a zero-trace argument to force the second projection inside R. This
avoids changing the matrix index type during induction.

The full theorem constructs L=n+1 orthogonal projections summing to identity
and proves the exact manuscript constant C_L=2^n. Auxiliary proofs establish
Frobenius pinching, superadditivity for sums of PSD matrices, and control of
overlaps after compression. No projections or overlap estimate are assumed
in the final existence theorem. Both modules have compiled on Lean 4.35.0-rc3.
These are dependencies of the now completed shifted-rank theorem. The
subsequent product smoothing proof keeps every projected matrix in a common
row coordinate type, so the projections may depend on previous columns and
remaining inputs but never on a future independent column. Fourier mass is
extracted by Cauchy--Schwarz over the original column dimension, without a
bound on the much larger row dimension.

The kernel audit file `SourceKernelChecks.lean` checks the source model,
splitting, Fourier, product smoothing, truncation, numerical obstruction and
final source theorem. Its output is `SOURCE_KERNEL_AUDIT.txt`; every listed
declaration uses only the three standard axioms stated above. The complete
source theorem is also audited directly by its build log,
`formal/logs/shifted-rank-source.log`.
