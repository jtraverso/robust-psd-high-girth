# Preprint 1.0 manuscript-to-Lean correspondence

**Status:** source-level semantic correspondence reviewed for Sections 1–7,
including the two new corollaries, the faster common family, and the
strengthened quantifier order in the introduction. All **28 numbered
theorems, lemmas, propositions, and
corollaries** are mapped to supporting Lean endpoints below. Sections 8–9
contain no additional numbered mathematical statements. The final editorial revision retains all 28 labels, hypotheses, and conclusions in both languages.

This inventory refers to the sources under `05_formalization/formal/`.
The independent execution and transitive axiom audit are recorded in
`04_integrity/independent-replay/`. The earlier semantic correspondence
review and name checks retain their original scope; they are not inferred
from the independent audit counts.

**Formal execution: PASS.** The clean aggregate build completed 3,829 jobs. The transitive audit checked 3,337 declarations, including 2,736 theorem declarations and generated auxiliaries, across 150 project modules and 23 active local dependency modules. Only `propext`, `Classical.choice`, and `Quot.sound` occur.
Execution counts are not counts of numbered mathematical results.

Each row identifies the **actual LaTeX label**, its mathematical content,
and exact Lean declarations. Several written statements combine formal
endpoints. Their combination is identified rather than attributing an
entire assertion to a narrower theorem. Module paths below are relative to
`05_formalization/formal/PSDHighGirth/`, except for identified dependencies.

## 1. Conventions and coordinate meaning

The written `P_M(H)` is the convex hull of **all** matching incidence
vectors, including the empty matching. Its principal implementation is
`PSDHighGirth.MatchingPolytope.polytope` in `MatchingPolytope.lean`.
The perfect-matching polytopes are separate objects:
`PSDHighGirth.CompleteMatchingCoordinates.perfectMatchingPolytope`,
`PSDHighGirth.MatchingPolytope.graphPerfectPolytope`, and equivalent
graph-pairing coordinate models used for the selector.

The lift definition is `PSDHighGirth.HasAffinePSDLift` in
`AffineLiftTransfer.lean`: an actual affine image of an affine slice of the
real PSD cone, measured by matrix order. There is no strict-feasibility,
symmetry, or tight-row assumption. Formal statements bound **every** finite
lift order `q`; the paper's minimum order, with value infinity when no
finite lift exists, is the equivalent conventional formulation.

Most core modules use an ordered coordinate for every possible edge, with
nonedges forced to zero. The paper uses the intrinsic space `R^{E(H)}`.
The following proved interfaces preserve the matrix order and approximation
error.

| Coordinate statement | Exact endpoint | Module |
|---|---|---|
| Zero extension of the intrinsic matching polytope | `PSDHighGirth.PaperII.extend_matchingPolytope` | `PaperII.lean` |
| Intrinsic approximation and lift extend with the same `q` and error | `PSDHighGirth.PaperII.intrinsic_matching_approximation` | `PaperIIIntrinsic.lean` |
| Corresponding transfer for powered PSD hulls | `PSDHighGirth.PaperII.intrinsic_powered_approximation`; `PSDHighGirth.PaperII.intrinsic_lower_bound_transfer` | `PaperIIIntrinsic.lean` |

These interfaces apply whenever a terminal matching theorem below uses
ordered-pair coordinates. The matrix-valued affine-slice definition in Lean
and the symmetric-matrix definition in the paper are equivalent: the PSD
slice already consists of symmetric matrices, and restricting its affine
subspace and map does not change its image or matrix order.

## 2. Main theorems and the rank source

| LaTeX label | Written assertion and correspondence | Exact endpoint and module |
|---|---|---|
| `thm:central` | Literal error `1/N` and exponent `sqrt(N/log N)`, with positive constant chosen before the threshold and body. The wrapper gives arbitrarily large hosts; the source-indexed family gives the stated sequence. | `PSDHighGirth.Manuscript.central_barrier_inverse_order` — `ManuscriptCentral.lean`; `PSDHighGirth.balanced_family_on_source` — `BalancedFamily.lean` |
| `thm:accuracy` | One positive exponent constant is fixed before every `a>0`; the graph family may depend on `a`. The explicit `robustExponentConstant` is independent of `a`. Every sufficiently large even source order is allowed. In `balanced_family_on_source`, the host is chosen before all `a≥b`; choosing `b=1` gives the same family for every `a≥1`. | `PSDHighGirth.main_theorem_A`; `PSDHighGirth.robustExponentConstant_pos` — `MainTheoremA.lean`; `PSDHighGirth.balanced_family_on_source` — `BalancedFamily.lean` |
| `thm:common` | One graph sequence and one constant precede every accuracy exponent. The threshold may depend on `a`. Parameters are exactly `2^(k+4)` and `(k+4)^2`. | `PSDHighGirth.MainTheoremB.universal_family`; `PSDHighGirth.MainTheoremB.commonHost_spec`; `PSDHighGirth.MainTheoremB.family_order_bounds`; `PSDHighGirth.MainTheoremB.family_girth_log`; `PSDHighGirth.MainTheoremB.family_unbounded`; `PSDHighGirth.MainTheoremB.every_precision` — `MainTheoremB.lean` |
| `thm:fast-common` | A second graph sequence is fixed before every `a>0`, using `h=k+8`, source order `2^h`, and target girth `h*ceil(log₂ h)`. Eventually for each fixed `a`, every admissible set and affine lift have order at least `2^(N^(1/(2*log₂(log₂ N))))`, with exactly the displayed denominator `2` and no hidden multiplier in the exponent. Only the threshold depends on `a`. The dyadic order bounds imply order tending to infinity, also exposed as an explicit `Tendsto` endpoint. | `PSDHighGirth.FastCommonFamily.universal_family`; `PSDHighGirth.FastCommonFamily.every_precision`; `PSDHighGirth.FastCommonFamily.every_precision_source`; `PSDHighGirth.FastCommonFamily.commonHost_spec`; `PSDHighGirth.FastCommonFamily.family_order_bounds`; `PSDHighGirth.FastCommonFamily.family_girth_log` — `FastCommonFamily.lean`; `PSDHighGirth.FastCommonParameters.girth_ge_index`; `PSDHighGirth.FastCommonParameters.every_precision` — `FastCommonParameters.lean`; `PSDHighGirth.FastCommonRate.source_rate_bound` — `FastCommonRate.lean`; `PSDHighGirth.FastCommonFamily.family_order_tends_to_infinity`; `PSDHighGirth.FastCommonFamily.every_polynomial` — `FastCommonGrowth.lean` |
| `thm:source` | The half-shifted odd-cut/perfect-matching matrix has exponential real PSD rank eventually over even source orders. All odd rows, all perfect-matchings, and arbitrary real PSD factors are used. | `PSDHighGirth.ShiftedRankSource.fixed_half_exponential` — `ShiftedRankSource.lean`; `PSDHighGirth.ManuscriptSourceAudit.actual_factor_order_exponential` — `ManuscriptSource.lean` |
| `cor:exact-complete-pm` | Every sufficiently large even complete-graph order has exponential lower bound for every unrestricted real affine PSD lift of its ordinary perfect-matching polytope. Valid internal-edge affine tests give the actual half-shift matrix with factor order `q+1`. The terminal theorem uses the strict integer source obstruction to remove that additive one; it is stronger than the manuscript's eventual constant `beta/2`. | `PSDHighGirth.ExactPerfectMatching.shifted_factors_of_perfect_lift`; `PSDHighGirth.ExactPerfectMatching.exact_perfect_matching_exponential` — `ExactPerfectMatching.lean`; `PSDHighGirth.CompleteMatchingCoordinates.perfectMatchingPolytope` — `CompleteMatchingCoordinates.lean` |

The source is attributed to Theorem 1.1 of the pinned OpenAI source
manuscript, cited as `OpenAI2026Shifted`. The internal proof covers the
required `rho=1/2` specialization. The description of the source's broader
`0<rho<1` theorem is a citation, not a claim that every shift is formalized
here. The raw-factor wrapper expands the row, column, and matrix-entry
definitions and takes no source-rank hypothesis.

The exact perfect-matching consequence concerns `PM(K_n)`, not the full
matching polytope denoted `P_M(H)` elsewhere. Its factorization is obtained
from the tests `|U|-1+1/2-2*x(E[U])`, exactly as in the written proof.
`ExactPerfectMatching.perfect_subset_full` justifies using the existing
odd-set inequality to establish their validity. No symmetry or convexity
premise is added to the lift theorem.

The paper keeps the affine `q+1` loss visible and uses
`2^(beta*n)-1 ≥ 2^((beta/2)*n)` eventually. Its Section 6 constants are
therefore weaker than the terminal Lean constants. This is intentional:
the formal proof uses the strict integer source bound to remove the
additive one more sharply. No displayed manuscript constant exceeds its
supporting formal lower bound.

For `thm:accuracy`, the written proof can take
`c = (sourceExponent/2)*sqrt(log(2)/2)`, whereas the terminal theorem uses
`robustExponentConstant = sourceExponent*sqrt(log(2)/2)`. Both are positive
and independent of `a`. Thus moving `exists c>0` before `forall a>0` is
supported. `balanced_family_on_source` fixes `g,H` before `forall a≥b`,
which verifies the common-family assertion for all `a≥1`. The separate
universal-family theorem fixes `commonHost` and a positive constant before
`a>0`; only its eventual threshold depends on `a`.

The faster family is a distinct fixed sequence, not a change to the
quadratic-girth family in `thm:common`. In the new proof in Section 6,
`C_h≤2^(3h)`, `g_h≥3h`, and `a*ceil(log₂ h)≥3` give the exact approximation
budget. The logarithmic inversion is
`log₂ N/(2*log₂(log₂ N))≤3h/4`, proved in
`FastCommonRate.log_fraction_bound`. Its denominator is positive because
`h≥8` and `log₂ N≥g_h≥h`. `FastCommonRate.eventual_rate_bound` absorbs any
fixed positive source constant, which justifies the literal coefficient
one in the displayed rate. The Lean integer `Nat.clog 2 h` is the
nonnegative integer ceiling of `log₂ h` in this range; the identification
is used explicitly through `Real.natCeil_logb_natCast` in the rate proof.

No separate convexity hypothesis is required on any approximating set:
all terminal statements quantify `K : Set ...` without such a premise.
Any set possessing an affine PSD lift is automatically convex; the
manuscript assigns complexity infinity when no finite lift exists.

## 3. Selector core

| LaTeX label | Written assertion and correspondence | Exact endpoint and module |
|---|---|---|
| `lem:selector` | Exact order, degrees, vertex-deletion connectivity, girth `6t+3`, actual perfect-matching bijection, and deficit count and identity. | `PSDHighGirth.Selectors.core_order`; `PSDHighGirth.Selectors.core_order_even`; `PSDHighGirth.Selectors.core_degree_two_or_three` — `Selectors/CoreGraph.lean`; `PSDHighGirth.Selectors.core_connected`; `PSDHighGirth.Selectors.core_connected_after_delete` — `Selectors/CoreConnectivity.lean`; `PSDHighGirth.Selectors.core_girth` — `Selectors/CoreGirth.lean`; `PSDHighGirth.Selectors.corePairing_adjacent` — `Selectors/CoreMatching.lean`; `PSDHighGirth.Selectors.exists_basePairing_of_core`; `PSDHighGirth.Selectors.corePairing_projectCorePairing` — `Selectors/CoreProjection.lean`; `PSDHighGirth.Selectors.degree_three_vertices_count`; `PSDHighGirth.Selectors.degree_two_vertices_count`; `PSDHighGirth.Selectors.degree_two_count_even` — `Selectors/CoreCount.lean`; `PSDHighGirth.Parameters.uniform_selector_deficit_identity` — `DeficitIdentity.lean` |
| `cor:core-affine` | An affine isomorphism of the actual perfect-matching polytopes, not only a vertex bijection. | `PSDHighGirth.Selectors.CoreAffineIso.core_affine_isomorphism` — `Selectors/CoreAffineIso.lean` |
| `lem:selector-size` | Spacing and core size inequalities, and monotonicity. For integral `g≥4`, the ceiling formula equals the implemented floor formula. | `PSDHighGirth.Parameters.spacing_lower`; `PSDHighGirth.Parameters.spacing_upper`; `PSDHighGirth.Parameters.core_lower`; `PSDHighGirth.Parameters.core_upper` — `ParameterBounds.lean`; `PSDHighGirth.Parameters.coreOrder_mono` — `AsymptoticParameters.lean`; `PSDHighGirth.Parameters.selectorSpacing_le_iff` — `ParameterProfile.lean` |

The preceding minimum-spacing assertion is also supported by
`PSDHighGirth.Parameters.minimum_selector_order` in `ParameterProfile.lean`.
The completion hypotheses at this spacing are exposed by
`PSDHighGirth.Parameters.deficit_even` and
`PSDHighGirth.Parameters.deficit_at_least_two` in `ParameterBounds.lean`.
The uniform deficit identity holds for every `t≥1`, not only the later
balanced choice.

## 4. Additive completion

| LaTeX label | Written assertion and correspondence | Exact endpoint and module |
|---|---|---|
| `thm:completion` | The graph completion requires no perfect matching. If a core perfect matching exists, the composed theorem supplies the fixed exterior matching, extension of every core perfect matching, and exposed affine faces of both polytopes. | `PSDHighGirth.Graph.exists_additive_cubic_completion`; `PSDHighGirth.Graph.additive_completion_order` — `Graph/AdditiveCompletion.lean`; `PSDHighGirth.GeneralCompletion.exists_general_completion`; `PSDHighGirth.GeneralCompletion.every_pairing_extends` — `GeneralCompletionTheorem.lean` |
| `lem:remote` | A reservoir vertex avoids the first ball, the matching image of the second ball, and the two attachment points. The uncovered center saves one vertex. | `PSDHighGirth.Graph.exists_remote_vertex` — `Graph/RemoteVertex.lean`; `PSDHighGirth.Graph.bfs_seen_card_add_one_le` — `Graph/FiniteBFS.lean`; `PSDHighGirth.Graph.PartialMatching.imageFinset_card_add_one_le` — `Graph/MatchingImage.lean` |
| `lem:augmentation` | An insertion or switch covers exactly two additional vertices and preserves the matching, protected edges, and girth. Cycles using both new edges are included. | `PSDHighGirth.Graph.PartialMatching.exists_safe_augmentation` — `Graph/Augmentation.lean`; `PSDHighGirth.Graph.girthAtLeast_add_edge`; `PSDHighGirth.Graph.girthAtLeast_switch_edges` — `Graph/EdgeGirth.lean` |
| `cor:host` | An actual cubic selector host of order `N₀+2^g`, with connectivity and girth, distinguished matching extensions, and an exposed affine copy of `PM(K_n)`. | `PSDHighGirth.CompleteGraphHostFace.exists_cubic_host_both_faces` — `CompleteGraphPerfectFace.lean`; `PSDHighGirth.HostEmbedding.hostMatching_edges` — `HostEmbedding.lean`; `PSDHighGirth.Graph.exists_high_girth_cubic_family` — `Graph/HighGirthFamily.lean` |

The exact operation count in `eq:operation-count` is supported by
`PSDHighGirth.Graph.exterior_completion_trace` in `Graph/CompletionSteps.lean`,
which constructs a trace of exactly `(d+2^g-4)/2` steps. The specialized
endpoints `PSDHighGirth.Graph.selector_completion_trace` and
`PSDHighGirth.Graph.core_completion_steps` occur in
`Graph/SelectorCompletionTrace.lean`.

The alternating exterior matching is independently constructed by
`PSDHighGirth.Graph.cyclePairing` and
`PSDHighGirth.Graph.cyclePairing_adj` in `Graph/CycleMatching.lean`.
Thus it exists even if the input core has no perfect matching; in that
case the assertion that each core perfect matching extends is vacuous.

The core need not be induced. The face functional keeps only original
core edges and the fixed exterior matching, excluding added core-to-core
edges. Properness is asserted only for the full matching-polytope face.
The perfect-matching-polytope face is nonempty and exposed and may be
the whole polytope.

## 5. Affine tests and exact approximation budget

| LaTeX label | Written assertion and correspondence | Exact endpoint and module |
|---|---|---|
| `lem:evaluation` | The dual coefficient criterion supplies an actual PSD row factor against finitely many PSD columns. This particular evaluation cone is closed. | `OAI.AffinePSD.exists_psd_evaluation` — dependency `upstream-compat/OAI/Combinatorics/MatchingPSD/PSDDuality.lean`; `OAI.AffinePSD.evaluationCone_isClosed` — dependency `upstream-compat/OAI/Combinatorics/MatchingPSD/OrthogonalCone.lean` |
| `lem:affine-tests` | An order-`q` affine lift and valid finite affine tests give factors of order `q+1` without strict feasibility. The zero coefficient-sum case uses a feasible ray. | `PSDHighGirth.affine_lift_finite_test_factorization` — `AffineLiftTransfer.lean`; `PSDHighGirth.AffineTests.affine_evaluation_nonneg_of_zero`; `PSDHighGirth.AffineTests.affine_evaluation_nonneg_of_pos`; `PSDHighGirth.AffineTests.affine_test_certificate` — `AffineTestFactorization.lean` |
| `lem:small-rows` | Complementary rows coincide; retaining small odd rows preserves factorability at every order and preserves PSD rank. | `PSDHighGirth.ShiftedMatching.shiftedSlack_complement`; `PSDHighGirth.ShiftedMatching.factors_iff_smallRows`; `PSDHighGirth.ShiftedMatching.rank_eq_smallRows` — `ShiftedMatchingModel.lean` |
| `prop:transfer` | The exact budget `epsilon*(L*s*-1)≤rho` makes the whole-body affine tests valid and yields `rank_psd A_n(rho)≤q+1` through their exact evaluations. | `PSDHighGirth.ExactTolerance.rank_transfer_exact` — `ExactTolerance.lean`; `PSDHighGirth.RobustTransfer.shifted_rank_le_lift_add_one` — `RobustTransfer.lean`; `PSDHighGirth.HostEmbedding.hostCut_card`; `PSDHighGirth.HostEmbedding.host_crossingCount` — `HostEmbedding.lean` |
| `prop:exact-budget` | For `epsilon≥0`, validity on the full outer body is equivalent to `epsilon*(L*s*-1)≤rho`. A scaled matching proves necessity. Half shift permits `epsilon=1/N₀`. | `PSDHighGirth.ExactTolerance.test_validity_iff`; `PSDHighGirth.ExactTolerance.maximalSmallRow_crossing`; `PSDHighGirth.ExactTolerance.maximal_host_row_coefficient`; `PSDHighGirth.ExactTolerance.shiftedTest_scaled_tight` — `ExactTolerance.lean`; `PSDHighGirth.RobustTransfer.half_shift_budget` — `RobustTransfer.lean`; `PSDHighGirth.Parameters.complementary_row_endpoint` — `ParameterBounds.lean` |
| `cor:host-exponential` | Sufficiently large even source orders, every constructed host, and `epsilon≥0` with `epsilon*N₀≤1` give the exponential lower bound with the written subtraction of one. | `PSDHighGirth.exists_cubic_host_exponential_transfer` — `MainTheoremA.lean`; `PSDHighGirth.ShiftedRankSource.fixed_half_exponential` — `ShiftedRankSource.lean`; `PSDHighGirth.RobustTransfer.half_shift_budget` — `RobustTransfer.lean` |

The exact largest retained row in `eq:s-star` is
`PSDHighGirth.ExactTolerance.maxOddRow`. Its properties and maximality are
proved by `PSDHighGirth.ExactTolerance.maxOddRow_properties` and
`PSDHighGirth.ExactTolerance.maxOddRow_maximum`. The budget coefficient is
`PSDHighGirth.ExactTolerance.rowCoefficient`. All are in `ExactTolerance.lean`.

The written evaluation proof compresses onto the image of the sum of the
PSD columns. The sum is positive definite on that subspace; bounded
evaluations bound the trace of compressed witnesses. This justifies closed
cone separation. The paper makes no blanket closedness assertion for
arbitrary PSD linear images. The robust transfer never assumes that an
approximate body preserves the exposed face. Its internal-edge test uses
the completed graph, including new core-to-core edges.

## 6. Balance, critical scale, and common family

| LaTeX label | Written assertion and correspondence | Exact endpoint and module |
|---|---|---|
| `lem:balance` | Minimal balance, order and logarithmic windows, approximation budget, and explicit lower estimate for `n`. The bilateral asymptotic estimate combines that inequality with the core lower bound and logarithmic bounds. | `PSDHighGirth.Parameters.exists_balancing_girth`; `PSDHighGirth.Parameters.balancing_order_bounds`; `PSDHighGirth.Parameters.completedOrder_log_bounds`; `PSDHighGirth.Parameters.approximation_budget`; `PSDHighGirth.Parameters.source_exponent_bound`; `PSDHighGirth.Parameters.completedOrder_ge_source` — `AsymptoticParameters.lean`; `PSDHighGirth.Parameters.core_lower` — `ParameterBounds.lean` |
| `prop:critical-scale` | A uniformly bounded remainder in the two-term logarithmic girth formula and positive two-sided constants for the completed-order scale. Formal bounds hold for every balanced pair, hence for the minimal choice. | `PSDHighGirth.Parameters.exists_critical_scale_bound` — `CriticalScale.lean`; `PSDHighGirth.Parameters.exists_critical_order_bounds` — `CriticalOrder.lean` |
| `cor:fixed-girth` | For every fixed integer `g≥4`, one positive constant precedes every requested lower order bound. The host is cubic, remains connected after deletion of any vertex, and has girth at least `g`; every `1/N` sandwich and every finite affine lift satisfy the stated `2^(c_g*sqrt N)` lower bound. The completed order obeys `N≤(g+2^g)n^2`, and `N₀/N≤1` supplies the budget. | `PSDHighGirth.FixedGirth.fixed_girth_inverse_order`; `PSDHighGirth.FixedGirth.host_order_le_quadratic`; `PSDHighGirth.FixedGirth.exponent_comparison`; `PSDHighGirth.FixedGirth.exponentConstant_pos` — `FixedGirth.lean`; `PSDHighGirth.exists_cubic_host_exponential_transfer` — `MainTheoremA.lean` |
| `lem:common-limits` | The common-family order/girth windows and the three limits. Formal functions indexed by `h` give the manuscript's `h=k+4` by a cofinal index shift. | `PSDHighGirth.MainTheoremB.family_order_bounds`; `PSDHighGirth.MainTheoremB.family_girth_log` — `MainTheoremB.lean`; `PSDHighGirth.Parameters.familyB_core_reservoir_tendsto_zero`; `PSDHighGirth.Parameters.familyB_log_remainder_identity`; `PSDHighGirth.Parameters.familyB_log_remainder_tendsto_zero`; `PSDHighGirth.Parameters.familyB_precision_tendsto_zero` — `UniversalLimits.lean` |
| `cor:superpolynomial` | Every fixed inverse-polynomial accuracy eventually forces lift order at least every fixed positive power of graph order. The formal conclusion also allows polynomial exponent zero. | `PSDHighGirth.MainTheoremB.displayed_rate_superpolynomial`; `PSDHighGirth.MainTheoremB.every_polynomial_lower_bound` — `SuperpolynomialFamily.lean` |
| `prop:parameter-ceiling` | Actual full-outer-body validity of these half-shift tests and logarithmic target girth force both displayed finite bounds, including `sqrt(45 log 2)`. | `PSDHighGirth.ExactTolerance.valid_tests_parameter_bounds`; `PSDHighGirth.ExactTolerance.core_le_five_exact_coefficient`; `PSDHighGirth.ExactTolerance.exact_budget_core_bound`; `PSDHighGirth.ExactTolerance.exact_budget_source_upper` — `ParameterOptimality.lean` |

The three common-family limits are actual `Filter.Tendsto` statements,
not numerical observations. The superpolynomial consequence is exported
as eventual inequalities. The common theorem proof also uses
`PSDHighGirth.MainTheoremB.exponent_comparison` and
`PSDHighGirth.MainTheoremB.every_precision`.

For the fixed-girth corollary the formal constant is
`sourceExponent/sqrt(g+2^g)`; the paper uses the weaker
`beta/(2*sqrt(g+2^g))` after absorbing the affine additive loss.
The source exponent may be chosen as `sourceExponent`, so the written
constant is supported. Arbitrarily large orders are witnessed by the
formal `forall M, exists N,H` conclusion and `M≤N`, with `4≤N` supplying
the graph-size requirement for 2-vertex-connectivity. The corollary does
not assert logarithmic girth for this fixed-target family.

The last row is restricted to the present selectors and tests. It is not
an upper bound on true PSD complexity and does not exclude other encodings,
tests, or source obstructions.

## 7. Powered images and degree relaxation

| LaTeX label | Written assertion and correspondence | Exact endpoint and module |
|---|---|---|
| `cor:powered` | For every real `r≥2`, the main bounds transfer to powered sparse PSD hulls in intrinsic edge coordinates, with unchanged lift order and error. The central result is the `a=1` specialization. | `PSDHighGirth.main_theorem_A_intrinsic`; `PSDHighGirth.main_theorem_B_intrinsic` — `PaperTheorems.lean`; `PSDHighGirth.PaperII.matrix_power_convexHull_eq`; `PSDHighGirth.PaperII.powerVectors_eq_matrixPowerVectors` — `PaperII.lean`; `PSDHighGirth.PaperII.intrinsic_lower_bound_transfer` — `PaperIIIntrinsic.lean`; `PSDHighGirth.FastCommonConsequences.fast_common_intrinsic`; `PSDHighGirth.FastCommonConsequences.fixed_girth_intrinsic` — `FastCommonConsequences.lean` |
| `prop:degree` | The actual degree-inequality polytope lies in the matching-polytope dilation by `1+1/(g-1)`. Its displayed list has one constraint per edge and vertex, hence `5N/2` on cubic hosts. This is not an irredundancy claim. | `PSDHighGirth.DegreeRelaxation.degree_sandwich`; `PSDHighGirth.DegreeRelaxation.odd_forest_weight`; `PSDHighGirth.DegreeRelaxation.scaled_degree_subset_matching`; `PSDHighGirth.DegreeRelaxation.degreePolytope_eq_constraints`; `PSDHighGirth.DegreeRelaxation.degree_constraint_count` — `DegreeRelaxation.lean`; `PSDHighGirth.Graph.cubic_edge_count`; `PSDHighGirth.Graph.cubic_degree_constraint_count` — `Graph/CubicCounts.lean` |
| `cor:accuracy-gap` | The same hosts have the coarser degree relaxation and finer-accuracy lower bounds. The common family has a dedicated combined endpoint. Apply the general degree sandwich to the cubic/girth data for the prescribed family. The `O(1/log N)` notation follows from the explicit girth inequality. | `PSDHighGirth.common_family_degree_relaxation` — `PaperTheorems.lean`; `PSDHighGirth.PaperII.cubic_power_and_degree_relaxation` — `PaperIICorollaries.lean`; `PSDHighGirth.DegreeRelaxation.degree_sandwich`; `PSDHighGirth.DegreeRelaxation.relative_error_le_two_div` — `DegreeRelaxation.lean`; `PSDHighGirth.main_theorem_A` — `MainTheoremA.lean`; `PSDHighGirth.MainTheoremB.every_precision` — `MainTheoremB.lean` |

The definition in `eq:powered-body` uses actual supported real symmetric
matrices with zero diagonal and `I+Y` PSD. It is matched by
`PSDHighGirth.PaperII.matrixPowerVectors` and its proved equivalence to
the intrinsic Paper II object. The identity in `eq:powered-identity` is
attributed to `Traverso2026PaperII` and proved in the active dependency
chain. Every host has girth at least four, giving triangle-freeness.

The degree proof invokes Edmonds' full matching-polytope theorem. Small
odd sets induce forests; their bipartitions give their odd-set
inequalities. Larger odd sets are handled by scaling the degree
inequalities by `(g-1)/g`. It does not infer the outer inclusion from the
unscaled degree inequalities alone.

## 8. Semantic review conclusions and boundaries

The review checked the following points in addition to name resolution:

- The main barrier concerns arbitrary real affine PSD lifts, measured by
  matrix order, and every body in the stated multiplicative sandwich.
- Perfect matchings supply columns and faces; the outer approximation is
  of the full matching polytope.
- The completion preserves protected edges and vertex-deletion
  connectivity, allows additional core-to-core edges, and covers both
  path pairings in a cycle using both switched edges.
- The affine `q+1` loss remains visible until its explicit absorption.
- Exact budget validity states `epsilon≥0`. The host corollary states
  `g≥4` and `epsilon≥0` explicitly.
- The positive constant in Family A is chosen before `a`; its graphs are
  chosen using `b=min(a,1)`. The same Family A graphs work for all `a≥1`.
  The separate universal family and its positive constant are both chosen
  before every `a>0`.
- The exact complete-graph corollary uses the ordinary perfect-matching
  polytope and has no symmetry restriction. The fixed-girth corollary uses
  the full matching polytope and has its constant fixed before host order.
- The parameter inversion and critical scale use two-sided estimates.
- The powered result is in intrinsic edge coordinates, and the defining
  nonlinear matrix-power map is distinguished from an affine lift.
- The degree relaxation is a coarser accuracy guarantee. No sharp
  threshold, constant-error hardness, or removal of the logarithmic
  factor is claimed.

Historical Python and Certo counts in Section 8 are reproducibility
records, not theorem premises or universal proofs. Their receipts are
maintained separately. Attribution, AI/tool disclosure, and the questions
in Section 9 are not represented as new Lean theorems.

The complete numbered-statement inventory is:

`thm:central`, `thm:accuracy`, `thm:common`, `thm:fast-common`, `thm:source`,
`cor:exact-complete-pm`,
`lem:selector`, `cor:core-affine`, `lem:selector-size`,
`thm:completion`, `lem:remote`, `lem:augmentation`, `cor:host`,
`lem:evaluation`, `lem:affine-tests`, `lem:small-rows`,
`prop:transfer`, `prop:exact-budget`, `cor:host-exponential`,
`lem:balance`, `prop:critical-scale`, `cor:fixed-girth`, `lem:common-limits`,
`cor:superpolynomial`, `prop:parameter-ceiling`, `cor:powered`,
`prop:degree`, `cor:accuracy-gap`.
