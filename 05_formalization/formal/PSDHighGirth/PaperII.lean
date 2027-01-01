import MatchingPolytope.PSDPowers
import PSDHighGirth.MatchingPolytope
import PSDHighGirth.Graph.GirthConsequences

set_option backward.isDefEq.respectTransparency false

namespace PSDHighGirth.PaperII
open OAI.PerfectMatchingPSD
open Classical
open scoped BigOperators

def edgeSym {n : ℕ} (e : Edge n) : Sym2 (Fin n) := s(e.1.1, e.1.2)

theorem edgeSym_injective {n : ℕ} : Function.Injective (@edgeSym n) := by
  intro e f h
  rcases Sym2.eq_iff.mp h with h | h
  · exact Subtype.ext (Prod.ext h.1 h.2)
  · have he := e.2
    have hf := f.2
    rw [h.1, h.2] at he
    exact False.elim (lt_asymm he hf)

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- Extend edge coordinates by zero to all ordered pairs u<v. -/
noncomputable def extendEdges : (G.edgeSet → ℝ) →ₗ[ℝ] (Edge n → ℝ) where
  toFun x e := if h : G.Adj e.1.1 e.1.2 then x ⟨edgeSym e, h⟩ else 0
  map_add' x y := by
    funext e
    by_cases h : G.Adj e.1.1 e.1.2 <;> simp [h]
  map_smul' a x := by
    funext e
    by_cases h : G.Adj e.1.1 e.1.2 <;> simp [h]

theorem extendEdges_apply (x : G.edgeSet → ℝ) (e : Edge n) :
    extendEdges G x e = if h : G.Adj e.1.1 e.1.2 then x ⟨edgeSym e, h⟩ else 0 := rfl

theorem matching_edges_eq_of_incident {M : G.Subgraph} (hM : M.IsMatching)
    {e f : Edge n} (he : M.Adj e.1.1 e.1.2) (hf : M.Adj f.1.1 f.1.2)
    (v : Fin n) (hev : e.1.1 = v ∨ e.1.2 = v) (hfv : f.1.1 = v ∨ f.1.2 = v) :
    e = f := by
  apply edgeSym_injective
  rcases hev with hev | hev <;> rcases hfv with hfv | hfv
  · rw [hev] at he
    rw [hfv] at hf
    simp only [edgeSym, hev, hfv, hM.eq_of_adj_left he hf]
  · rw [hev] at he
    rw [hfv] at hf
    simp only [edgeSym, hev, hfv, hM.eq_of_adj_left he hf.symm, Sym2.eq_swap]
  · rw [hev] at he
    rw [hfv] at hf
    simp only [edgeSym, hev, hfv, hM.eq_of_adj_left he.symm hf, Sym2.eq_swap]
  · rw [hev] at he
    rw [hfv] at hf
    simp only [edgeSym, hev, hfv, hM.eq_of_adj_left he.symm hf.symm]

noncomputable def orderedMatching (M : G.Subgraph) : Finset (Edge n) :=
  Finset.univ.filter fun e => M.Adj e.1.1 e.1.2

theorem orderedMatching_isGraphMatching {M : G.Subgraph} (hM : M.IsMatching) :
    MatchingPolytope.IsGraphMatching G (orderedMatching G M) := by
  classical
  constructor
  · intro v
    apply Finset.card_le_one.mpr
    intro e he f hf
    simp only [orderedMatching, Finset.mem_filter, Finset.mem_univ, true_and] at he hf
    exact matching_edges_eq_of_incident G hM he.1 hf.1 v he.2 hf.2
  · intro e he
    exact M.adj_sub (Finset.mem_filter.mp he).2

theorem extend_incidence (M : G.Subgraph) :
    extendEdges G (_root_.MatchingPolytope.incidence G M) =
      MatchingPolytope.incidence (orderedMatching G M) := by
  classical
  funext e
  by_cases h : G.Adj e.1.1 e.1.2
  · simp [extendEdges_apply, h, _root_.MatchingPolytope.incidence,
      MatchingPolytope.incidence, orderedMatching, edgeSym, SimpleGraph.Subgraph.mem_edgeSet]
  · have hM : ¬M.Adj e.1.1 e.1.2 := fun hh => h (M.adj_sub hh)
    simp [extendEdges_apply, h, MatchingPolytope.incidence, orderedMatching, hM]

noncomputable def symmetricMatching (M : Finset (Edge n)) : Finset G.edgeSet :=
  Finset.univ.filter fun e => ∃ m ∈ M, edgeSym m = (e : Sym2 (Fin n))

theorem symmetricMatching_isMatching {M : Finset (Edge n)}
    (hM : MatchingPolytope.IsMatching M) (v : Fin n) :
    (_root_.MatchingPolytope.Multi.gcut (_root_.MatchingPolytope.edgeEnds G)
      (symmetricMatching G M) {v}).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro e he f hf
  rw [_root_.MatchingPolytope.Multi.mem_gcut_singleton_of_nodiag
    (fun e _ => G.not_isDiag_of_mem_edgeSet e.2)] at he hf
  obtain ⟨a, ha, hea⟩ := (Finset.mem_filter.mp he.1).2
  obtain ⟨b, hb, heb⟩ := (Finset.mem_filter.mp hf.1).2
  have hav : a.1.1 = v ∨ a.1.2 = v := by
    simpa only [_root_.MatchingPolytope.edgeEnds, ← hea, edgeSym, Sym2.mem_iff, eq_comm]
      using he.2
  have hbv : b.1.1 = v ∨ b.1.2 = v := by
    simpa only [_root_.MatchingPolytope.edgeEnds, ← heb, edgeSym, Sym2.mem_iff, eq_comm]
      using hf.2
  have hab : a = b := Finset.card_le_one.mp (hM v)
    a (Finset.mem_filter.mpr ⟨ha, hav⟩) b (Finset.mem_filter.mpr ⟨hb, hbv⟩)
  exact Subtype.ext (hea.symm.trans (hab ▸ heb))

theorem extend_symmetricMatching {M : Finset (Edge n)}
    (hM : MatchingPolytope.IsGraphMatching G M) :
    extendEdges G (_root_.MatchingPolytope.Multi.chi (symmetricMatching G M)) =
      MatchingPolytope.incidence M := by
  classical
  funext e
  have hmem (h : G.Adj e.1.1 e.1.2) :
      (⟨edgeSym e, h⟩ : G.edgeSet) ∈ symmetricMatching G M ↔ e ∈ M := by
    simp only [symmetricMatching, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, he⟩
      exact edgeSym_injective he ▸ ha
    · exact fun he => ⟨e, he, rfl⟩
  by_cases h : G.Adj e.1.1 e.1.2
  · simp [extendEdges_apply, h, _root_.MatchingPolytope.Multi.chi,
      MatchingPolytope.incidence, hmem h]
  · have he : e ∉ M := fun hh => h (hM.2 e hh)
    simp [extendEdges_apply, h, MatchingPolytope.incidence, he]

theorem extend_matchingVectors :
    extendEdges G '' _root_.MatchingPolytope.matchingVectors G =
      {x | ∃ M : Finset (Edge n), MatchingPolytope.IsGraphMatching G M ∧
        MatchingPolytope.incidence M = x} := by
  classical
  ext x
  constructor
  · rintro ⟨y, ⟨M, hM, rfl⟩, rfl⟩
    exact ⟨orderedMatching G M, orderedMatching_isGraphMatching G hM,
      (extend_incidence G M).symm⟩
  · rintro ⟨M, hM, rfl⟩
    refine ⟨_root_.MatchingPolytope.Multi.chi (symmetricMatching G M), ?_, ?_⟩
    · exact _root_.MatchingPolytope.chi_mem_matchingVectors G
        (symmetricMatching_isMatching G hM.1)
    · exact extend_symmetricMatching G hM

theorem extend_matchingPolytope [DecidableRel G.Adj] :
    extendEdges G '' _root_.MatchingPolytope.matchingPolytope G =
      MatchingPolytope.polytope G := by
  rw [← _root_.MatchingPolytope.edmonds_matching_polytope G,
    (extendEdges G).image_convexHull, extend_matchingVectors]
  rfl

/-- The actual PSD-powered image, in the ordered-edge coordinate space of this paper. -/
noncomputable def powerVectors [DecidableRel G.Adj] (r : ℝ) : Set (Edge n → ℝ) :=
  extendEdges G '' PSDEdmonds.powerVectors G r

/-- A direct matrix description of the powered image. The supported correction A
has zero diagonal, and I+A is the correlation matrix. -/
def matrixPowerVectors (r : ℝ) : Set (Edge n → ℝ) :=
  {x | ∃ A : Matrix (Fin n) (Fin n) ℝ, A.IsHermitian ∧
    ((1 : Matrix (Fin n) (Fin n) ℝ) + A).PosSemidef ∧
    PSDEdmonds.Supported G A ∧ ∀ e : Edge n, x e = |A e.1.1 e.1.2| ^ r}

theorem extend_power_edgeSquare (r : ℝ) (hr : 0 < r)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (hs : PSDEdmonds.Supported G A) :
    extendEdges G (fun e => PSDEdmonds.edgeSquare G A hA e ^ (r / 2)) =
      (fun e : Edge n => |A e.1.1 e.1.2| ^ r) := by
  funext e
  rw [extendEdges_apply]
  by_cases he : G.Adj e.1.1 e.1.2
  · rw [dif_pos he]
    change (A e.1.1 e.1.2 ^ 2) ^ (r / 2) = |A e.1.1 e.1.2| ^ r
    exact PSDEdmonds.square_rpow_eq_abs_rpow _ _
  · rw [dif_neg he, hs _ _ he, abs_zero, Real.zero_rpow hr.ne']

theorem powerVectors_eq_matrixPowerVectors [DecidableRel G.Adj] (r : ℝ) (hr : 0 < r) :
    powerVectors G r = matrixPowerVectors G r := by
  ext x
  constructor
  · rintro ⟨z, ⟨y, ⟨A, hA, hp, hs, rfl⟩, rfl⟩, rfl⟩
    refine ⟨A, hA, hp, hs, ?_⟩
    intro e
    exact congrFun (extend_power_edgeSquare G r hr A hA hs) e
  · rintro ⟨A, hA, hp, hs, hx⟩
    refine ⟨fun e => PSDEdmonds.edgeSquare G A hA e ^ (r / 2),
      ⟨PSDEdmonds.edgeSquare G A hA, ⟨A, hA, hp, hs, rfl⟩, rfl⟩, ?_⟩
    rw [extend_power_edgeSquare G r hr A hA hs]
    exact (funext hx).symm

theorem power_convexHull_eq [DecidableRel G.Adj] {g : ℕ}
    (hg : 4 ≤ g) (hG : Graph.GirthAtLeast G g) (r : ℝ) (hr : 2 ≤ r) :
    convexHull ℝ (powerVectors G r) = MatchingPolytope.polytope G := by
  have htriangle : PSDEdmonds.NoTriangle G :=
    fun _ _ _ hab hbc => Graph.no_triangle_of_girth hg hG hab hbc
  rw [powerVectors, ← (extendEdges G).image_convexHull,
    PSDEdmonds.power_convexHull_eq_matchingPolytope G htriangle r hr,
    extend_matchingPolytope]

theorem matrix_power_convexHull_eq [DecidableRel G.Adj] {g : ℕ}
    (hg : 4 ≤ g) (hG : Graph.GirthAtLeast G g) (r : ℝ) (hr : 2 ≤ r) :
    convexHull ℝ (matrixPowerVectors G r) = MatchingPolytope.polytope G := by
  rw [← powerVectors_eq_matrixPowerVectors G r (by linarith)]
  exact power_convexHull_eq G hg hG r hr

#print axioms _root_.MatchingPolytope.edmonds_matching_polytope
#print axioms PSDEdmonds.power_convexHull_eq_matchingPolytope
#print axioms extend_matchingPolytope
#print axioms power_convexHull_eq
#print axioms matrix_power_convexHull_eq
end PSDHighGirth.PaperII
