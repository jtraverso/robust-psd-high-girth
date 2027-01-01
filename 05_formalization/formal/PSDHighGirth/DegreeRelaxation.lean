import MatchingPolytope.Matching
import PSDHighGirth.Graph.GirthConsequences

set_option backward.isDefEq.respectTransparency false

namespace PSDHighGirth.DegreeRelaxation
open Finset SimpleGraph
open _root_.MatchingPolytope _root_.MatchingPolytope.Multi
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The relaxation consisting only of nonnegativity and vertex-degree bounds. -/
def degreePolytope : Set (G.edgeSet → ℝ) :=
  {x | (∀ e, 0 ≤ x e) ∧ ∀ v, ∑ e ∈ cutEdges G {v}, x e ≤ 1}

theorem matching_subset_degree : matchingPolytope G ⊆ degreePolytope G :=
  fun _ hx => ⟨hx.1, hx.2.1⟩

theorem cut_weight_le_card {x : G.edgeSet → ℝ} (hx : x ∈ degreePolytope G)
    (S : Finset V) : ∑ e ∈ cutEdges G S, x e ≤ (S.card : ℝ) := by
  have hd := sum_degree (valid_edgeSet G) (D := Finset.univ) (Finset.Subset.rfl) S x
  simp only [gcut_eq_cutEdges, inside_eq_innerEdges, two_smul] at hd
  have hi : 0 ≤ ∑ e ∈ innerEdges G S, x e := Finset.sum_nonneg fun e _ => hx.1 e
  have hb : (∑ v ∈ S, ∑ e ∈ cutEdges G {v}, x e) ≤ (S.card : ℝ) := by
    calc
      _ ≤ ∑ _v ∈ S, (1 : ℝ) := Finset.sum_le_sum fun v _ => hx.2 v
      _ = _ := by simp
  linarith

theorem twice_inner_weight_le_card {x : G.edgeSet → ℝ} (hx : x ∈ degreePolytope G)
    (S : Finset V) : 2 * (∑ e ∈ innerEdges G S, x e) ≤ (S.card : ℝ) := by
  have hd := sum_degree (valid_edgeSet G) (D := Finset.univ) (Finset.Subset.rfl) S x
  simp only [gcut_eq_cutEdges, inside_eq_innerEdges, two_smul] at hd
  have hc : 0 ≤ ∑ e ∈ cutEdges G S, x e := Finset.sum_nonneg fun e _ => hx.1 e
  have hb : (∑ v ∈ S, ∑ e ∈ cutEdges G {v}, x e) ≤ (S.card : ℝ) := by
    calc
      _ ≤ ∑ _v ∈ S, (1 : ℝ) := Finset.sum_le_sum fun v _ => hx.2 v
      _ = _ := by simp
  linarith

theorem inner_weight_le_card_of_cut {x : G.edgeSet → ℝ} (hx : x ∈ degreePolytope G)
    (S A : Finset V) (hA : innerEdges G S ⊆ cutEdges G A) :
    ∑ e ∈ innerEdges G S, x e ≤ (A.card : ℝ) := by
  exact (Finset.sum_le_sum_of_subset_of_nonneg hA (fun e _ _ => hx.1 e)).trans
    (cut_weight_le_card G hx A)

theorem odd_forest_weight {x : G.edgeSet → ℝ} (hx : x ∈ degreePolytope G)
    (S : Finset V) (hodd : Odd S.card) (hforest : (G.induce (S : Set V)).IsAcyclic) :
    ∑ e ∈ innerEdges G S, x e ≤ ((S.card : ℝ) - 1) / 2 := by
  classical
  let c := hforest.coloringTwo
  let col : V → Fin 2 := fun v => if hv : v ∈ S then c ⟨v, hv⟩ else 0
  let A := S.filter fun v => col v = 0
  let B := S.filter fun v => col v ≠ 0
  have hcard : A.card + B.card = S.card := Finset.card_filter_add_card_filter_not _
  have hcol {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hab : G.Adj a b) :
      col a ≠ col b := by
    have h := c.valid (show (G.induce (S : Set V)).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)
    simpa only [col, dite_eq_left ha, dite_eq_left hb] using h
  have hsep {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hab : G.Adj a b) :
      (col a = 0 ∧ col b ≠ 0) ∨ (col a ≠ 0 ∧ col b = 0) := by
    have hne := hcol ha hb hab
    have hza : col a = 0 ∨ col a = 1 := by omega
    have hzb : col b = 0 ∨ col b = 1 := by omega
    rcases hza with ha0 | ha1 <;> rcases hzb with hb0 | hb1 <;> simp_all
  have hcut (T : Finset V)
      (hT : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b →
        (a ∈ T ∧ b ∉ T) ∨ (a ∉ T ∧ b ∈ T)) :
      innerEdges G S ⊆ cutEdges G T := by
    intro e he
    obtain ⟨a, b, hab⟩ := exists_pair (e : Sym2 V)
    have ha : a ∈ S := (Finset.mem_filter.mp he).2 a (by simp [hab])
    have hb : b ∈ S := (Finset.mem_filter.mp he).2 b (by simp [hab])
    have hadj : G.Adj a b := by
      have h := e.2
      rw [hab] at h
      exact h
    have ht := hT a ha b hb hadj
    simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      hab, Sym2.mem_iff, exists_eq_or_imp]
    tauto
  have hA : innerEdges G S ⊆ cutEdges G A := by
    apply hcut
    intro a ha b hb hab
    simpa only [A, Finset.mem_filter, ha, hb, true_and] using hsep ha hb hab
  have hB : innerEdges G S ⊆ cutEdges G B := by
    apply hcut
    intro a ha b hb hab
    rcases hsep ha hb hab with h | h
    · right
      exact ⟨by simp [B, h.1], by simp [B, hb, h.2]⟩
    · left
      exact ⟨by simp [B, ha, h.1], by simp [B, h.2]⟩
  have ha := inner_weight_le_card_of_cut G hx S A hA
  have hb := inner_weight_le_card_of_cut G hx S B hB
  have hsmall : 2 * A.card + 1 ≤ S.card ∨ 2 * B.card + 1 ≤ S.card := by
    obtain ⟨k, hk⟩ := hodd
    omega
  rcases hsmall with h | h
  · have hr : (2 : ℝ) * A.card + 1 ≤ (S.card : ℝ) := by exact_mod_cast h
    linarith
  · have hr : (2 : ℝ) * B.card + 1 ≤ (S.card : ℝ) := by exact_mod_cast h
    linarith

theorem scaled_degree_subset_matching {g : ℕ} (hg : 2 ≤ g)
    (hG : Graph.GirthAtLeast G g) :
    (fun x : G.edgeSet → ℝ => (((g : ℝ) - 1) / g) • x) '' degreePolytope G ⊆
      matchingPolytope G := by
  rintro _ ⟨x, hx, rfl⟩
  let c : ℝ := ((g : ℝ) - 1) / g
  have hgr : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hgp : (0 : ℝ) < g := by linarith
  have hc : 0 ≤ c := div_nonneg (by linarith) hgp.le
  have hc1 : c ≤ 1 := (div_le_iff₀ hgp).mpr (by linarith)
  have hc0 : 0 ≤ 1 - c := by linarith
  have hceq : (1 - c) * (g : ℝ) = 1 := by
    dsimp [c]
    field_simp
    ring
  refine ⟨fun e => mul_nonneg hc (hx.1 e), ?_, ?_⟩
  · intro v
    change (∑ e ∈ cutEdges G {v}, c * x e) ≤ 1
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hx.2 v) hc).trans (by simpa using hc1)
  · intro S hodd
    change (∑ e ∈ innerEdges G S, c * x e) ≤ ((S.card : ℝ) - 1) / 2
    rw [← Finset.mul_sum]
    by_cases hsmall : S.card < g
    · have hb := odd_forest_weight G hx S hodd (Graph.small_induce_acyclic hG S hsmall)
      have hn : 0 ≤ ∑ e ∈ innerEdges G S, x e :=
        Finset.sum_nonneg fun e _ => hx.1 e
      exact (mul_le_of_le_one_left hn hc1).trans hb
    · have hS : (g : ℝ) ≤ S.card := by exact_mod_cast (Nat.le_of_not_gt hsmall)
      have hlarge := mul_le_mul_of_nonneg_left hS hc0
      rw [hceq] at hlarge
      have hb := mul_le_mul_of_nonneg_left (twice_inner_weight_le_card G hx S) hc
      nlinarith

theorem degree_subset_scaled_matching {g : ℕ} (hg : 2 ≤ g)
    (hG : Graph.GirthAtLeast G g) :
    degreePolytope G ⊆
      (fun x : G.edgeSet → ℝ => (1 + 1 / ((g : ℝ) - 1)) • x) '' matchingPolytope G := by
  intro x hx
  refine ⟨(((g : ℝ) - 1) / g) • x,
    scaled_degree_subset_matching G hg hG ⟨x, hx, rfl⟩, ?_⟩
  change (1 + 1 / ((g : ℝ) - 1)) • ((((g : ℝ) - 1) / g) • x) = x
  rw [smul_smul]
  have hgr : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hz : (g : ℝ) ≠ 0 := by linarith
  have hzm : (g : ℝ) - 1 ≠ 0 := by linarith
  have he : (1 + 1 / ((g : ℝ) - 1)) * (((g : ℝ) - 1) / g) = 1 := by
    field_simp
    ring
  rw [he, one_smul]

/-- A linear number of inequalities gives relative error at most 1/(g-1). -/
theorem degree_sandwich {g : ℕ} (hg : 2 ≤ g) (hG : Graph.GirthAtLeast G g) :
    matchingPolytope G ⊆ degreePolytope G ∧
    degreePolytope G ⊆
      (fun x : G.edgeSet → ℝ => (1 + 1 / ((g : ℝ) - 1)) • x) '' matchingPolytope G :=
  ⟨matching_subset_degree G, degree_subset_scaled_matching G hg hG⟩

theorem relative_error_le_two_div {g : ℕ} (hg : 2 ≤ g) :
    (1 : ℝ) / ((g : ℝ) - 1) ≤ 2 / (g : ℝ) := by
  have hgr : (2 : ℝ) ≤ g := by exact_mod_cast hg
  apply (div_le_div_iff₀ (by linarith : (0 : ℝ) < (g : ℝ) - 1)
    (by linarith : (0 : ℝ) < (g : ℝ))).mpr
  linarith

noncomputable def degreeWeight (v : V) : (G.edgeSet → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ e ∈ cutEdges G {v}, x e
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.mul_sum]

noncomputable def degreeConstraint : (G.edgeSet ⊕ V) → (G.edgeSet → ℝ) →ᵃ[ℝ] ℝ
  | .inl e => (LinearMap.proj e).toAffineMap
  | .inr v => AffineMap.const ℝ (G.edgeSet → ℝ) 1 - (degreeWeight G v).toAffineMap

theorem degreePolytope_eq_constraints : degreePolytope G =
    {x | ∀ i : G.edgeSet ⊕ V, 0 ≤ degreeConstraint G i x} := by
  ext x
  constructor
  · rintro ⟨hn, hd⟩
    intro i
    cases i with
    | inl e => exact hn e
    | inr v => exact sub_nonneg.mpr (hd v)
  · intro h
    exact ⟨fun e => h (.inl e), fun v => sub_nonneg.mp (h (.inr v))⟩

theorem degree_constraint_count :
    Fintype.card (G.edgeSet ⊕ V) = Fintype.card G.edgeSet + Fintype.card V :=
  Fintype.card_sum

#print axioms odd_forest_weight
#print axioms scaled_degree_subset_matching
#print axioms degree_sandwich
#print axioms degreePolytope_eq_constraints
end PSDHighGirth.DegreeRelaxation
