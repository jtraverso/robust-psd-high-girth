import PSDHighGirth.AffineLiftTransfer
import PSDHighGirth.ShiftedMatchingModel
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Analysis.Convex.Hull

/-! The full matching polytope, odd-set inequalities, and robust tests.
Coordinates are all representatives u<v; nonedges are identically zero. -/
namespace PSDHighGirth.MatchingPolytope
open OAI.PerfectMatchingPSD
open scoped BigOperators

def IsMatching {n : ℕ} (M : Finset (Edge n)) : Prop :=
  ∀ v : Fin n, (M.filter fun e => e.1.1 = v ∨ e.1.2 = v).card ≤ 1

def IsGraphMatching {n : ℕ} (G : SimpleGraph (Fin n)) (M : Finset (Edge n)) : Prop :=
  IsMatching M ∧ ∀ e ∈ M, G.Adj e.1.1 e.1.2

noncomputable def incidence {n : ℕ} (M : Finset (Edge n)) : Edge n → ℝ :=
  fun e => if e ∈ M then 1 else 0

noncomputable def polytope {n : ℕ} (G : SimpleGraph (Fin n)) : Set (Edge n → ℝ) :=
  convexHull ℝ {x | ∃ M : Finset (Edge n), IsGraphMatching G M ∧ incidence M = x}

noncomputable def internalEdges {n : ℕ} (U : Finset (Fin n)) : Finset (Edge n) :=
  Finset.univ.filter fun e => e.1.1 ∈ U ∧ e.1.2 ∈ U

noncomputable def internalWeight {n : ℕ} (U : Finset (Fin n)) :
    (Edge n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ e ∈ internalEdges U, x e
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.mul_sum]

lemma internalWeight_incidence {n : ℕ} (U : Finset (Fin n)) (M : Finset (Edge n)) :
    internalWeight U (incidence M) =
      ((M.filter fun e => e.1.1 ∈ U ∧ e.1.2 ∈ U).card : ℝ) := by
  classical
  simp only [internalWeight, LinearMap.coe_mk, AddHom.coe_mk, incidence]
  rw [Finset.sum_boole]
  congr 2
  ext e
  simp [internalEdges, and_comm, and_left_comm, and_assoc]

lemma endpoints_le_card {n : ℕ} (U : Finset (Fin n)) (M : Finset (Edge n))
    (hM : IsMatching M) :
    (∑ e ∈ M, ((if e.1.1 ∈ U then 1 else 0) +
      (if e.1.2 ∈ U then 1 else 0) : ℕ)) ≤ U.card := by
  classical
  have pair_count (e : Edge n) :
      (∑ v ∈ U, (if e.1.1 = v ∨ e.1.2 = v then 1 else 0 : ℕ)) =
        (if e.1.1 ∈ U then 1 else 0) + (if e.1.2 ∈ U then 1 else 0) := by
    have pointwise (v : Fin n) :
        (if e.1.1 = v ∨ e.1.2 = v then 1 else 0 : ℕ) =
          (if e.1.1 = v then 1 else 0) + (if e.1.2 = v then 1 else 0) := by
      have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
      by_cases h₁ : e.1.1 = v <;> by_cases h₂ : e.1.2 = v <;> simp_all
    simp_rw [pointwise]
    simp [Finset.sum_add_distrib]
  calc
    _ = ∑ e ∈ M, ∑ v ∈ U,
        (if e.1.1 = v ∨ e.1.2 = v then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro e _
      exact (pair_count e).symm
    _ = ∑ v ∈ U, ∑ e ∈ M,
        (if e.1.1 = v ∨ e.1.2 = v then 1 else 0 : ℕ) := Finset.sum_comm
    _ = ∑ v ∈ U, (M.filter fun e => e.1.1 = v ∨ e.1.2 = v).card := by
      simp only [Finset.sum_boole, Nat.cast_id]
    _ ≤ ∑ _v ∈ U, 1 := Finset.sum_le_sum (fun v _ => hM v)
    _ = U.card := by simp

lemma twice_internal_le_card {n : ℕ} (U : Finset (Fin n)) (M : Finset (Edge n))
    (hM : IsMatching M) :
    2 * (M.filter fun e => e.1.1 ∈ U ∧ e.1.2 ∈ U).card ≤ U.card := by
  classical
  have term (e : Edge n) :
      2 * (if e.1.1 ∈ U ∧ e.1.2 ∈ U then 1 else 0 : ℕ) ≤
        (if e.1.1 ∈ U then 1 else 0) + (if e.1.2 ∈ U then 1 else 0) := by
    by_cases h₁ : e.1.1 ∈ U <;> by_cases h₂ : e.1.2 ∈ U <;> simp [h₁, h₂]
  have h := Finset.sum_le_sum (s := M) (fun e _ => term e)
  simp only [← Finset.mul_sum, Finset.sum_boole, Nat.cast_id] at h
  exact h.trans (endpoints_le_card U M hM)

lemma odd_internal_inequality {n : ℕ} (U : OddCut n) (M : Finset (Edge n))
    (hM : IsMatching M) :
    2 * internalWeight U.1 (incidence M) ≤ (U.1.card : ℝ) - 1 := by
  have h := twice_internal_le_card U.1 M hM
  obtain ⟨k, hk⟩ := U.2
  have hnat : 2 * (M.filter fun e => e.1.1 ∈ U.1 ∧ e.1.2 ∈ U.1).card + 1 ≤
      U.1.card := by omega
  rw [internalWeight_incidence]
  have hreal : (2 : ℝ) * (M.filter fun e => e.1.1 ∈ U.1 ∧ e.1.2 ∈ U.1).card + 1 ≤
      (U.1.card : ℝ) := by exact_mod_cast hnat
  linarith

theorem odd_set_inequality {n : ℕ} (G : SimpleGraph (Fin n)) (U : OddCut n)
    {x : Edge n → ℝ} (hx : x ∈ polytope G) :
    2 * internalWeight U.1 x ≤ (U.1.card : ℝ) - 1 := by
  have hgen : {x | ∃ M : Finset (Edge n), IsGraphMatching G M ∧ incidence M = x} ⊆
      {x | internalWeight U.1 x ≤ ((U.1.card : ℝ) - 1) / 2} := by
    rintro x ⟨M, hM, rfl⟩
    have h := odd_internal_inequality U M hM.1
    change internalWeight U.1 (incidence M) ≤ _
    linarith
  have hconv : Convex ℝ {x | internalWeight U.1 x ≤ ((U.1.card : ℝ) - 1) / 2} :=
    (convex_Iic _).linear_preimage (internalWeight U.1)
  have h := convexHull_min hgen hconv hx
  change internalWeight U.1 x ≤ _ at h
  linarith

lemma incidence_mem_polytope {n : ℕ} (G : SimpleGraph (Fin n))
    (M : Finset (Edge n)) (hM : IsGraphMatching G M) : incidence M ∈ polytope G :=
  subset_convexHull ℝ _ ⟨M, hM, rfl⟩

noncomputable def shiftedTest {n : ℕ} (ρ : ℝ) (U : OddCut n) :
    (Edge n → ℝ) →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ (Edge n → ℝ) ((U.1.card : ℝ) - 1 + ρ) -
    (2 : ℝ) • (internalWeight U.1).toAffineMap

@[simp] lemma shiftedTest_apply {n : ℕ} (ρ : ℝ) (U : OddCut n) (x : Edge n → ℝ) :
    shiftedTest ρ U x = (U.1.card : ℝ) - 1 + ρ - 2 * internalWeight U.1 x := rfl

/-- Validity on the entire scaled full matching polytope, with explicit error. -/
theorem shiftedTest_nonneg_on_outer {n : ℕ} (G : SimpleGraph (Fin n))
    (U : OddCut n) {ε ρ : ℝ} (hscale : 0 ≤ 1 + ε)
    (hbudget : ε * ((U.1.card : ℝ) - 1) ≤ ρ)
    {x : Edge n → ℝ} (hx : x ∈ (fun y => (1 + ε) • y) '' polytope G) :
    0 ≤ shiftedTest ρ U x := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hodd := odd_set_inequality G U hy
  have h := mul_le_mul_of_nonneg_left hodd hscale
  simp only [shiftedTest_apply, map_smul, smul_eq_mul]
  nlinarith

theorem shiftedTest_at_perfect_matching {n : ℕ} (ρ : ℝ) (U : OddCut n)
    (M : PerfectMatching n) :
    shiftedTest ρ U (incidence M.1) = ShiftedMatching.shiftedSlack ρ U M := by
  have h := ShiftedMatching.cut_degree_identity U.1 M
  have hr : (U.1.card : ℝ) =
      2 * (M.1.filter fun e => e.1.1 ∈ U.1 ∧ e.1.2 ∈ U.1).card +
      crossingCount U.1 M := by exact_mod_cast h
  simp only [shiftedTest_apply, internalWeight_incidence, ShiftedMatching.shiftedSlack]
  linarith

end PSDHighGirth.MatchingPolytope
