import PSDHighGirth.MatchingPolytope
import PSDHighGirth.ExposedHull

/-! The exact supporting face obtained by keeping specified edges. -/
namespace PSDHighGirth.MatchingPolytope
open OAI.PerfectMatchingPSD
open scoped BigOperators

lemma sum_incident_degrees {n : ℕ} (M : Finset (Edge n)) :
    (∑ v : Fin n, (M.filter fun e => e.1.1 = v ∨ e.1.2 = v).card) = 2 * M.card := by
  classical
  have pair_count (e : Edge n) :
      (∑ v : Fin n, (if e.1.1 = v ∨ e.1.2 = v then 1 else 0 : ℕ)) = 2 := by
    have pointwise (v : Fin n) :
        (if e.1.1 = v ∨ e.1.2 = v then 1 else 0 : ℕ) =
          (if e.1.1 = v then 1 else 0) + (if e.1.2 = v then 1 else 0) := by
      have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
      by_cases h₁ : e.1.1 = v <;> by_cases h₂ : e.1.2 = v <;> simp_all
    simp_rw [pointwise]
    simp [Finset.sum_add_distrib]
  calc
    _ = ∑ v : Fin n, ∑ e ∈ M,
        (if e.1.1 = v ∨ e.1.2 = v then 1 else 0 : ℕ) := by
      simp only [Finset.sum_boole, Nat.cast_id]
    _ = ∑ e ∈ M, ∑ v : Fin n,
        (if e.1.1 = v ∨ e.1.2 = v then 1 else 0 : ℕ) := Finset.sum_comm
    _ = ∑ _e ∈ M, 2 := Finset.sum_congr rfl (fun e _ => pair_count e)
    _ = 2 * M.card := by simp [mul_comm]

lemma matching_card_bound {n : ℕ} (M : Finset (Edge n)) (hM : IsMatching M) :
    2 * M.card ≤ n := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hM v)
  simpa [sum_incident_degrees] using h

lemma matching_perfect_iff_card {n : ℕ} (M : Finset (Edge n)) (hM : IsMatching M) :
    IsPerfectMatching M ↔ 2 * M.card = n := by
  classical
  constructor
  · intro h
    have hs := sum_incident_degrees M
    have h' : ∀ v, (M.filter fun e => e.1.1 = v ∨ e.1.2 = v).card = 1 := h
    simpa [h'] using hs.symm
  · intro hc v
    have hs : (∑ v : Fin n, (M.filter fun e => e.1.1 = v ∨ e.1.2 = v).card) =
        ∑ _v : Fin n, 1 := by simp [sum_incident_degrees, hc]
    exact ((Finset.sum_eq_sum_iff_of_le (fun v _ => hM v)).mp hs) v (Finset.mem_univ v)

noncomputable def keptWeight {n : ℕ} (F : Finset (Edge n)) : (Edge n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ e ∈ F, x e
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.mul_sum]

lemma keptWeight_incidence {n : ℕ} (F M : Finset (Edge n)) :
    keptWeight F (incidence M) = ((M ∩ F).card : ℝ) := by
  classical
  simp only [keptWeight, LinearMap.coe_mk, AddHom.coe_mk, incidence]
  rw [Finset.sum_boole]
  congr 2
  ext e
  simp [and_comm]

lemma keptWeight_matching_bound {n : ℕ} (F M : Finset (Edge n)) (hM : IsMatching M) :
    keptWeight F (incidence M) ≤ (n : ℝ) / 2 := by
  rw [keptWeight_incidence]
  have hcard := matching_card_bound M hM
  have hi : (M ∩ F).card ≤ M.card := Finset.card_le_card Finset.inter_subset_left
  have hr : (2 : ℝ) * M.card ≤ n := by exact_mod_cast hcard
  have hir : ((M ∩ F).card : ℝ) ≤ M.card := by exact_mod_cast hi
  linarith

lemma keptWeight_eq_iff {n : ℕ} (F M : Finset (Edge n)) (hM : IsMatching M) :
    keptWeight F (incidence M) = (n : ℝ) / 2 ↔ IsPerfectMatching M ∧ M ⊆ F := by
  classical
  rw [keptWeight_incidence, matching_perfect_iff_card M hM]
  constructor
  · intro h
    have hh : (2 : ℝ) * (M ∩ F).card = n := by linarith
    have hi : 2 * (M ∩ F).card = n := by exact_mod_cast hh
    have hcard := matching_card_bound M hM
    have hle : (M ∩ F).card ≤ M.card := Finset.card_le_card Finset.inter_subset_left
    have heq : M ∩ F = M := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    exact ⟨by omega, Finset.inter_eq_left.mp heq⟩
  · rintro ⟨hcard, hsub⟩
    rw [Finset.inter_eq_left.mpr hsub]
    have hr : (2 : ℝ) * M.card = n := by exact_mod_cast hcard
    linarith

theorem keptWeight_polytope_bound {n : ℕ} (G : SimpleGraph (Fin n))
    (F : Finset (Edge n)) {x : Edge n → ℝ} (hx : x ∈ polytope G) :
    keptWeight F x ≤ (n : ℝ) / 2 := by
  apply convexHull_min (t := {x | keptWeight F x ≤ (n : ℝ) / 2}) ?_ ?_ hx
  · rintro x ⟨M, hM, rfl⟩
    exact keptWeight_matching_bound F M hM.1
  · exact (convex_Iic _).linear_preimage (keptWeight F)

/-- Maximizing the kept-edge sum selects precisely the perfect matchings using
only kept edges. This is a face of the full matching polytope. -/
theorem kept_edges_face {n : ℕ} (G : SimpleGraph (Fin n)) (F : Finset (Edge n)) :
    polytope G ∩ {x | keptWeight F x = (n : ℝ) / 2} =
      convexHull ℝ {x | ∃ M : Finset (Edge n), IsGraphMatching G M ∧
        IsPerfectMatching M ∧ M ⊆ F ∧ incidence M = x} := by
  let S : Set (Edge n → ℝ) :=
    {x | ∃ M : Finset (Edge n), IsGraphMatching G M ∧ incidence M = x}
  have hb : ∀ x ∈ S, keptWeight F x ≤ (n : ℝ) / 2 := by
    rintro x ⟨M, hM, rfl⟩
    exact keptWeight_matching_bound F M hM.1
  have hs : S ∩ {x | keptWeight F x = (n : ℝ) / 2} =
      {x | ∃ M : Finset (Edge n), IsGraphMatching G M ∧
        IsPerfectMatching M ∧ M ⊆ F ∧ incidence M = x} := by
    ext x
    constructor
    · rintro ⟨⟨M, hM, rfl⟩, heq⟩
      obtain ⟨hp, hf⟩ := (keptWeight_eq_iff F M hM.1).mp heq
      exact ⟨M, hM, hp, hf, rfl⟩
    · rintro ⟨M, hM, hp, hf, rfl⟩
      exact ⟨⟨M, hM, rfl⟩, (keptWeight_eq_iff F M hM.1).mpr ⟨hp, hf⟩⟩
  change convexHull ℝ S ∩ _ = _
  rw [convexHull_inter_maximizers S (keptWeight F) ((n : ℝ) / 2) hb, hs]

end PSDHighGirth.MatchingPolytope
