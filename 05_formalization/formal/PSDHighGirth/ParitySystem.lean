import PSDHighGirth.ParitySeparation
import PSDHighGirth.ParityWeights
import PSDHighGirth.ExpandingIncidence

/-! Complete internally constructed parity system on an even number of blocks. -/
namespace PSDHighGirth.ParitySystem
open BlockFourier IncidenceSystem ParityFunctional
open scoped BigOperators

noncomputable def incidence (l : ℕ) : IncidenceEquiv (2*l) 99 (Expanders.Edges l) :=
  Classical.choose (exists_expanding_incidence l)

theorem incidence_expands (l : ℕ) :
    CutParity.Expands (leftVertex (incidence l)) (rightVertex (incidence l)) :=
  Classical.choose_spec (exists_expanding_incidence l)

def charge (t : ℕ) : Fin t → Bool := fun i => decide (i.val = 0)
def degree (t : ℕ) : ℕ := t / 1000

lemma degree_bounds {t : ℕ} (ht : 1000 ≤ t) :
    0 < degree t ∧ 6 * (99 * degree t) < t := by
  unfold degree
  omega

lemma charge_eq_first {t : ℕ} (ht : 0 < t) : charge t = firstCharge ⟨0,ht⟩ := by
  funext i
  simp [charge, firstCharge, Fin.ext_iff]

lemma charge_product {t : ℕ} (ht : 0 < t) : (∏ i, bitSign (charge t i)) = -1 := by
  rw [charge_eq_first ht]
  exact firstCharge_product _

lemma charge_cellWeight_odd {t : ℕ} (ht : 0 < t) (r : ℕ) :
    Odd (∑ i, LocalChannels.cellWeight r (charge t i)) := by
  rw [charge_eq_first ht]
  exact cellWeight_sum_odd _ r

noncomputable def functional (l : ℕ) : (Cube (2*l) 99 → ℝ) →ₗ[ℝ] ℝ :=
  parityFunctional (leftVertex (incidence l)) (rightVertex (incidence l))
    (freeInc (incidence l)) (fun i => bitSign (charge (2*l) i)) (degree (2*l))

noncomputable def shiftedDisagreements (l : ℕ) (ε : ℝ) : Cube (2*l) 99 → ℝ :=
  fun y => (CellMatchings.disagreements (incidence l) (completedBits (charge (2*l)) y) : ℝ) - ε

theorem functional_one (l : ℕ) (hl : 1000 ≤ 2*l) : functional l (fun _ => 1) = 1 :=
  parityFunctional_one _ _ (incidence_expands l) _ _ _ (degree_bounds hl).2

theorem functional_square (l : ℕ) (hl : 1000 ≤ 2*l)
    (f : Cube (2*l) 99 → ℝ) (hf : DegreeAtMost (degree (2*l)) f) :
    0 ≤ functional l (fun y => (f y)^2) :=
  parityFunctional_square_nonneg _ _ (incidence_expands l) _ _
    (fun i => bitSign_sq _) _ (degree_bounds hl).2 f hf

theorem functional_shift (l : ℕ) (hl : 1000 ≤ 2*l) (ε : ℝ) :
    functional l (shiftedDisagreements l ε) = -ε :=
  parityFunctional_shifted_disagreements (incidence l) (incidence_expands l)
    (charge (2*l)) (degree (2*l)) (by norm_num) (degree_bounds hl).1 (degree_bounds hl).2 ε

theorem functional_bound (l : ℕ) (f : Cube (2*l) 99 → ℝ) {B : ℝ}
    (hf : ∀ y, |f y| ≤ B) : |functional l f| ≤ ((2^99)^(2*l) : ℕ) * B :=
  parityFunctional_bound _ _ _ _ (fun i => bitSign_sq _) _ f hf

theorem shiftedDisagreements_lower (l : ℕ) (hl : 0 < l) (ε : ℝ) (y : Cube (2*l) 99) :
    1 - ε ≤ shiftedDisagreements l ε y := by
  have h := disagreements_pos (incidence l) (charge (2*l)) (charge_product (by omega)) y
  have hc : (1:ℝ) ≤ CellMatchings.disagreements (incidence l) (completedBits (charge (2*l)) y) :=
    by exact_mod_cast h
  exact sub_le_sub_right hc ε

#print axioms functional_one
#print axioms functional_square
#print axioms functional_shift
#print axioms functional_bound
#print axioms shiftedDisagreements_lower
end PSDHighGirth.ParitySystem
