import PSDHighGirth.ParityIncidences

namespace PSDHighGirth.IncidenceSystem
open BlockFourier LocalChannels
open scoped BigOperators
attribute [local instance] Classical.propDecidable

lemma prod_bitSign_weight {d : ℕ} (y : Fin d → Bool) :
    (∏ j, bitSign (y j)) = (-1 : ℝ) ^ weight y := by
  change (∏ j, if y j then (-1:ℝ) else 1) = _
  rw [← Finset.prod_filter]
  simp only [Finset.prod_const, weight, terminalSet]

theorem completedBits_weight_parity {t a : ℕ} (b : Fin t → Bool) (y : Cube t a) (i : Fin t) :
    weight (completedBits b y i) % 2 = if b i then 1 else 0 := by
  have he : (-1 : ℝ) ^ weight (completedBits b y i) = bitSign (b i) := by
    rw [← prod_bitSign_weight]
    simp only [sign_completedBits, completedSign_product]
  rw [neg_one_pow_eq_pow_mod_two] at he
  have hm := Nat.mod_two_eq_zero_or_one (weight (completedBits b y i))
  rcases hm with hm | hm
  all_goals cases hb : b i
  all_goals rw [hm, hb] at he
  all_goals norm_num [bitSign, OAI.SquareRootDegree.sign] at he
  all_goals simp only [hm, hb, ite_true, Bool.false_eq_true, ite_false]

def firstCharge {t : ℕ} (v : Fin t) : Fin t → Bool := fun i => decide (i = v)

lemma firstCharge_product {t : ℕ} (v : Fin t) :
    (∏ i, bitSign (firstCharge v i)) = -1 := by
  simp [firstCharge, bitSign, OAI.SquareRootDegree.sign]

theorem cellWeight_sum_odd {t : ℕ} (v : Fin t) (r : ℕ) :
    Odd (∑ i, cellWeight r (firstCharge v i)) := by
  have he : (∑ i, cellWeight r (firstCharge v i)) = t * (2*r+50) + 1 := by
    unfold cellWeight firstCharge
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, decide_eq_true_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  rw [he]
  refine ⟨t*(r+25), ?_⟩
  ring

end PSDHighGirth.IncidenceSystem
