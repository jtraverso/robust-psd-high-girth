import PSDHighGirth.ProductWeights
import PSDHighGirth.ProductCubeSmoothing

namespace PSDHighGirth.ProductSquareSmoothing
open ProductCubeSmoothing
open scoped BigOperators
variable {Y : Type} [Fintype Y] {θ : ℝ}

theorem productWeight_eq_pi (Cs : List (Channel Y θ))
    (m : Parameters Cs) (y : Points Cs) (x : Inputs Cs) :
    productWeight Cs m y x = ∏ i : Fin Cs.length,
      (Cs.get i).π (parameterEquiv Cs m i) (pointEquiv Cs y i) (inputEquiv Cs x i) := by
  induction Cs with
  | nil => simp [productWeight]
  | cons C Cs ih =>
    change C.π m.1 y.2 x.1 * productWeight Cs m.2 y.1 x.2 = _
    dsimp only [List.length_cons]
    rw [ih, Fin.prod_univ_succ]
    rfl

theorem productWeight_support (Cs : List (Channel Y θ))
    (m : Parameters Cs) (y : Points Cs) (x : Inputs Cs)
    (hx : productWeight Cs m y x ≠ 0) (i : Fin Cs.length) :
    (Cs.get i).π (parameterEquiv Cs m i) (pointEquiv Cs y i) (inputEquiv Cs x i) ≠ 0 := by
  rw [productWeight_eq_pi] at hx
  exact (Finset.prod_ne_zero_iff.mp hx) i (Finset.mem_univ i)

end PSDHighGirth.ProductSquareSmoothing
