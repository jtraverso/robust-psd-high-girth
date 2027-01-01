import PSDHighGirth.AffineLiftTransfer
import Mathlib.Analysis.Convex.Hull

/-! A supporting hyperplane of a convex hull selects exactly the hull of the
generators that attain it. No finite-dimensional separation assumption is used. -/
namespace PSDHighGirth
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem convexHull_inter_maximizers (S : Set V) (f : V →ₗ[ℝ] ℝ) (c : ℝ)
    (hbound : ∀ x ∈ S, f x ≤ c) :
    convexHull ℝ S ∩ {x | f x = c} = convexHull ℝ (S ∩ {x | f x = c}) := by
  let F := convexHull ℝ (S ∩ {x | f x = c})
  have hgen : S ⊆ {x | f x ≤ c ∧ (f x = c → x ∈ F)} := by
    intro x hx
    refine ⟨hbound x hx, fun heq => ?_⟩
    exact subset_convexHull ℝ _ ⟨hx, heq⟩
  have hconv : Convex ℝ {x | f x ≤ c ∧ (f x = c → x ∈ F)} := by
    intro x hx y hy a b ha hb hab
    have hval : f (a • x + b • y) = a * f x + b * f y := by simp
    have habc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    have hu : a * f x + b * f y ≤ c := by
      have h₁ := mul_le_mul_of_nonneg_left hx.1 ha
      have h₂ := mul_le_mul_of_nonneg_left hy.1 hb
      linarith
    refine ⟨by simpa only [hval] using hu, ?_⟩
    intro heq
    have heq' : a * f x + b * f y = c := by simpa only [hval] using heq
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      have hyc : f y = c := by simpa [ha0, hb1] using heq'
      simpa [ha0, hb1] using hy.2 hyc
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith
      have hxc : f x = c := by simpa [ha1, hb0] using heq'
      simpa [ha1, hb0] using hx.2 hxc
    have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have hxc : f x = c := by
      have h₂ := mul_le_mul_of_nonneg_left hy.1 hb
      by_contra hne
      have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne hx.1 hne) hap
      linarith
    have hyc : f y = c := by
      have h₁ := mul_le_mul_of_nonneg_left hx.1 ha
      by_contra hne
      have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne hy.1 hne) hbp
      linarith
    exact (convex_convexHull ℝ _) (hx.2 hxc) (hy.2 hyc) ha hb hab
  apply Set.Subset.antisymm
  · intro x hx
    exact (convexHull_min hgen hconv hx.1).2 hx.2
  · apply convexHull_min
    · exact fun x hx => ⟨subset_convexHull ℝ S hx.1, hx.2⟩
    · exact (convex_convexHull ℝ S).inter
        ((convex_singleton c).linear_preimage f)

end PSDHighGirth
