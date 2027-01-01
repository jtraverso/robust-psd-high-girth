import PSDHighGirth.ParameterBounds

namespace PSDHighGirth.Parameters

/-- Exact identity behind the strict majority of degree-two vertices in the
uniform selector core; all natural-number subtractions are discharged. -/
theorem deficit_density_identity {n g : ℕ} (hn : 4 ≤ n) (hg : 4 ≤ g) :
    2 * deficit n g = coreOrder n g +
      n * (2 * (selectorSpacing g - 1) * (n - 2) + 3) := by
  have ht := spacing_pos hg
  have hp : (selectorSpacing g-1)*(n-2)+(n-2) = selectorSpacing g*(n-2) := by
    rw [← add_one_mul, Nat.sub_add_cancel ht]
  have hm : n-2 ≤ selectorSpacing g*(n-2) := by omega
  have hl : 2 * (selectorLength n g - (n-3)) =
      selectorLength n g + 2*(selectorSpacing g-1)*(n-2)+3 := by
    unfold selectorLength
    simp only [Nat.mul_assoc]
    omega
  rw [deficit_eq_mul,coreOrder]
  calc
    2*(n*(selectorLength n g-(n-3))) = n*(2*(selectorLength n g-(n-3))) := by ring
    _ = n*(selectorLength n g+2*(selectorSpacing g-1)*(n-2)+3) := by rw [hl]
    _ = n*selectorLength n g+n*(2*(selectorSpacing g-1)*(n-2)+3) := by ring

theorem deficit_majority {n g : ℕ} (hn : 4 ≤ n) (hg : 4 ≤ g) :
    coreOrder n g < 2*deficit n g := by
  rw [deficit_density_identity hn hg]
  have hp : 0 < n*(2*(selectorSpacing g-1)*(n-2)+3) := Nat.mul_pos (by omega) (by omega)
  omega

theorem deficit_excess_identity {n g : ℕ} (hn : 4 ≤ n) (hg : 4 ≤ g) :
    2*deficit n g-coreOrder n g = n*(2*(selectorSpacing g-1)*(n-2)+3) := by
  have h := deficit_density_identity hn hg
  omega

/-- The same exact count before selecting a target girth, for every positive
integer port spacing t. -/
theorem uniform_selector_deficit_identity {n t : ℕ} (hn : 4 ≤ n) (ht : 1 ≤ t) :
    2*(n*(2*t*(n-2)+1)-n*(n-3)) =
      n*(2*t*(n-2)+1)+n*(2*(t-1)*(n-2)+3) := by
  have hs : selectorSpacing (6*t)=t := by unfold selectorSpacing; omega
  simpa only [deficit,coreOrder,selectorLength,hs] using
    deficit_density_identity hn (by omega : 4≤6*t)

#print axioms deficit_density_identity
#print axioms deficit_majority
#print axioms uniform_selector_deficit_identity

end PSDHighGirth.Parameters
