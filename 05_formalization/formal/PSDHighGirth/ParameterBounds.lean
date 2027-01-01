import Mathlib.Algebra.Ring.Parity
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact parameter estimates for the uniformly spaced selector construction.
These statements contain no graph or PSD-rank assumptions. -/
namespace PSDHighGirth.Parameters

def selectorSpacing (g : ℕ) : ℕ := (g + 2) / 6
def selectorLength (n g : ℕ) : ℕ := 2 * selectorSpacing g * (n - 2) + 1
def coreOrder (n g : ℕ) : ℕ := n * selectorLength n g
def deficit (n g : ℕ) : ℕ := coreOrder n g - n * (n - 3)

theorem spacing_pos {g : ℕ} (hg : 4 ≤ g) : 1 ≤ selectorSpacing g := by
  unfold selectorSpacing
  omega

theorem girth_le_spacing {g : ℕ} (_hg : 4 ≤ g) :
    g ≤ 6 * selectorSpacing g + 3 := by
  unfold selectorSpacing
  omega

theorem spacing_lower {g : ℕ} (hg : 4 ≤ g) :
    g ≤ 9 * selectorSpacing g := by
  have h₁ := spacing_pos hg
  have h₂ := girth_le_spacing hg
  omega

theorem spacing_upper {g : ℕ} (hg : 4 ≤ g) :
    4 * selectorSpacing g ≤ g := by
  unfold selectorSpacing
  omega

theorem core_lower {n g : ℕ} (hn : 4 ≤ n) (hg : 4 ≤ g) :
    n ^ 2 * g ≤ 9 * coreOrder n g := by
  let t := selectorSpacing g
  have h₉ : g ≤ 9 * t := spacing_lower hg
  have hn₂ : n ≤ 2 * (n - 2) := by omega
  have hm := Nat.mul_le_mul_left t hn₂
  have hi : n * t ≤ 2 * t * (n - 2) + 1 := by nlinarith
  have hc : n * (n * t) ≤ coreOrder n g := by
    exact Nat.mul_le_mul_left n hi
  calc
    n ^ 2 * g ≤ n ^ 2 * (9 * t) := Nat.mul_le_mul_left (n ^ 2) h₉
    _ = 9 * (n * (n * t)) := by ring
    _ ≤ 9 * coreOrder n g := Nat.mul_le_mul_left 9 hc

theorem core_upper {n g : ℕ} (hn : 4 ≤ n) (hg : 4 ≤ g) :
    2 * coreOrder n g ≤ n ^ 2 * g := by
  let t := selectorSpacing g
  have ht : 1 ≤ t := spacing_pos hg
  have h₄ : 4 * t ≤ g := spacing_upper hg
  have hi : 2 * t * (n - 2) + 1 ≤ 2 * t * n := by
    calc
      2 * t * (n - 2) + 1 ≤ 2 * t * (n - 2) + 4 * t := by omega
      _ = 2 * t * ((n - 2) + 2) := by ring
      _ = 2 * t * n := by rw [Nat.sub_add_cancel (by omega : 2 ≤ n)]
  have hc : coreOrder n g ≤ 2 * t * n ^ 2 := by
    calc
      coreOrder n g ≤ n * (2 * t * n) := Nat.mul_le_mul_left n hi
      _ = 2 * t * n ^ 2 := by ring
  calc
    2 * coreOrder n g ≤ 2 * (2 * t * n ^ 2) := Nat.mul_le_mul_left 2 hc
    _ = (4 * t) * n ^ 2 := by ring
    _ ≤ g * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) h₄
    _ = n ^ 2 * g := by ring

theorem deficit_eq_mul (n g : ℕ) :
    deficit n g = n * (selectorLength n g - (n - 3)) := by
  simp only [deficit, coreOrder, Nat.mul_sub_left_distrib]

theorem deficit_even {n g : ℕ} (hn : Even n) : Even (deficit n g) := by
  rw [deficit_eq_mul]
  exact hn.mul_right _

theorem deficit_at_least_two {n g : ℕ} (hn : 4 ≤ n) (hg : 4 ≤ g) :
    2 ≤ deficit n g := by
  have ht := spacing_pos hg
  have hm : n - 2 ≤ selectorSpacing g * (n - 2) := by
    calc
      n - 2 = 1 * (n - 2) := by omega
      _ ≤ selectorSpacing g * (n - 2) := Nat.mul_le_mul_right (n - 2) ht
  have hc : 2 ≤ selectorLength n g - (n - 3) := by
    unfold selectorLength
    simp only [Nat.mul_assoc]
    omega
  rw [deficit_eq_mul]
  have h₂ : 2 ≤ n * 2 := by omega
  exact h₂.trans (Nat.mul_le_mul_left n hc)

theorem completed_order_le {N₀ g : ℕ} (h : N₀ ≤ 2 ^ g) :
    N₀ + 2 ^ g ≤ 2 ^ (g + 1) := by
  calc
    N₀ + 2 ^ g ≤ 2 ^ g + 2 ^ g := Nat.add_le_add_right h _
    _ = 2 ^ (g + 1) := by rw [pow_succ]; omega

theorem complementary_row_endpoint {C Z D : ℝ}
    (hC : 0 < C) (hZ : C ≤ Z) (hD : D ≤ C / 2 - 1) :
    D / Z < 1 / 2 := by
  have hZpos : 0 < Z := lt_of_lt_of_le hC hZ
  apply (div_lt_iff₀ hZpos).2
  linarith

#print axioms spacing_pos
#print axioms girth_le_spacing
#print axioms spacing_lower
#print axioms spacing_upper
#print axioms core_lower
#print axioms core_upper
#print axioms deficit_eq_mul
#print axioms deficit_even
#print axioms deficit_at_least_two
#print axioms completed_order_le
#print axioms complementary_row_endpoint

end PSDHighGirth.Parameters
