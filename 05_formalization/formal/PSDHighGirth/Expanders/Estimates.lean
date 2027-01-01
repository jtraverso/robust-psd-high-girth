import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

namespace PSDHighGirth.Expanders
open scoped BigOperators

/-- A coarse binomial bound sufficient for the degree-100 existence proof. -/
theorem choose_le_ratio_pow (N k : ℕ) (hk : 0 < k) :
    (N.choose k : ℝ) ≤ (3*(N:ℝ)/k)^k := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hf0 : (k.factorial : ℝ) ≠ 0 := by positivity
  calc
    (N.choose k : ℝ) ≤ (N:ℝ)^k / k.factorial := Nat.choose_le_pow_div k N
    _ = ((N:ℝ)/k)^k * ((k:ℝ)^k / k.factorial) := by
      rw [div_pow]
      field_simp
    _ ≤ ((N:ℝ)/k)^k * Real.exp (k:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (k:ℝ) (by positivity) k) (by positivity)
    _ = ((N:ℝ)/k)^k * Real.exp 1 ^ k := by rw [← Real.exp_nat_mul]; simp
    _ ≤ ((N:ℝ)/k)^k * 3^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le k) (by positivity)
    _ = (3*(N:ℝ)/k)^k := by rw [← mul_pow]; congr 1; ring

/-- Sampling without replacement has at most the independent sampling success probability. -/
theorem descFactorial_ratio_bound (b l r : ℕ) (hbl : b ≤ l) (hrl : r ≤ l) :
    (b.descFactorial r : ℝ) / l.descFactorial r ≤ ((b:ℝ)/l)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrl' : r ≤ l := by omega
    have hrlt : r < l := by omega
    have hlpos : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
    have hden : (0 : ℝ) < (l-r:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hrlt
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, pow_succ]
    by_cases hbr : b ≤ r
    · simp [Nat.sub_eq_zero_of_le hbr]
      positivity
    have hrb : r ≤ b := by omega
    have hratio : ((b-r:ℕ):ℝ) / (l-r:ℕ) ≤ (b:ℝ)/l := by
      rw [div_le_div_iff₀ hden hlpos]
      rw [Nat.cast_sub hrb, Nat.cast_sub hrl']
      have hb : (b:ℝ) ≤ l := by exact_mod_cast hbl
      nlinarith
    have hmul := mul_le_mul hratio (ih hrl') (by positivity) (by positivity)
    simpa only [mul_comm] using hmul

/-- The fixed numerical factor in the coarse union bound is below one quarter. -/
theorem degree100_constant : (3600 : ℝ) * (2/3)^32 < 1/4 := by norm_num

theorem choose_mono_below_half (N : ℕ) {j w : ℕ} (hjw : j ≤ w) (hhalf : 2*w ≤ N) :
    N.choose j ≤ N.choose w := by
  induction w generalizing j with
  | zero =>
    have he : j = 0 := by omega
    subst j
    rfl
  | succ w ih =>
    by_cases he : j = w+1
    · subst j; rfl
    · exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem sum_choose_small (N w : ℕ) (hw : 0 < w) (hhalf : 2*w ≤ N) :
    (∑ j ∈ Finset.range (w+1), (N.choose j : ℝ)) ≤ (6*(N:ℝ)/w)^w := by
  have hpow : ((w+1:ℕ):ℝ) ≤ (2:ℝ)^w := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=w)))
  calc
    (∑ j ∈ Finset.range (w+1), (N.choose j : ℝ)) ≤
        ∑ _j ∈ Finset.range (w+1), (N.choose w : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      exact_mod_cast choose_mono_below_half N (by have hj' := Finset.mem_range.mp hj; omega) hhalf
    _ = ((w+1:ℕ):ℝ) * (N.choose w : ℝ) := by simp
    _ ≤ (2:ℝ)^w * (3*(N:ℝ)/w)^w :=
      mul_le_mul hpow (choose_le_ratio_pow N w hw) (by positivity) (by positivity)
    _ = (6*(N:ℝ)/w)^w := by rw [← mul_pow]; congr 1; ring

theorem exception_patterns_bound {N w : ℕ} (hw : 0 < w) (hN : N ≤ 100*w) :
    (∑ j ∈ Finset.range (w+1), (N.choose j : ℝ)) ≤ (600:ℝ)^w := by
  calc
    (∑ j ∈ Finset.range (w+1), (N.choose j : ℝ)) ≤
        ∑ j ∈ Finset.range (w+1), ((100*w).choose j : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      exact_mod_cast Nat.choose_le_choose j hN
    _ ≤ (6*((100*w:ℕ):ℝ)/w)^w := sum_choose_small (100*w) w hw (by omega)
    _ = (600:ℝ)^w := by
      congr 1
      push_cast
      field_simp
      <;> ring

theorem cut_union_bound_numeric {l w : ℕ} (hw : 0 < w) (hwl : w ≤ l) :
    ((2*l).choose w : ℝ) * (600:ℝ)^w * (2*(w:ℝ)/(3*l))^(32*w) ≤ (1/4:ℝ)^w := by
  have hl : 0 < l := lt_of_lt_of_le hw hwl
  have hwR : (0:ℝ) < w := by exact_mod_cast hw
  have hlR : (0:ℝ) < l := by exact_mod_cast hl
  have hchoose : ((2*l).choose w : ℝ) ≤ (6*(l:ℝ)/w)^w := by
    convert choose_le_ratio_pow (2*l) w hw using 1 <;> push_cast <;> ring
  have hq0 : (0:ℝ) ≤ (w:ℝ)/l := by positivity
  have hq1 : (w:ℝ)/l ≤ 1 := by
    apply (div_le_one hlR).mpr
    exact_mod_cast hwl
  have hqpow : ((w:ℝ)/l)^31 ≤ 1 := by
    simpa using pow_le_pow_left₀ hq0 hq1 31
  have hid : (6*(l:ℝ)/w)*600*(2*(w:ℝ)/(3*l))^32 =
      3600*(2/3:ℝ)^32*((w:ℝ)/l)^31 := by
    field_simp
    <;> ring
  have hinside : (6*(l:ℝ)/w)*600*(2*(w:ℝ)/(3*l))^32 ≤ 1/4 := by
    rw [hid]
    calc
      3600*(2/3:ℝ)^32*((w:ℝ)/l)^31 ≤ 3600*(2/3:ℝ)^32*1 :=
        mul_le_mul_of_nonneg_left hqpow (by positivity)
      _ ≤ 1/4 := by simpa using degree100_constant.le
  calc
    ((2*l).choose w : ℝ) * (600:ℝ)^w * (2*(w:ℝ)/(3*l))^(32*w) ≤
        (6*(l:ℝ)/w)^w * 600^w * (2*(w:ℝ)/(3*l))^(32*w) := by
      gcongr
    _ = ((6*(l:ℝ)/w)*600*(2*(w:ℝ)/(3*l))^32)^w := by
      rw [mul_pow, mul_pow, pow_mul]
    _ ≤ (1/4:ℝ)^w := pow_le_pow_left₀ (by positivity) hinside w

theorem geometric_quarter_sum (l : ℕ) :
    (∑ w ∈ Finset.range l, (1/4:ℝ)^(w+1)) < 1 := by
  have he : (∑ w ∈ Finset.range l, (1/4:ℝ)^(w+1)) = (1-(1/4:ℝ)^l)/3 := by
    induction l with
    | zero => simp
    | succ l ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [he]
  have hp : (0:ℝ) ≤ (1/4:ℝ)^l := by positivity
  linarith

#print axioms choose_le_ratio_pow
#print axioms descFactorial_ratio_bound
#print axioms exception_patterns_bound
#print axioms cut_union_bound_numeric
#print axioms geometric_quarter_sum

end PSDHighGirth.Expanders
