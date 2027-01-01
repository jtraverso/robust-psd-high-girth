import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

noncomputable section
set_option maxRecDepth 4000
namespace PSDHighGirth.LocalBinomialBounds
open scoped BigOperators

def central (n : ℕ) : ℝ := n.centralBinom

lemma central_pos (n : ℕ) : 0 < central n := by
  unfold central
  exact_mod_cast Nat.centralBinom_pos n

lemma central_recurrence (n : ℕ) :
    ((n:ℝ)+1)*central (n+1) = 2*(2*n+1)*central n := by
  unfold central
  exact_mod_cast Nat.succ_mul_centralBinom_succ n

lemma central_sq_upper (n : ℕ) : ((n:ℝ)+1)*(central n)^2 ≤ 16^n := by
  induction n with
  | zero => norm_num [central, Nat.centralBinom]
  | succ n ih =>
    have hr := congrArg (fun x : ℝ => x^2) (central_recurrence n)
    have hp : 4*(2*(n:ℝ)+1)^2*((n:ℝ)+2) ≤ 16*((n:ℝ)+1)^3 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hp (sq_nonneg (central n))
    have hih := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 16*((n:ℝ)+1)^2)
    rw [pow_succ (16:ℝ) n]
    push_cast
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < ((n:ℝ)+1)^2)).mp
    have hr' := congrArg (fun x : ℝ => ((n:ℝ)+2)*x) hr
    nlinarith

lemma central_sq_lower (n : ℕ) : 16^n ≤ (4*(n:ℝ)+1)*(central n)^2 := by
  induction n with
  | zero => norm_num [central, Nat.centralBinom]
  | succ n ih =>
    have hr := congrArg (fun x : ℝ => x^2) (central_recurrence n)
    have hp : 16*((n:ℝ)+1)^2*(4*n+1) ≤ 4*(2*(n:ℝ)+1)^2*(4*n+5) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hp (sq_nonneg (central n))
    have hih := mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 16*((n:ℝ)+1)^2)
    rw [pow_succ (16:ℝ) n]
    push_cast
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < ((n:ℝ)+1)^2)).mp
    have hr' := congrArg (fun x : ℝ => (4*(n:ℝ)+5)*x) hr
    nlinarith

lemma central_ratio_identity {u j : ℕ} (hj : j ≤ u) :
    ((u.choose j:ℝ)^2 / (2*u).choose (2*j)) =
      central j * central (u-j) / central u := by
  have h2 : 2*j ≤ 2*u := by omega
  unfold central Nat.centralBinom
  rw [Nat.cast_choose ℝ hj, Nat.cast_choose ℝ h2,
    Nat.cast_choose ℝ (by omega : j ≤ 2*j),
    Nat.cast_choose ℝ (by omega : u-j ≤ 2*(u-j)),
    Nat.cast_choose ℝ (by omega : u ≤ 2*u)]
  rw [show 2*j-j=j by omega, show 2*(u-j)-(u-j)=u-j by omega,
    show 2*u-u=u by omega, show 2*u-2*j=2*(u-j) by omega]
  have hz (a : ℕ) : (a.factorial:ℝ) ≠ 0 := by positivity
  field_simp
  <;> ring

lemma binomial_ratio_sq_bound {u j : ℕ} (hj : j ≤ u) :
    ((u.choose j:ℝ)^2 / (2*u).choose (2*j))^2 ≤
      (4*(u:ℝ)+1) / (((j:ℝ)+1)*((u-j:ℕ)+1)) := by
  rw [central_ratio_identity hj, div_pow, mul_pow]
  apply (div_le_div_iff₀ (sq_pos_of_pos (central_pos u)) (by positivity)).mpr
  have hu := central_sq_lower u
  have hj' := central_sq_upper j
  have hk := central_sq_upper (u-j)
  have hm := mul_le_mul hj' hk (by positivity) (by positivity)
  have he : (16:ℝ)^j * 16^(u-j) = 16^u := by rw [← pow_add, Nat.add_sub_of_le hj]
  rw [he] at hm
  push_cast at hm
  nlinarith

lemma binomial_ratio_sq_common {u j h m : ℕ} (hj : j ≤ m) (hm : m ≤ u) (hu : u ≤ h) :
    ((u.choose j:ℝ)^2 / (2*u).choose (2*j))^2 ≤
      4*((h:ℝ)+1) / (((j:ℝ)+1)*((m-j:ℕ)+1)) := by
  apply (binomial_ratio_sq_bound (hj.trans hm)).trans
  have hsub : m-j ≤ u-j := Nat.sub_le_sub_right hm _
  apply div_le_div₀ (by positivity) (by exact_mod_cast (show 4*u+1 ≤ 4*(h+1) by omega))
    (by positivity)
  gcongr

lemma choose_step_le_three {r a : ℕ} (ha : r ≤ 2*a) :
    (2*r).choose (a+1) ≤ 3*(2*r).choose a := by
  have he := Nat.choose_succ_right_eq (2*r) a
  have hh : 2*r-a ≤ 3*(a+1) := by omega
  have hm := Nat.mul_le_mul_left ((2*r).choose a) hh
  nlinarith

lemma choose_growth_le {r k t : ℕ} (hk : r ≤ 2*k) :
    (2*r).choose (k+t) ≤ 3^t*(2*r).choose k := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc
      (2*r).choose (k+(t+1)) = (2*r).choose ((k+t)+1) := by rw [Nat.add_assoc]
      _ ≤ 3*(2*r).choose (k+t) := choose_step_le_three (r := r) (a := k+t) (by omega)
      _ ≤ 3*(3^t*(2*r).choose k) := Nat.mul_le_mul_left 3 ih
      _ = 3^(t+1)*(2*r).choose k := by rw [pow_succ]; ring

lemma near_central_choose {r g : ℕ} (hr : 100 ≤ r)
    (hglo : r ≤ g+25) (hghi : g ≤ r+25) :
    r.centralBinom ≤ 3^25*(2*r).choose g := by
  have hgr : g ≤ 2*r := by omega
  let k := min g (2*r-g)
  have hkr : k ≤ r := by dsimp [k]; omega
  have hkl : r ≤ k+25 := by dsimp [k]; omega
  have hkhalf : r ≤ 2*k := by omega
  have he : (2*r).choose k = (2*r).choose g := by
    dsimp [k]
    by_cases h : g ≤ 2*r-g
    · rw [min_eq_left h]
    · rw [min_eq_right (by omega)]
      exact Nat.choose_symm hgr
  have h := choose_growth_le (r := r) (k := k) (t := r-k) hkhalf
  rw [Nat.add_sub_of_le hkr, he] at h
  apply h.trans
  gcongr
  omega

lemma trace_term_bound {h g w k j : ℕ} (hg : g ≤ h)
    (hw : 2*g ≤ w) (hw' : 2*(h-g) ≤ k-w) (hj : j ≤ min g (h-g)) :
    (g.choose j:ℝ)^2 * ((h-g).choose j:ℝ)^2 /
      ((w.choose (2*j):ℝ) * ((k-w).choose (2*j):ℝ)) ≤
      4*((h:ℝ)+1) / (((j:ℝ)+1)*((min g (h-g)-j:ℕ)+1)) := by
  have hjg : j ≤ g := hj.trans (min_le_left _ _)
  have hjh : j ≤ h-g := hj.trans (min_le_right _ _)
  have hd1 : (0:ℝ) < ((2*g).choose (2*j):ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2*j ≤ 2*g)
  have hd2 : (0:ℝ) < ((2*(h-g)).choose (2*j):ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2*j ≤ 2*(h-g))
  have h1 : ((2*g).choose (2*j):ℝ) ≤ w.choose (2*j) := by
    exact_mod_cast Nat.choose_le_choose (2*j) hw
  have h2 : ((2*(h-g)).choose (2*j):ℝ) ≤ (k-w).choose (2*j) := by
    exact_mod_cast Nat.choose_le_choose (2*j) hw'
  let x := (g.choose j:ℝ)^2 / (2*g).choose (2*j)
  let y := ((h-g).choose j:ℝ)^2 / (2*(h-g)).choose (2*j)
  have hx := binomial_ratio_sq_common hj (min_le_left g (h-g)) hg
  have hy := binomial_ratio_sq_common hj (min_le_right g (h-g)) (Nat.sub_le h g)
  calc
    (g.choose j:ℝ)^2 * ((h-g).choose j:ℝ)^2 /
        ((w.choose (2*j):ℝ) * ((k-w).choose (2*j):ℝ)) ≤
        (g.choose j:ℝ)^2 * ((h-g).choose j:ℝ)^2 /
          (((2*g).choose (2*j):ℝ) * ((2*(h-g)).choose (2*j):ℝ)) := by
      apply div_le_div_of_nonneg_left (by positivity) (mul_pos hd1 hd2)
      exact mul_le_mul h1 h2 hd2.le (by positivity)
    _ = x*y := by dsimp [x,y]; ring
    _ ≤ 4*((h:ℝ)+1) / (((j:ℝ)+1)*((min g (h-g)-j:ℕ)+1)) := by
      change x^2 ≤ _ at hx
      change y^2 ≤ _ at hy
      nlinarith [sq_nonneg (x-y)]

lemma sum_reciprocal_product (m : ℕ) :
    (∑ j ∈ Finset.range (m+1), (1:ℝ)/(((j:ℝ)+1)*((m-j:ℕ)+1))) =
      2/((m:ℝ)+2) * (harmonic (m+1):ℝ) := by
  have hpoint (j : ℕ) (hj : j ∈ Finset.range (m+1)) :
      (1:ℝ)/(((j:ℝ)+1)*((m-j:ℕ)+1)) =
        (1/((j:ℝ)+1)+1/((m-j:ℕ)+1))/((m:ℝ)+2) := by
    have hjm : j ≤ m := by have hh := Finset.mem_range.mp hj; omega
    have he : ((m-j:ℕ):ℝ) = (m:ℝ)-j := Nat.cast_sub hjm
    rw [he]
    have hp : (0:ℝ) < (m:ℝ)-j+1 := by exact_mod_cast (show 0 < m-j+1 by omega)
    field_simp
    <;> ring
  have hrev : (∑ j ∈ Finset.range (m+1), (1:ℝ)/((m-j:ℕ)+1)) =
      ∑ j ∈ Finset.range (m+1), (1:ℝ)/((j:ℝ)+1) := by
    simpa only [Nat.add_sub_cancel] using
      (Finset.sum_range_reflect (fun j : ℕ => (1:ℝ)/((j:ℝ)+1)) (m+1))
  have hhar : (∑ j ∈ Finset.range (m+1), (1:ℝ)/((j:ℝ)+1)) =
      (harmonic (m+1):ℝ) := by
    simp [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  calc
    _ = ∑ j ∈ Finset.range (m+1),
        (1/((j:ℝ)+1)+1/((m-j:ℕ)+1))/((m:ℝ)+2) := Finset.sum_congr rfl hpoint
    _ = ((∑ j ∈ Finset.range (m+1), (1:ℝ)/((j:ℝ)+1)) +
        ∑ j ∈ Finset.range (m+1), (1:ℝ)/((m-j:ℕ)+1))/((m:ℝ)+2) := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ = 2/((m:ℝ)+2) * (harmonic (m+1):ℝ) := by rw [hrev,hhar]; ring

lemma trace_sum_bound {h g w k : ℕ} (hg : g ≤ h)
    (hw : 2*g ≤ w) (hw' : 2*(h-g) ≤ k-w) :
    (∑ j ∈ Finset.range (min g (h-g)+1),
      (g.choose j:ℝ)^2 * ((h-g).choose j:ℝ)^2 /
        ((w.choose (2*j):ℝ) * ((k-w).choose (2*j):ℝ))) ≤
      (8*((h:ℝ)+1)/((min g (h-g):ℕ)+2)) * (harmonic (min g (h-g)+1):ℝ) := by
  calc
    _ ≤ ∑ j ∈ Finset.range (min g (h-g)+1),
        4*((h:ℝ)+1) / (((j:ℝ)+1)*((min g (h-g)-j:ℕ)+1)) := by
      apply Finset.sum_le_sum
      intro j hj
      exact trace_term_bound hg hw hw' (by have hh := Finset.mem_range.mp hj; omega)
    _ = (4*((h:ℝ)+1))*
        (∑ j ∈ Finset.range (min g (h-g)+1),
          (1:ℝ)/(((j:ℝ)+1)*((min g (h-g)-j:ℕ)+1))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by rw [sum_reciprocal_product]; ring

lemma central_prefactor_bound (r : ℕ) :
    central (2*r+50) / (central r)^2 ≤ (4:ℝ)^51 * Real.sqrt ((r:ℝ)+1) := by
  have hU := central_sq_upper (2*r+50)
  have hL := central_sq_lower r
  have hL2 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 16^r) hL 2
  have hscale := mul_le_mul_of_nonneg_left hL2 (by positivity : (0:ℝ) ≤ 16^50)
  have he : (16:ℝ)^(2*r+50) = 16^50*(16^r)^2 := by
    rw [show 2*r+50=r*2+50 by omega, pow_add, pow_mul]
    ring
  rw [he] at hU
  push_cast at hU
  have hpoly : (4*(r:ℝ)+1)^2 ≤ 16*((r:ℝ)+1)*(2*r+51) := by nlinarith
  have hpoly' := mul_le_mul_of_nonneg_right hpoly
    (by positivity : 0 ≤ (16:ℝ)^50*(central r)^4)
  have hs : (central (2*r+50))^2 ≤
      ((4:ℝ)^51)^2*((r:ℝ)+1)*(central r)^4 := by
    apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 2*r+51)).mp
    nlinarith
  apply (div_le_iff₀ (sq_pos_of_pos (central_pos r))).mpr
  apply (sq_le_sq₀ (central_pos _).le (by positivity)).mp
  simpa only [mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ (r:ℝ)+1),
    ← pow_mul] using hs

lemma prefactor_bound {r g w : ℕ} (hr : 100 ≤ r)
    (hglo : r ≤ g+25) (hghi : g ≤ r+25) :
    ((4*r+100).choose w:ℝ) / ((2*r).choose g:ℝ)^2 ≤
      ((3:ℝ)^50*4^51) * Real.sqrt ((r:ℝ)+1) := by
  have hg : g ≤ 2*r := by omega
  have hd : (0:ℝ) < ((2*r).choose g:ℝ) := by exact_mod_cast Nat.choose_pos hg
  have hc : central r ≤ (3:ℝ)^25*((2*r).choose g:ℝ) := by
    unfold central
    exact_mod_cast near_central_choose hr hglo hghi
  have hc2 := pow_le_pow_left₀ (central_pos r).le hc 2
  have hu : ((4*r+100).choose w:ℝ) ≤ central (2*r+50) := by
    have h := Nat.choose_le_centralBinom w (2*r+50)
    rw [show 2*(2*r+50)=4*r+100 by omega] at h
    unfold central
    exact_mod_cast h
  calc
    ((4*r+100).choose w:ℝ) / ((2*r).choose g:ℝ)^2 ≤
        central (2*r+50) / ((2*r).choose g:ℝ)^2 :=
      div_le_div_of_nonneg_right hu (sq_nonneg _)
    _ ≤ (3:ℝ)^50 * (central (2*r+50)/(central r)^2) := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ (sq_pos_of_pos hd) (sq_pos_of_pos (central_pos r))).mpr
      have hh := mul_le_mul_of_nonneg_left hc2 (central_pos (2*r+50)).le
      nlinarith
    _ ≤ (3:ℝ)^50 * ((4:ℝ)^51 * Real.sqrt ((r:ℝ)+1)) :=
      mul_le_mul_of_nonneg_left (central_prefactor_bound r) (by positivity)
    _ = _ := by ring

/-- The exact trace expression arising from two independent local restrictions. -/
def localTrace (r g w : ℕ) : ℝ :=
  ((4*r+100).choose w:ℝ) / ((2*r).choose g:ℝ)^2 *
    ∑ j ∈ Finset.range (min g (2*r-g)+1),
      (g.choose j:ℝ)^2 * ((2*r-g).choose j:ℝ)^2 /
        ((w.choose (2*j):ℝ) * ((4*r+100-w).choose (2*j):ℝ))

def traceConstant : ℝ := 24*((3:ℝ)^50*4^51)

lemma traceConstant_pos : 0 < traceConstant := by unfold traceConstant; positivity

lemma localTrace_nonneg (r g w : ℕ) : 0 ≤ localTrace r g w := by
  unfold localTrace
  positivity

lemma localTrace_bound {r g w : ℕ} (hr : 100 ≤ r)
    (hglo : r ≤ g+25) (hghi : g ≤ r+25)
    (hw : 2*g ≤ w) (hw' : 2*(2*r-g) ≤ 4*r+100-w) :
    localTrace r g w ≤ traceConstant * Real.sqrt ((r:ℝ)+1) *
      (1+Real.log ((r:ℝ)+2)) := by
  have hg : g ≤ 2*r := by omega
  let m := min g (2*r-g)
  have hmr : m ≤ r := by dsimp [m]; omega
  have hml : r ≤ m+25 := by dsimp [m]; omega
  have hfac : 8*(2*(r:ℝ)+1)/((m:ℝ)+2) ≤ 24 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < (m:ℝ)+2)).mpr
    exact_mod_cast (show 8*(2*r+1) ≤ 24*(m+2) by omega)
  have hh0 : (0:ℝ) ≤ (harmonic (m+1):ℝ) := by
    unfold harmonic
    push_cast
    positivity
  have hlog : Real.log ((m+1:ℕ):ℝ) ≤ Real.log ((r:ℝ)+2) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show m+1 ≤ r+2 by omega)
  have hhar : (harmonic (m+1):ℝ) ≤ 1+Real.log ((r:ℝ)+2) :=
    (harmonic_le_one_add_log (m+1)).trans (by linarith)
  have hsum := trace_sum_bound (h := 2*r) hg hw hw'
  have hsum' : (∑ j ∈ Finset.range (min g (2*r-g)+1),
      (g.choose j:ℝ)^2 * ((2*r-g).choose j:ℝ)^2 /
        ((w.choose (2*j):ℝ) * ((4*r+100-w).choose (2*j):ℝ))) ≤
      24*(1+Real.log ((r:ℝ)+2)) := by
    calc
      _ ≤ (8*(2*(r:ℝ)+1)/((m:ℝ)+2)) * (harmonic (m+1):ℝ) := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using hsum
      _ ≤ 24*(harmonic (m+1):ℝ) := mul_le_mul_of_nonneg_right hfac hh0
      _ ≤ _ := mul_le_mul_of_nonneg_left hhar (by norm_num)
  unfold localTrace
  calc
    _ ≤ (((3:ℝ)^50*4^51)*Real.sqrt ((r:ℝ)+1)) *
        (24*(1+Real.log ((r:ℝ)+2))) :=
      mul_le_mul (prefactor_bound hr hglo hghi) hsum' (by positivity) (by positivity)
    _ = _ := by unfold traceConstant; ring

lemma local_parameters_numeric {r b s : ℕ} (hr : 100 ≤ r) (hb : b ≤ 1)
    (hs : s ≤ 100) (hpar : s%2=b) :
    let w := 2*r+50+b
    let g := (w-s)/2
    r ≤ g+25 ∧ g ≤ r+25 ∧ 2*g ≤ w ∧ 2*(2*r-g) ≤ 4*r+100-w := by
  dsimp
  omega

lemma prescribed_trace_bound {r b s : ℕ} (hr : 100 ≤ r) (hb : b ≤ 1)
    (hs : s ≤ 100) (hpar : s%2=b) :
    localTrace r ((2*r+50+b-s)/2) (2*r+50+b) ≤
      traceConstant * Real.sqrt ((r:ℝ)+1) * (1+Real.log ((r:ℝ)+2)) := by
  obtain ⟨h1,h2,h3,h4⟩ := local_parameters_numeric hr hb hs hpar
  exact localTrace_bound hr h1 h2 h3 h4

/-- A uniform upper envelope for the trace divided by the representation dimension. -/
def traceEnvelope (r : ℕ) : ℝ :=
  (2*traceConstant)*(1+Real.log ((r:ℝ)+2))/Real.sqrt ((r:ℝ)+2)

lemma traceEnvelope_nonneg (r : ℕ) : 0 ≤ traceEnvelope r := by
  have hl : 0 ≤ Real.log ((r:ℝ)+2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)])
  unfold traceEnvelope
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) traceConstant_pos.le) (by linarith))
    (Real.sqrt_nonneg _)

lemma trace_div_dimension_le {r b s : ℕ} (hr : 100 ≤ r) (hb : b ≤ 1)
    (hs : s ≤ 100) (hpar : s%2=b) :
    localTrace r ((2*r+50+b-s)/2) (2*r+50+b) / (2*r+50-b:ℕ) ≤ traceEnvelope r := by
  have hD : (r:ℝ)+1 ≤ ((2*r+50-b:ℕ):ℝ) := by
    exact_mod_cast (show r+1 ≤ 2*r+50-b by omega)
  have hDpos : (0:ℝ) < ((2*r+50-b:ℕ):ℝ) := by linarith
  have hs1 := Real.sq_sqrt (by positivity : (0:ℝ) ≤ (r:ℝ)+1)
  have hs2 := Real.sq_sqrt (by positivity : (0:ℝ) ≤ (r:ℝ)+2)
  have hratio : Real.sqrt ((r:ℝ)+1)/((2*r+50-b:ℕ):ℝ) ≤ 2/Real.sqrt ((r:ℝ)+2) := by
    apply (div_le_div_iff₀ hDpos (Real.sqrt_pos.mpr (by positivity))).mpr
    nlinarith [sq_nonneg (Real.sqrt ((r:ℝ)+1)-Real.sqrt ((r:ℝ)+2))]
  have hlog : 0 ≤ Real.log ((r:ℝ)+2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)])
  have hfactor : 0 ≤ traceConstant*(1+Real.log ((r:ℝ)+2)) :=
    mul_nonneg traceConstant_pos.le (by linarith)
  calc
    _ ≤ (traceConstant*Real.sqrt ((r:ℝ)+1)*(1+Real.log ((r:ℝ)+2))) /
        ((2*r+50-b:ℕ):ℝ) :=
      div_le_div_of_nonneg_right (prescribed_trace_bound hr hb hs hpar) hDpos.le
    _ = (traceConstant*(1+Real.log ((r:ℝ)+2))) *
        (Real.sqrt ((r:ℝ)+1)/((2*r+50-b:ℕ):ℝ)) := by ring
    _ ≤ (traceConstant*(1+Real.log ((r:ℝ)+2))) * (2/Real.sqrt ((r:ℝ)+2)) :=
      mul_le_mul_of_nonneg_left hratio hfactor
    _ = traceEnvelope r := by unfold traceEnvelope; ring

lemma traceEnvelope_tendsto : Filter.Tendsto traceEnvelope Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ => 1/Real.sqrt x) Filter.atTop (nhds 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hlog := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  have h : Filter.Tendsto (fun x : ℝ => (1+Real.log x)/Real.sqrt x) Filter.atTop (nhds 0) := by
    convert h1.add hlog using 1
    · funext x
      simp only [add_div, Real.sqrt_eq_rpow]
    · norm_num
  have hN : Filter.Tendsto (fun r : ℕ => (r:ℝ)+2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hh := (h.comp hN).const_mul (2*traceConstant)
  have hh' : Filter.Tendsto (fun r : ℕ => (2*traceConstant)*
      ((1+Real.log ((r:ℝ)+2))/Real.sqrt ((r:ℝ)+2))) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using hh
  convert hh' using 1
  funext r
  unfold traceEnvelope
  ring

/-- The trace-to-dimension ratio tends uniformly to zero over both parities and all
one hundred terminal bits. The threshold contains no local-cut data. -/
theorem exists_uniform_trace_threshold {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, 100 ≤ R ∧ ∀ r : ℕ, R ≤ r → ∀ b s : ℕ,
      b ≤ 1 → s ≤ 100 → s%2=b →
      localTrace r ((2*r+50+b-s)/2) (2*r+50+b) / (2*r+50-b:ℕ) < ε := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (traceEnvelope_tendsto.eventually_lt_const hε)
  refine ⟨max 100 N, le_max_left _ _, ?_⟩
  intro r hr b s hb hs hpar
  have hr100 : 100 ≤ r := (le_max_left _ _).trans hr
  have hrN : N ≤ r := (le_max_right _ _).trans hr
  exact (trace_div_dimension_le hr100 hb hs hpar).trans_lt (hN r hrN)

#print axioms exists_uniform_trace_threshold

#print axioms prescribed_trace_bound

#print axioms prefactor_bound

#print axioms trace_sum_bound

#print axioms binomial_ratio_sq_bound
#print axioms near_central_choose

#print axioms central_sq_upper
#print axioms central_sq_lower
#print axioms central_ratio_identity
end PSDHighGirth.LocalBinomialBounds
