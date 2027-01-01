import PSDHighGirth.ParameterBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

noncomputable section
namespace PSDHighGirth.Parameters
open scoped Topology

lemma coreOrder_mono (n : ℕ) : Monotone (coreOrder n) := by
  intro g h hgh
  unfold coreOrder selectorLength selectorSpacing
  gcongr

lemma coreOrder_four_gt {n : ℕ} (hn : 4 ≤ n) : 16 < coreOrder n 4 := by
  have hsub : n-2+2=n := Nat.sub_add_cancel (by omega)
  norm_num [coreOrder, selectorLength, selectorSpacing]
  nlinarith

lemma exists_admissible_girth {n : ℕ} (hn : 4 ≤ n) {b : ℝ} (hb : 0 < b) :
    ∃ g : ℕ, 4 ≤ g ∧ (coreOrder n g:ℝ) ≤ (2:ℝ)^(b*(g:ℝ)) := by
  have hp : 1 < (2:ℝ)^b := Real.one_lt_rpow (by norm_num) hb
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 hp
  have hlim : Filter.Tendsto (fun g : ℕ => (n:ℝ)^2*(g:ℝ)/2/((2:ℝ)^b)^g)
      Filter.atTop (nhds 0) := by
    convert ht.const_mul ((n:ℝ)^2/2) using 1
    · funext g; simp only [pow_one]; ring
    · simp
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.mp (hlim.eventually_lt_const (by norm_num : (0:ℝ)<1))
  let g := max 4 K
  have hg : 4 ≤ g := le_max_left _ _
  have hc : (coreOrder n g:ℝ) ≤ (n:ℝ)^2*(g:ℝ)/2 := by
    have h := core_upper hn hg
    have hh : 2*(coreOrder n g:ℝ) ≤ (n:ℝ)^2*(g:ℝ) := by exact_mod_cast h
    linarith
  refine ⟨g,hg,hc.trans ?_⟩
  have hsmall := hK g (le_max_right _ _)
  have hpos : (0:ℝ) < ((2:ℝ)^b)^g := by positivity
  have hh := (div_lt_one hpos).mp hsmall
  simpa only [Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] using hh.le

/-- The least admissible girth balances the core against the diluted reservoir scale. -/
theorem exists_balancing_girth {n : ℕ} (hn : 4 ≤ n) {b : ℝ}
    (hb : 0 < b) (hb1 : b ≤ 1) :
    ∃ g : ℕ, 4 ≤ g ∧ (coreOrder n g:ℝ) ≤ (2:ℝ)^(b*(g:ℝ)) ∧
      (2:ℝ)^(b*(g:ℝ)) < 2*(coreOrder n g:ℝ) := by
  classical
  let h := exists_admissible_girth hn hb
  let g := Nat.find h
  have hspec : 4 ≤ g ∧ (coreOrder n g:ℝ) ≤ (2:ℝ)^(b*(g:ℝ)) := Nat.find_spec h
  have hg5 : 5 ≤ g := by
    by_contra hh
    have hg4 : g=4 := by omega
    have hpow : (2:ℝ)^(b*(4:ℝ)) ≤ (2:ℝ)^(4:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    norm_num at hpow
    have hc : (16:ℝ) < coreOrder n 4 := by exact_mod_cast coreOrder_four_gt hn
    rw [hg4] at hspec
    norm_num at hspec
    linarith
  have hprev : (2:ℝ)^(b*((g-1:ℕ):ℝ)) < (coreOrder n (g-1):ℝ) := by
    have hnot := Nat.find_min h (show g-1 < g by omega)
    have hge : 4 ≤ g-1 := by omega
    exact lt_of_not_ge (fun hh => hnot ⟨hge,hh⟩)
  have hbpow : (2:ℝ)^b ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hb1
  have hcmono : (coreOrder n (g-1):ℝ) ≤ coreOrder n g := by
    exact_mod_cast coreOrder_mono n (Nat.sub_le g 1)
  refine ⟨g,hspec.1,hspec.2,?_⟩
  calc
    (2:ℝ)^(b*(g:ℝ)) = (2:ℝ)^b * (2:ℝ)^(b*((g-1:ℕ):ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 1
      rw [Nat.cast_sub (by omega : 1 ≤ g)]
      push_cast
      ring
    _ < (2:ℝ)^b * (coreOrder n (g-1):ℝ) :=
      mul_lt_mul_of_pos_left hprev (by positivity)
    _ ≤ 2*(coreOrder n g:ℝ) := mul_le_mul hbpow hcmono (by positivity) (by norm_num)

def completedOrder (n g : ℕ) : ℕ := coreOrder n g + 2^g

lemma completedOrder_pos (n g : ℕ) : 0 < completedOrder n g := by
  unfold completedOrder
  positivity

lemma balancing_order_bounds {n g : ℕ} {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hbal : (coreOrder n g:ℝ) ≤ (2:ℝ)^(b*(g:ℝ))) :
    2^g ≤ completedOrder n g ∧ completedOrder n g ≤ 2^(g+1) ∧
      (coreOrder n g:ℝ) ≤ (completedOrder n g:ℝ)^b := by
  have he : (2:ℝ)^(b*(g:ℝ)) ≤ (2:ℝ)^(g:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [(Nat.cast_nonneg g : (0:ℝ) ≤ g)])
  have hc : coreOrder n g ≤ 2^g := by
    have hh := hbal.trans he
    rw [Real.rpow_natCast] at hh
    exact_mod_cast hh
  have hlo : 2^g ≤ completedOrder n g := by unfold completedOrder; omega
  refine ⟨hlo, completed_order_le hc, hbal.trans ?_⟩
  calc
    (2:ℝ)^(b*(g:ℝ)) = ((2:ℝ)^g)^b := by
      rw [mul_comm b, Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
    _ ≤ (completedOrder n g:ℝ)^b :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlo) hb.le

lemma completedOrder_ge_source (n g : ℕ) : n ≤ completedOrder n g := by
  have h : n*1 ≤ n*selectorLength n g := Nat.mul_le_mul_left n (by
    unfold selectorLength
    omega)
  calc
    n ≤ coreOrder n g := by simpa only [Nat.mul_one, coreOrder] using h
    _ ≤ completedOrder n g := Nat.le_add_right _ _

lemma completedOrder_log_bounds {n g : ℕ} {b : ℝ} (hg : 4 ≤ g)
    (hb : 0 < b) (hb1 : b ≤ 1)
    (hbal : (coreOrder n g:ℝ) ≤ (2:ℝ)^(b*(g:ℝ))) :
    0 < Real.log (completedOrder n g) ∧
      (g:ℝ) ≤ Real.log (completedOrder n g)/Real.log 2 ∧
      Real.log (completedOrder n g)/Real.log 2-1 ≤ (g:ℝ) := by
  obtain ⟨hlo,hhi,_⟩ := balancing_order_bounds hb hb1 hbal
  have hlR : (2:ℝ)^g ≤ completedOrder n g := by exact_mod_cast hlo
  have hhR : (completedOrder n g:ℝ) ≤ (2:ℝ)^(g+1) := by exact_mod_cast hhi
  have h2 : (2:ℝ) ≤ completedOrder n g := by
    apply le_trans _ hlR
    calc
      (2:ℝ) = (2:ℝ)^1 := by norm_num
      _ ≤ (2:ℝ)^g := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpos := Real.log_pos (show (1:ℝ) < completedOrder n g by linarith)
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hl := Real.log_le_log (by positivity : (0:ℝ) < (2:ℝ)^g) hlR
  have hh := Real.log_le_log (by linarith : (0:ℝ) < completedOrder n g) hhR
  rw [Real.log_pow] at hl hh
  push_cast at hh
  refine ⟨hpos, (le_div_iff₀ hlog2).mpr hl, ?_⟩
  have hdiv : Real.log (completedOrder n g)/Real.log 2 ≤ (g:ℝ)+1 :=
    (div_le_iff₀ hlog2).mpr hh
  linarith

lemma balanced_power_bound {n g : ℕ} {b : ℝ} (hn : 4 ≤ n) (hg : 4 ≤ g)
    (hb : 0 < b) (hb1 : b ≤ 1)
    (hbal : (coreOrder n g:ℝ) ≤ (2:ℝ)^(b*(g:ℝ)))
    (hbal' : (2:ℝ)^(b*(g:ℝ)) < 2*(coreOrder n g:ℝ)) :
    (completedOrder n g:ℝ)^b < 2*(n:ℝ)^2*(g:ℝ) := by
  have hhi := (balancing_order_bounds hb hb1 hbal).2.1
  have hpow : (2:ℝ)^b ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hb1
  have hu : 2*(coreOrder n g:ℝ) ≤ (n:ℝ)^2*(g:ℝ) := by
    exact_mod_cast core_upper hn hg
  calc
    (completedOrder n g:ℝ)^b ≤ ((2:ℝ)^(g+1))^b :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hhi) hb.le
    _ = (2:ℝ)^b * (2:ℝ)^(b*(g:ℝ)) := by
      rw [← Real.rpow_natCast (2:ℝ) (g+1), ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 1
      push_cast
      ring
    _ ≤ 2*(2:ℝ)^(b*(g:ℝ)) := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ < 4*(coreOrder n g:ℝ) := by linarith
    _ ≤ 2*(n:ℝ)^2*(g:ℝ) := by nlinarith

lemma approximation_budget {n g : ℕ} {a b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hba : b ≤ a) (hbal : (coreOrder n g:ℝ) ≤ (2:ℝ)^(b*(g:ℝ))) :
    (completedOrder n g:ℝ)^(-a) * (coreOrder n g:ℝ) ≤ 1 := by
  have hN : (1:ℝ) ≤ completedOrder n g := by exact_mod_cast completedOrder_pos n g
  have hc := (balancing_order_bounds hb hb1 hbal).2.2
  have hba' := Real.rpow_le_rpow_of_exponent_le hN hba
  have hpos : (0:ℝ) < (completedOrder n g:ℝ)^a := by positivity
  rw [Real.rpow_neg (by positivity : (0:ℝ) ≤ completedOrder n g), mul_comm,
    ← div_eq_mul_inv]
  exact (div_le_one hpos).mpr (hc.trans hba')

lemma source_exponent_bound {n g : ℕ} {b : ℝ} (hn : 4 ≤ n) (hg : 4 ≤ g)
    (hb : 0 < b) (hb1 : b ≤ 1)
    (hbal : (coreOrder n g:ℝ) ≤ (2:ℝ)^(b*(g:ℝ)))
    (hbal' : (2:ℝ)^(b*(g:ℝ)) < 2*(coreOrder n g:ℝ)) :
    Real.sqrt (Real.log 2/2) * (completedOrder n g:ℝ)^(b/2) /
      Real.sqrt (Real.log (completedOrder n g)) ≤ (n:ℝ) := by
  obtain ⟨hlog,hglog,_⟩ := completedOrder_log_bounds hg hb hb1 hbal
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hp := balanced_power_bound hn hg hb hb1 hbal hbal'
  have hglog' := (le_div_iff₀ hlog2).mp hglog
  have hm := mul_le_mul_of_nonneg_left hglog' (by positivity : (0:ℝ) ≤ 2*(n:ℝ)^2)
  have hp' := mul_lt_mul_of_pos_right hp hlog2
  have hcross : (completedOrder n g:ℝ)^b * Real.log 2 ≤
      2*(n:ℝ)^2*Real.log (completedOrder n g) := by nlinarith
  have hpow : ((completedOrder n g:ℝ)^(b/2))^2 = (completedOrder n g:ℝ)^b := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity : (0:ℝ) ≤ completedOrder n g)]
    congr 1
    norm_num
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [div_pow, mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ Real.log 2/2),
    Real.sq_sqrt hlog.le, hpow]
  apply (div_le_iff₀ hlog).mpr
  nlinarith

/-- For every requested precision exponent and every lower size threshold, an even
source size admits the balanced family-A parameters, with an explicit exponent loss. -/
theorem exists_family_A_parameters {a : ℝ} (ha : 0 < a) (M : ℕ) :
    ∃ n g : ℕ, Even n ∧ M ≤ n ∧ 4 ≤ n ∧ 4 ≤ g ∧
      (coreOrder n g:ℝ) ≤ (2:ℝ)^(min a 1*(g:ℝ)) ∧
      (2:ℝ)^(min a 1*(g:ℝ)) < 2*(coreOrder n g:ℝ) ∧
      2^g ≤ completedOrder n g ∧ completedOrder n g ≤ 2^(g+1) ∧
      (completedOrder n g:ℝ)^(-a)*(coreOrder n g:ℝ) ≤ 1 ∧
      Real.log (completedOrder n g)/Real.log 2-1 ≤ (g:ℝ) ∧
      Real.sqrt (Real.log 2/2)*(completedOrder n g:ℝ)^(min a 1/2) /
        Real.sqrt (Real.log (completedOrder n g)) ≤ (n:ℝ) := by
  let n := 2*(max M 4)
  have hn : 4 ≤ n := by dsimp [n]; omega
  have hb : 0 < min a 1 := lt_min ha (by norm_num)
  have hb1 : min a 1 ≤ 1 := min_le_right _ _
  obtain ⟨g,hg,hbal,hbal'⟩ := exists_balancing_girth hn hb hb1
  obtain ⟨hlo,hhi,_⟩ := balancing_order_bounds hb hb1 hbal
  refine ⟨n,g,⟨max M 4, by dsimp [n]; omega⟩,?_,hn,hg,hbal,hbal',hlo,hhi,?_,?_,?_⟩
  · dsimp [n]; omega
  · exact approximation_budget hb hb1 (min_le_left _ _) hbal
  · exact (completedOrder_log_bounds hg hb hb1 hbal).2.2
  · exact source_exponent_bound hn hg hb hb1 hbal hbal'

#print axioms exists_family_A_parameters

#print axioms exists_balancing_girth
#print axioms balancing_order_bounds
end PSDHighGirth.Parameters
