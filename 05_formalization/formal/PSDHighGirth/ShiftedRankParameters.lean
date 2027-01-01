import PSDHighGirth.LocalAveraging
import PSDHighGirth.MatchingRealization
import PSDHighGirth.ApproximationObstruction
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace PSDHighGirth.ShiftedRankParameters
set_option backward.isDefEq.respectTransparency false
open LocalChannels ProductSquareSmoothing ProductCubeSmoothing
  QuantifiedSquareApproximation CellMatchings
open scoped BigOperators

noncomputable def sourceScale : ℝ :=
  (Fintype.card (Bits 99) : ℝ)*(smoothingWeight 99)^2*(2 : ℝ)^(Fintype.card (Bits 99)-1)
lemma sourceScale_pos : 0 < sourceScale := by
  have hL := alphabetSize_pos 99
  have hw : 0 < smoothingWeight 99 := by unfold smoothingWeight; positivity
  have hc : (0 : ℝ)<Fintype.card (Bits 99) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Bits 99))
  unfold sourceScale
  exact mul_pos (mul_pos hc (sq_pos_of_pos hw)) (pow_pos (by norm_num) _)
noncomputable def sourceTheta : ℝ := sourceScale⁻¹
lemma sourceTheta_pos : 0 < sourceTheta := inv_pos.mpr sourceScale_pos
lemma source_parameter : (Fintype.card (Bits 99) : ℝ)*(smoothingWeight 99)^2*
    (2 : ℝ)^(Fintype.card (Bits 99)-1)*sourceTheta ≤ 1 := by
  change sourceScale*sourceScale⁻¹≤1
  rw [mul_inv_cancel₀ (ne_of_gt sourceScale_pos)]
noncomputable def sourceRadius : ℕ := channelRadius sourceTheta sourceTheta_pos
noncomputable def sourceCellSize : ℕ := 4*sourceRadius+100
noncomputable def sourceChannel (b : Bool) : Channel (Bits 99) sourceTheta :=
  concreteChannel sourceTheta sourceTheta_pos b
lemma sourceRadius_ge : 100 ≤ sourceRadius := channelRadius_ge sourceTheta sourceTheta_pos
lemma sourceCellSize_pos : 0 < sourceCellSize := by unfold sourceCellSize; omega
lemma sourceCellSize_even : Even sourceCellSize := ⟨2*sourceRadius+50,by unfold sourceCellSize; ring⟩

def cellHalf (k n : ℕ) : ℕ := n/(2*k)
def cellCount (k n : ℕ) : ℕ := 2*cellHalf k n
def remainderPairs (k n : ℕ) : ℕ := (n%(2*k))/2
lemma layout_size (k n : ℕ) (hn : Even n) : n=k*cellCount k n+2*remainderPairs k n := by
  have he : Even (2*k) := ⟨k,by ring⟩
  have hm : 2*((n%(2*k))/2)=n%(2*k) := Nat.two_mul_div_two_of_even (hn.mod_even he)
  unfold cellCount cellHalf remainderPairs
  rw [hm]
  calc
    n = n%(2*k)+(2*k)*(n/(2*k)) := (Nat.mod_add_div n (2*k)).symm
    _ = _ := by ring
lemma layout_upper (k n : ℕ) (hk : 0<k) : n<k*(cellCount k n+2) := by
  have hr : n%(2*k)<2*k := Nat.mod_lt n (by omega)
  unfold cellCount cellHalf
  calc
    n = n%(2*k)+(2*k)*(n/(2*k)) := (Nat.mod_add_div n (2*k)).symm
    _ < (2*k)+(2*k)*(n/(2*k)) := Nat.add_lt_add_right hr _
    _ = _ := by ring
def cellThreshold (k : ℕ) : ℕ := max 1000 (12*(k+1)+2)
def vertexThreshold (k : ℕ) : ℕ := (2*k)*cellThreshold k
lemma cellCount_large (k n : ℕ) (hk : 0<k) (hn : vertexThreshold k≤n) :
    1000≤cellCount k n ∧ 12*(k+1)+2≤cellCount k n := by
  have hd : cellThreshold k≤cellHalf k n := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<2*k)).mpr
    simpa only [vertexThreshold,Nat.mul_comm] using hn
  have h1 := le_max_left 1000 (12*(k+1)+2)
  have h2 := le_max_right 1000 (12*(k+1)+2)
  unfold cellThreshold at hd
  unfold cellCount
  omega
lemma layout_B_bound (k n : ℕ) (hk : 0<k) :
    (n : ℝ)+1 ≤ (k+1 : ℕ)*(cellCount k n+2 : ℕ) := by
  have hu := layout_upper k n hk
  have hn : n+1≤(k+1)*(cellCount k n+2) := by
    have he : (k+1)*(cellCount k n+2)=k*(cellCount k n+2)+(cellCount k n+2) := by ring
    rw [he]
    omega
  exact_mod_cast hn
lemma exponent_bound (k n : ℕ) (hk : 0<k) (ht : 2≤cellCount k n) :
    (1/(2*(k : ℝ)))*(n : ℝ) ≤ (cellCount k n : ℝ) := by
  have hu := layout_upper k n hk
  have hn : n ≤ 2*k*cellCount k n := by
    have hmul : k*(cellCount k n+2) ≤ k*(2*cellCount k n) :=
      Nat.mul_le_mul_left k (by omega)
    nlinarith
  have hnr : (n : ℝ) ≤ (2*(k : ℝ))*(cellCount k n : ℝ) := by exact_mod_cast hn
  have hkR : (0 : ℝ)<k := by exact_mod_cast hk
  have h : (n : ℝ)/(2*(k : ℝ))≤(cellCount k n : ℝ) :=
    (div_le_iff₀ (by positivity : (0 : ℝ)<2*(k : ℝ))).mpr (by simpa only [mul_comm] using hnr)
  simpa only [div_eq_mul_inv,one_mul,mul_comm] using h
lemma sourceVertex_card (n : ℕ) (hn : Even n) :
    Fintype.card (SourceVertex (Fin (cellCount sourceCellSize n)) 100 (2*sourceRadius)
      (remainderPairs sourceCellSize n))=n := by
  calc
    _ = sourceCellSize*cellCount sourceCellSize n+2*remainderPairs sourceCellSize n := by
      simp only [SourceVertex,CellVertex,Fintype.card_sum,Fintype.card_prod,
        Fintype.card_fin,Fintype.card_bool,sourceCellSize]
      ring
    _ = n := (layout_size sourceCellSize n hn).symm
noncomputable def sourceLayoutEquiv (n : ℕ) (hn : Even n) :
    SourceVertex (Fin (cellCount sourceCellSize n)) 100 (2*sourceRadius)
      (remainderPairs sourceCellSize n) ≃ Fin n :=
  (Fintype.equivFin _).trans (finCongr (sourceVertex_card n hn))
noncomputable def sourceExponent : ℝ := 1/(2*(sourceCellSize : ℝ))
lemma sourceExponent_pos : 0<sourceExponent := by
  have hk : (0 : ℝ)<sourceCellSize := by exact_mod_cast sourceCellSize_pos
  unfold sourceExponent
  positivity
lemma exponential_count_bound (n : ℕ) (hn : vertexThreshold sourceCellSize≤n) :
    (2 : ℝ)^(sourceExponent*(n : ℝ)) ≤ (2 : ℝ)^(cellCount sourceCellSize n) := by
  have ht := (cellCount_large sourceCellSize n sourceCellSize_pos hn).1
  have he := exponent_bound sourceCellSize n sourceCellSize_pos (by omega)
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ)≤2) he
  simpa only [sourceExponent,Real.rpow_natCast] using h
end PSDHighGirth.ShiftedRankParameters
