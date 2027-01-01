import PSDHighGirth.ShiftedRankParameters
import PSDHighGirth.ConcreteMatchingBridge
import PSDHighGirth.SequenceApproximation
import PSDHighGirth.ShiftedNormalization

namespace PSDHighGirth.ShiftedRankSource
open ShiftedRankParameters ShiftedMatching ConcreteMatchingBridge
  ProductSquareSmoothing ApproximationObstruction OAI.PerfectMatchingPSD BlockFourier
open scoped BigOperators
set_option backward.isDefEq.respectTransparency false

/-- Every small factorization of the actual positively shifted matching matrix
contradicts the internally constructed parity functional. -/
theorem no_small_factors {n s : ℕ} (hn : Even n)
    (hlarge : vertexThreshold sourceCellSize≤n)
    (hs : s≤2^(cellCount sourceCellSize n)) :
    ¬ HasPSDFactors (shiftedSlack (n := n) (1/2 : ℝ)) s := by
  classical
  intro hf
  let l := cellHalf sourceCellSize n
  let q := remainderPairs sourceCellSize n
  have hcells := cellCount_large sourceCellSize n sourceCellSize_pos hlarge
  have hl1000 : 1000≤2*l := hcells.1
  have hlt : 12*(sourceCellSize+1)+2≤2*l := hcells.2
  have hl : 0<l := by omega
  let e : Vertices sourceTheta sourceTheta_pos l q ≃ Fin n := sourceLayoutEquiv n hn
  obtain ⟨A,B,hA,hB,hab,hrow,hcol⟩ := shifted_factors_normalized hn (by norm_num : (1/2 : ℝ)≤1) hf
  let C := channels sourceTheta sourceTheta_pos l
  let F : Inputs (channelList C) → Matrix (Fin s) (Fin s) ℝ :=
    fun x => A (rowCut sourceTheta sourceTheta_pos hl e x)
  let W : Parameters (channelList C) → Matrix (Fin s) (Fin s) ℝ :=
    fun m => B (columnMatching sourceTheta sourceTheta_pos e m)
  have hF : ∀ x, (F x).PosSemidef := fun x => hA _
  have hW : ∀ m, (W m).PosSemidef := fun m => hB _
  have htraceF : ∀ x, Matrix.trace (F x)≤(n : ℝ)+1 := fun x => hrow _
  have htraceW : ∀ m, Matrix.trace (W m)≤(Fintype.card (Fin s) : ℝ) := by
    simpa only [Fintype.card_fin] using (fun m => hcol (columnMatching sourceTheta sourceTheta_pos e m))
  have hs' : s≤2^(2*l) := hs
  have hr : (Fintype.card (Fin s) : ℝ)≤(2 : ℝ)^(2*l) := by
    simp only [Fintype.card_fin]
    exact_mod_cast hs'
  have hfull : ∀ m y, Matrix.trace
      (productAverage (channelList C) F m ((sequencePoints C).symm y)*W m)≤(n : ℝ)+1 := by
    intro m y
    have h := pairing_le_vertices sourceTheta sourceTheta_pos hl e A B hab m
      ((sequencePoints C).symm y)
    exact h.trans (by linarith)
  obtain ⟨m,g,hdegree,herror⟩ := exists_sequence_pairing_approximation sourceTheta_pos.le
    source_parameter C F W hF hW ((n : ℝ)+1) (by positivity) htraceF htraceW hr hfull
  have he (y : Cube (2*l) 99) : Matrix.trace
      (productAverage (channelList C) F m ((sequencePoints C).symm y)*W m)=
        ParitySystem.shiftedDisagreements l (1/2) y :=
    pairing_exact sourceTheta sourceTheta_pos hl e A B hab m y
  apply parity_obstruction l sourceCellSize hl1000 hlt ((n : ℝ)+1) (by positivity)
    (layout_B_bound sourceCellSize n sourceCellSize_pos) g hdegree
  simpa only [he] using herror

theorem shifted_rank_gt_power {n : ℕ} (hn : Even n)
    (hlarge : vertexThreshold sourceCellSize≤n) :
    2^(cellCount sourceCellSize n)<shiftedPsdRank n (1/2) := by
  by_contra! h
  exact no_small_factors hn hlarge h (shiftedPsdRank_attained n (by norm_num))

theorem exponential_shifted_rank {n : ℕ} (hn : Even n)
    (hlarge : vertexThreshold sourceCellSize≤n) :
    (2 : ℝ)^(sourceExponent*(n : ℝ)) ≤ (shiftedPsdRank n (1/2) : ℝ) := by
  apply (exponential_count_bound n hlarge).trans
  have h := (shifted_rank_gt_power hn hlarge).le
  exact_mod_cast h

/-- The fixed positive shift exponential source theorem, with all channels,
expanders, Fourier square representations and separating functionals built
inside the proof. -/
theorem fixed_half_exponential :
    ∃ β : ℝ, 0<β ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀≤n → Even n →
      (2 : ℝ)^(β*(n : ℝ)) ≤ (shiftedPsdRank n (1/2) : ℝ) :=
  ⟨sourceExponent,sourceExponent_pos,vertexThreshold sourceCellSize,
    fun _ hlarge hn => exponential_shifted_rank hn hlarge⟩

#print axioms fixed_half_exponential
end PSDHighGirth.ShiftedRankSource
