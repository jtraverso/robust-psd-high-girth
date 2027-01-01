import PSDHighGirth.Expanders.BadCutCount

noncomputable section
set_option maxRecDepth 4000
namespace PSDHighGirth.Expanders
open scoped BigOperators
variable {l : ℕ}

def badCutsOfSize (l w : ℕ) : Finset (Permutations l) := by
  classical
  exact ((Finset.univ : Finset (Vertices l)).powersetCard w).biUnion badCut

lemma badCutsOfSize_density_le {w : ℕ} (hw : 0 < w) (hwl : w ≤ l) :
    density (badCutsOfSize l w) ≤ (1/4:ℝ)^w := by
  classical
  have hc : ((Finset.univ : Finset (Vertices l)).powersetCard w).card =
      (2*l).choose w := by
    simp [Vertices, Nat.mul_comm]
  calc
    density (badCutsOfSize l w) ≤
        ∑ W ∈ (Finset.univ : Finset (Vertices l)).powersetCard w, density (badCut W) :=
      density_biUnion_le _ _
    _ ≤ ∑ _W ∈ (Finset.univ : Finset (Vertices l)).powersetCard w,
        (600:ℝ)^w * (2*(w:ℝ)/(3*l))^(32*w) := by
      apply Finset.sum_le_sum
      intro W hW
      have hcard := (Finset.mem_powersetCard.mp hW).2
      have h := badCut_density_bound W (by omega) (by omega)
      simpa only [hcard] using h
    _ = ((2*l).choose w:ℝ) * (600:ℝ)^w * (2*(w:ℝ)/(3*l))^(32*w) := by
      simp only [Finset.sum_const, nsmul_eq_mul, hc]
      ring
    _ ≤ (1/4:ℝ)^w := cut_union_bound_numeric hw hwl

def allBadCuts (l : ℕ) : Finset (Permutations l) := by
  classical
  exact (Finset.range l).biUnion (fun w => badCutsOfSize l (w+1))

lemma allBadCuts_density_lt_one (l : ℕ) : density (allBadCuts l) < 1 := by
  classical
  calc
    density (allBadCuts l) ≤ ∑ w ∈ Finset.range l, density (badCutsOfSize l (w+1)) :=
      density_biUnion_le _ _
    _ ≤ ∑ w ∈ Finset.range l, (1/4:ℝ)^(w+1) := by
      apply Finset.sum_le_sum
      intro w hw
      exact badCutsOfSize_density_le (by omega) (by have h := Finset.mem_range.mp hw; omega)
    _ < 1 := geometric_quarter_sum l

/-- One hundred permutations produce a bipartite degree-100 multigraph whose every cut
has at least as many edges as the smaller vertex side. No expansion input is assumed. -/
theorem exists_expanding_permutations (l : ℕ) :
    ∃ π : Permutations l, CutParity.Expands leftEndpoint (rightEndpoint π) := by
  classical
  obtain ⟨π,hπ⟩ := exists_not_mem_of_density_lt_one (allBadCuts l) (allBadCuts_density_lt_one l)
  have hsmall : ∀ S : Finset (Vertices l), S.card ≤ l → S.card ≤ (cut100 π S).card := by
    intro S hs
    by_cases hz : S.card = 0
    · rw [hz]; exact Nat.zero_le _
    · by_contra hfail
      apply hπ
      have hbad : π ∈ badCut S := (mem_badCut S π).mpr (Nat.lt_of_not_ge hfail)
      unfold allBadCuts
      apply Finset.mem_biUnion.mpr
      refine ⟨S.card-1, Finset.mem_range.mpr (by omega), ?_⟩
      unfold badCutsOfSize
      apply Finset.mem_biUnion.mpr
      refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩, hbad⟩
  refine ⟨π, ?_⟩
  intro S
  have hv : Fintype.card (Vertices l) = 2*l := by simp [Vertices, Nat.mul_comm]
  by_cases hs : S.card ≤ l
  · exact (min_le_left _ _).trans (hsmall S hs)
  · have hcompl : Sᶜ.card ≤ l := by
      rw [Finset.card_compl, hv]
      omega
    have hh := hsmall Sᶜ hcompl
    simp only [Finset.card_compl, cut100, CutParity.cut_compl] at hh
    exact (min_le_right _ _).trans hh

#print axioms exists_expanding_permutations

end PSDHighGirth.Expanders
