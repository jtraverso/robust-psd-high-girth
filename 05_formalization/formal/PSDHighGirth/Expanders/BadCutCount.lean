import PSDHighGirth.Expanders.BipartiteCuts

noncomputable section
namespace PSDHighGirth.Expanders
open scoped BigOperators
variable {l : ℕ}

/-- Permutation systems whose cut is smaller than its specified side. -/
def badCut (W : Finset (Vertices l)) : Finset (Permutations l) := by
  classical
  exact Finset.univ.filter (fun π => (cut100 π W).card < W.card)

@[simp] lemma mem_badCut (W : Finset (Vertices l)) (π : Permutations l) :
    π ∈ badCut W ↔ (cut100 π W).card < W.card := by classical exact by simp [badCut]

/-- A finite family of requirements that the image of each source position lies in B. -/
def constraintEvent (T : Finset (Edges l)) (B : Finset (Fin l)) : Finset (Permutations l) := by
  classical
  exact Finset.univ.filter (fun π => ∀ e ∈ T, π e.1 e.2 ∈ B)

@[simp] lemma mem_constraintEvent (T : Finset (Edges l)) (B : Finset (Fin l))
    (π : Permutations l) : π ∈ constraintEvent T B ↔ ∀ e ∈ T, π e.1 e.2 ∈ B := by
  classical
  simp [constraintEvent]

lemma constraintEvent_density_le (T : Finset (Edges l)) (B : Finset (Fin l)) :
    density (constraintEvent T B) ≤ ((B.card:ℝ)/l)^T.card := by
  classical
  rw [constraintEvent, density_filter_eq]
  simpa using constraints_fraction_le T B

lemma exceptional_event_density_bound (W : Finset (Vertices l)) (hw : 0 < W.card)
    (hwl : W.card ≤ l) (hbal : W.card ≤ 3*(leftSide W).card)
    (hbalB : 3*(rightSide W).card ≤ 2*W.card)
    (E : Finset (Edges l)) (hE : E ∈ exceptionPatterns (sourcePositions (leftSide W)) W.card) :
    density (constraintEvent (sourcePositions (leftSide W) \ E) (rightSide W)) ≤
      (2*(W.card:ℝ)/(3*l))^(32*W.card) := by
  have hl : (0:ℝ) < l := by exact_mod_cast (lt_of_lt_of_le hw hwl)
  have hq0 : (0:ℝ) ≤ 2*(W.card:ℝ)/(3*l) := by positivity
  have hq1 : 2*(W.card:ℝ)/(3*l) ≤ 1 := by
    apply (div_le_one (by positivity : (0:ℝ) < 3*l)).mpr
    have hwlR : (W.card:ℝ) ≤ l := by exact_mod_cast hwl
    linarith
  have hbq : ((rightSide W).card:ℝ)/l ≤ 2*(W.card:ℝ)/(3*l) := by
    apply (div_le_div_iff₀ hl (by positivity)).mpr
    have hbR : 3*((rightSide W).card:ℝ) ≤ 2*(W.card:ℝ) := by exact_mod_cast hbalB
    nlinarith
  calc
    density (constraintEvent (sourcePositions (leftSide W) \ E) (rightSide W)) ≤
        (((rightSide W).card:ℝ)/l)^(sourcePositions (leftSide W) \ E).card :=
      constraintEvent_density_le _ _
    _ ≤ (2*(W.card:ℝ)/(3*l))^(sourcePositions (leftSide W) \ E).card :=
      pow_le_pow_left₀ (by positivity) hbq _
    _ ≤ (2*(W.card:ℝ)/(3*l))^(32*W.card) :=
      pow_le_pow_of_le_one hq0 hq1 (retained_positions_lower W hbal E hE)

lemma badCut_subset_constraints (W : Finset (Vertices l)) :
    badCut W ⊆ (exceptionPatterns (sourcePositions (leftSide W)) W.card).biUnion
      (fun E => constraintEvent (sourcePositions (leftSide W) \ E) (rightSide W)) := by
  classical
  intro π hπ
  obtain ⟨E,hE,hh⟩ := good_constraints_of_bad_cut π W ((mem_badCut W π).mp hπ)
  exact Finset.mem_biUnion.mpr ⟨E,hE,(mem_constraintEvent _ _ _).mpr hh⟩

lemma badCut_density_bound (W : Finset (Vertices l)) (hw : 0 < W.card)
    (hwl : W.card ≤ l) :
    density (badCut W) ≤ (600:ℝ)^W.card * (2*(W.card:ℝ)/(3*l))^(32*W.card) := by
  classical
  by_cases hex : ∃ π : Permutations l, (cut100 π W).card < W.card
  · obtain ⟨π,hπ⟩ := hex
    obtain ⟨hA,_,hB⟩ := balanced_of_bad_cut π W hπ
    have hc : (sourcePositions (leftSide W)).card ≤ 100*W.card := by
      rw [sourcePositions_card]
      have hs := sides_card W
      omega
    calc
      density (badCut W) ≤ density
          ((exceptionPatterns (sourcePositions (leftSide W)) W.card).biUnion
            (fun E => constraintEvent (sourcePositions (leftSide W) \ E) (rightSide W))) :=
        density_mono (badCut_subset_constraints W)
      _ ≤ ∑ E ∈ exceptionPatterns (sourcePositions (leftSide W)) W.card,
          density (constraintEvent (sourcePositions (leftSide W) \ E) (rightSide W)) :=
        density_biUnion_le _ _
      _ ≤ ∑ _E ∈ exceptionPatterns (sourcePositions (leftSide W)) W.card,
          (2*(W.card:ℝ)/(3*l))^(32*W.card) := by
        apply Finset.sum_le_sum
        intro E hE
        exact exceptional_event_density_bound W hw hwl hA hB E hE
      _ = ((exceptionPatterns (sourcePositions (leftSide W)) W.card).card:ℝ) *
          (2*(W.card:ℝ)/(3*l))^(32*W.card) := by simp
      _ ≤ (600:ℝ)^W.card * (2*(W.card:ℝ)/(3*l))^(32*W.card) :=
        mul_le_mul_of_nonneg_right (exceptionPatterns_card_bound _ hw hc) (by positivity)
  · have he : badCut W = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro π hπ
      exact hex ⟨π,(mem_badCut W π).mp hπ⟩
    rw [he]
    simp only [density, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

#print axioms badCut_density_bound
end PSDHighGirth.Expanders
