import PSDHighGirth.BalancedFamily
import PSDHighGirth.SuperpolynomialFamily
import PSDHighGirth.PaperIICorollaries
import PSDHighGirth.PaperIIIntrinsic

/-! Integrated manuscript corollaries for the explicit powered sparse PSD images.
The matrix-image identity is proved in the imported Paper II library. -/
namespace PSDHighGirth
open OAI.PerfectMatchingPSD PSDHighGirth.MatchingPolytope PaperII Graph
  ShiftedRankParameters
attribute [local instance] Classical.propDecidable

theorem main_theorem_A_powered (a : ℝ) (ha : 0 < a) (M : ℕ) :
    ∃ N g : ℕ, ∃ H : SimpleGraph (Fin N),
      M ≤ N ∧ 4 ≤ N ∧ 4 ≤ g ∧ (∀ v, H.degree v = 3) ∧ GirthAtLeast H g ∧
      (∀ v, (H.induce {x | x ≠ v}).Connected) ∧
      Real.log (N : ℝ)/Real.log 2 - 1 ≤ (g : ℝ) ∧
      ∀ r : ℝ, 2 ≤ r →
        convexHull ℝ (matrixPowerVectors H r) = polytope H ∧
        ∀ (K : Set (Edge N → ℝ)) (q : ℕ),
          HasAffinePSDLift K q → convexHull ℝ (matrixPowerVectors H r) ⊆ K →
          K ⊆ (fun y => (1 + (N : ℝ)^(-a)) • y) ''
            convexHull ℝ (matrixPowerVectors H r) →
          (2 : ℝ)^(robustExponentConstant * (N : ℝ)^(min a 1/2) /
            Real.sqrt (Real.log (N : ℝ))) ≤ (q : ℝ) := by
  obtain ⟨N,g,H,hMN,hN,hg,hdeg,hgirth,hconn,hlog,hbound⟩ := main_theorem_A a ha M
  refine ⟨N,g,H,hMN,hN,hg,hdeg,hgirth,hconn,hlog,?_⟩
  intro r hr
  have heq := matrix_power_convexHull_eq H hg hgirth r hr
  refine ⟨heq,?_⟩
  intro K q hlift hinner houter
  rw [heq] at hinner houter
  exact hbound K q hlift hinner houter

theorem main_theorem_B_powered (a : ℝ) (ha : 0 < a) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → ∀ r : ℝ, 2 ≤ r →
    ∀ (K : Set (Edge (MainTheoremB.familyOrder k) → ℝ)) (q : ℕ),
      HasAffinePSDLift K q →
      convexHull ℝ (matrixPowerVectors (MainTheoremB.commonHost k) r) ⊆ K →
      K ⊆ (fun y => (1+(MainTheoremB.familyOrder k : ℝ)^(-a)) • y) ''
        convexHull ℝ (matrixPowerVectors (MainTheoremB.commonHost k) r) →
      (2 : ℝ)^((sourceExponent/2) * (2 : ℝ)^(Real.sqrt
        (Real.log (MainTheoremB.familyOrder k)/Real.log 2))) ≤ (q : ℝ) := by
  obtain ⟨K₀,hK₀⟩ := MainTheoremB.every_precision ha
  refine ⟨K₀,?_⟩
  intro k hk r hr K q hlift hinner houter
  have hg : 4 ≤ MainTheoremB.familyGirth k := by
    unfold MainTheoremB.familyGirth
    have hk4 : 4 ≤ k+4 := by omega
    nlinarith
  have heq := matrix_power_convexHull_eq (MainTheoremB.commonHost k) hg
    (MainTheoremB.commonHost_spec k).2.1 r hr
  rw [heq] at hinner houter
  exact hK₀ k hk K q hlift hinner houter

theorem common_family_degree_relaxation (k : ℕ) :
    let H := MainTheoremB.commonHost k
    let g := MainTheoremB.familyGirth k
    polytope H ⊆ orderedDegreePolytope H ∧
    orderedDegreePolytope H ⊆
      (fun y => (1+1/((g : ℝ)-1)) • y) '' polytope H ∧
    (1 : ℝ)/((g : ℝ)-1) ≤ 2/(g : ℝ) ∧
    2 * Fintype.card (H.edgeSet ⊕ Fin (MainTheoremB.familyOrder k)) =
      5 * MainTheoremB.familyOrder k := by
  have hg : 4 ≤ MainTheoremB.familyGirth k := by
    unfold MainTheoremB.familyGirth
    have hk4 : 4 ≤ k+4 := by omega
    nlinarith
  exact (cubic_power_and_degree_relaxation (MainTheoremB.commonHost k) hg
    (MainTheoremB.commonHost_spec k).2.1 (MainTheoremB.commonHost_spec k).1
    2 (by norm_num)).2

theorem main_theorem_A_intrinsic (a : ℝ) (ha : 0 < a) (M : ℕ) :
    ∃ N g : ℕ, ∃ H : SimpleGraph (Fin N),
      M ≤ N ∧ 4 ≤ N ∧ 4 ≤ g ∧ (∀ v, H.degree v = 3) ∧ GirthAtLeast H g ∧
      (∀ v, (H.induce {x | x ≠ v}).Connected) ∧
      Real.log (N : ℝ)/Real.log 2 - 1 ≤ (g : ℝ) ∧
      ∀ r : ℝ, 2 ≤ r → ∀ (K : Set (H.edgeSet → ℝ)) (q : ℕ),
        HasAffinePSDLift K q → convexHull ℝ (PSDEdmonds.powerVectors H r) ⊆ K →
        K ⊆ (fun y => (1+(N : ℝ)^(-a)) • y) ''
          convexHull ℝ (PSDEdmonds.powerVectors H r) →
        (2 : ℝ)^(robustExponentConstant * (N : ℝ)^(min a 1/2) /
          Real.sqrt (Real.log (N : ℝ))) ≤ (q : ℝ) := by
  obtain ⟨N,g,H,hMN,hN,hg,hdeg,hgirth,hconn,hlog,hbound⟩ := main_theorem_A a ha M
  refine ⟨N,g,H,hMN,hN,hg,hdeg,hgirth,hconn,hlog,?_⟩
  intro r hr K q hlift hinner houter
  exact intrinsic_lower_bound_transfer H hg hgirth r hr ((N : ℝ)^(-a)) _
    hbound hlift hinner houter

theorem main_theorem_B_intrinsic (a : ℝ) (ha : 0 < a) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → ∀ r : ℝ, 2 ≤ r →
    ∀ (K : Set ((MainTheoremB.commonHost k).edgeSet → ℝ)) (q : ℕ),
      HasAffinePSDLift K q →
      convexHull ℝ (PSDEdmonds.powerVectors (MainTheoremB.commonHost k) r) ⊆ K →
      K ⊆ (fun y => (1+(MainTheoremB.familyOrder k : ℝ)^(-a)) • y) ''
        convexHull ℝ (PSDEdmonds.powerVectors (MainTheoremB.commonHost k) r) →
      (2 : ℝ)^((sourceExponent/2) * (2 : ℝ)^(Real.sqrt
        (Real.log (MainTheoremB.familyOrder k)/Real.log 2))) ≤ (q : ℝ) := by
  obtain ⟨K₀,hK₀⟩ := MainTheoremB.every_precision ha
  refine ⟨K₀,?_⟩
  intro k hk r hr K q hlift hinner houter
  have hg : 4 ≤ MainTheoremB.familyGirth k := by
    unfold MainTheoremB.familyGirth
    have hk4 : 4 ≤ k+4 := by omega
    nlinarith
  exact intrinsic_lower_bound_transfer (MainTheoremB.commonHost k) hg
    (MainTheoremB.commonHost_spec k).2.1 r hr ((MainTheoremB.familyOrder k : ℝ)^(-a)) _
    (hK₀ k hk) hlift hinner houter

#print axioms main_theorem_A_powered
#print axioms main_theorem_B_powered
#print axioms common_family_degree_relaxation
#print axioms main_theorem_A_intrinsic
#print axioms main_theorem_B_intrinsic
end PSDHighGirth
