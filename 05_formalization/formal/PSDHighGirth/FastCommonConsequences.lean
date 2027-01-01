import PSDHighGirth.FastCommonFamily
import PSDHighGirth.FixedGirth
import PSDHighGirth.PaperIIIntrinsic

/-! The faster common family and the fixed-girth family in the original
intrinsic edge coordinates of powered sparse PSD images. The coordinate
transfer preserves the approximation error and the affine PSD matrix order. -/
namespace PSDHighGirth.FastCommonConsequences
open PaperII Graph
attribute [local instance] Classical.propDecidable

/-- One fixed graph sequence works for every positive accuracy exponent,
and, after that exponent's threshold, for every real power r ≥ 2. -/
theorem fast_common_intrinsic (a : ℝ) (ha : 0 < a) :
    ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → ∀ r : ℝ, 2 ≤ r →
    ∀ (K : Set ((FastCommonFamily.commonHost k).edgeSet → ℝ)) (q : ℕ),
      HasAffinePSDLift K q →
      convexHull ℝ (PSDEdmonds.powerVectors (FastCommonFamily.commonHost k) r) ⊆ K →
      K ⊆ (fun y => (1 + (FastCommonFamily.familyOrder k : ℝ)^(-a)) • y) ''
        convexHull ℝ (PSDEdmonds.powerVectors (FastCommonFamily.commonHost k) r) →
      (2 : ℝ)^((FastCommonFamily.familyOrder k : ℝ)^
        (1 / (2 * Real.logb 2 (Real.logb 2
          (FastCommonFamily.familyOrder k : ℝ))))) ≤ (q : ℝ) := by
  obtain ⟨K₀,hK₀⟩ := FastCommonFamily.every_precision ha
  refine ⟨K₀,?_⟩
  intro k hk r hr K q hlift hinner houter
  have hg : 4 ≤ FastCommonFamily.familyGirth k :=
    FastCommonParameters.girth_large (by omega)
  exact intrinsic_lower_bound_transfer (FastCommonFamily.commonHost k) hg
    (FastCommonFamily.commonHost_spec k).2.1 r hr
    ((FastCommonFamily.familyOrder k : ℝ)^(-a)) _
    (hK₀ k hk) hlift hinner houter

/-- Fixed target girth gives the sqrt(N) lower exponent for powered sparse
PSD hulls in intrinsic edge coordinates, uniformly over every real r ≥ 2. -/
theorem fixed_girth_intrinsic (g : ℕ) (hg : 4 ≤ g) :
    ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ,
      ∃ N : ℕ, ∃ H : SimpleGraph (Fin N),
        M ≤ N ∧ 4 ≤ N ∧
        (∀ v, H.degree v = 3) ∧ GirthAtLeast H g ∧
        (∀ v, (H.induce {x | x ≠ v}).Connected) ∧
        ∀ r : ℝ, 2 ≤ r → ∀ (K : Set (H.edgeSet → ℝ)) (q : ℕ),
          HasAffinePSDLift K q → convexHull ℝ (PSDEdmonds.powerVectors H r) ⊆ K →
          K ⊆ (fun y => (1 + 1 / (N : ℝ)) • y) ''
            convexHull ℝ (PSDEdmonds.powerVectors H r) →
          (2 : ℝ)^(c * Real.sqrt (N : ℝ)) ≤ (q : ℝ) := by
  obtain ⟨c,hc,hfamily⟩ := FixedGirth.fixed_girth_inverse_order g hg
  refine ⟨c,hc,?_⟩
  intro M
  obtain ⟨N,H,hMN,hN,hdeg,hgirth,hconn,hbound⟩ := hfamily M
  refine ⟨N,H,hMN,hN,hdeg,hgirth,hconn,?_⟩
  intro r hr K q hlift hinner houter
  exact intrinsic_lower_bound_transfer H hg hgirth r hr (1 / (N : ℝ)) _
    hbound hlift hinner houter

#print axioms fast_common_intrinsic
#print axioms fixed_girth_intrinsic
end PSDHighGirth.FastCommonConsequences
