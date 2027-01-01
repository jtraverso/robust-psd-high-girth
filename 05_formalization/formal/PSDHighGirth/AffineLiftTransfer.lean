import PSDHighGirth.AffineTestFactorization

/-! Factorization of arbitrary finite affine-test evaluations from an actual lift. -/
namespace PSDHighGirth
open Matrix Finset
open scoped BigOperators
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- An actual affine image of an affine slice of the real PSD cone. -/
def HasAffinePSDLift (K : Set V) (q : ℕ) : Prop :=
  ∃ (L : AffineSubspace ℝ (Matrix (Fin q) (Fin q) ℝ))
    (T : Matrix (Fin q) (Fin q) ℝ →ᵃ[ℝ] V),
      T '' {X | X ∈ L ∧ X.PosSemidef} = K

/-- Factor order q+1, without a rank assumption, tight row, or Slater condition. -/
theorem affine_lift_finite_test_factorization
    {I J : Type*} [Fintype J] [Nonempty J]
    {K : Set V} {q : ℕ} (hK : HasAffinePSDLift K q)
    (v : J → V) (hv : ∀ j, v j ∈ K)
    (f : I → V →ᵃ[ℝ] ℝ) (hf : ∀ i x, x ∈ K → 0 ≤ f i x) :
    ∃ (A : I → Matrix (Fin (q+1)) (Fin (q+1)) ℝ)
      (B : J → Matrix (Fin (q+1)) (Fin (q+1)) ℝ),
      (∀ i, (A i).PosSemidef) ∧ (∀ j, (B j).PosSemidef) ∧
      ∀ i j, (A i * B j).trace = f i (v j) := by
  classical
  obtain ⟨L, T, hT⟩ := hK
  have hpoint (j : J) :
      ∃ X : Matrix (Fin q) (Fin q) ℝ,
        X ∈ L ∧ X.PosSemidef ∧ T X = v j := by
    have hp := hv j
    rw [← hT] at hp
    obtain ⟨X, ⟨hXL, hXP⟩, hTX⟩ := hp
    exact ⟨X, hXL, hXP, hTX⟩
  choose X hXL hX hTX using hpoint
  let j₀ : J := Classical.choice inferInstance
  have hrow (i : I) :
      ∃ A : Matrix (Fin q ⊕ Unit) (Fin q ⊕ Unit) ℝ,
        A.PosSemidef ∧
          ∀ j, (A * AffineTests.appendOne (X j)).trace = f i (v j) := by
    have hvalid (Y : Matrix (Fin q) (Fin q) ℝ)
        (hYL : Y ∈ L) (hYP : Y.PosSemidef) : 0 ≤ ((f i).comp T) Y := by
      apply hf i (T Y)
      rw [← hT]
      exact ⟨Y, ⟨hYL, hYP⟩, rfl⟩
    obtain ⟨A, hA, hAX⟩ := AffineTests.affine_test_certificate
      L X hX hXL ((f i).comp T) hvalid j₀
    refine ⟨A, hA, fun j => ?_⟩
    simpa only [AffineMap.comp_apply, hTX] using hAX j
  choose A hA hAX using hrow
  let e : (Fin q ⊕ Unit) ≃ Fin (q+1) :=
    Fintype.equivFinOfCardEq (by simp)
  refine ⟨(fun i => (A i).submatrix e.symm e.symm),
    (fun j => (AffineTests.appendOne (X j)).submatrix e.symm e.symm),
    (fun i => (hA i).submatrix e.symm),
    (fun j => (AffineTests.appendOne_posSemidef (hX j)).submatrix e.symm), ?_⟩
  intro i j
  rw [Matrix.submatrix_mul_equiv]
  calc
    _ = (A i * AffineTests.appendOne (X j)).trace := by
      exact e.symm.sum_comp (fun k => (A i * AffineTests.appendOne (X j)) k k)
    _ = f i (v j) := hAX i j

end PSDHighGirth
