import PSDHighGirth.SliceMultiplicity
import PSDHighGirth.ChannelKernel
import PSDHighGirth.SpectralMultiplicity

namespace PSDHighGirth.LocalChannels

open scoped BigOperators RealInnerProductSpace
open Matrix Module.End WithLp

variable {V : Type*} [Fintype V] [DecidableEq V] {w : ℕ}

lemma mulVec_act (K : Matrix (Slice V w) (Slice V w) ℝ)
    (hK : ∀ σ : Equiv.Perm V, ∀ x y, K (act σ x) (act σ y)=K x y)
    (σ : Equiv.Perm V) (f : Slice V w → ℝ) (x : Slice V w) :
    (K *ᵥ (fun y => f (act σ y))) x = (K *ᵥ f) (act σ x) := by
  unfold Matrix.mulVec dotProduct
  symm
  calc
    _ = ∑ y, K (act σ x) (act σ y)*f (act σ y) :=
      (Fintype.sum_equiv (actEquiv σ) _ _ (by intro y; rfl)).symm
    _ = _ := by simp only [hK]

lemma eigenspace_stable (K : Matrix (Slice V w) (Slice V w) ℝ)
    (hK : ∀ σ : Equiv.Perm V, ∀ x y, K (act σ x) (act σ y)=K x y) (c : ℝ) :
    PermutationStable (eigenspace K.toLin' c) := by
  intro σ f hf
  rw [mem_eigenspace_iff] at hf ⊢
  ext x
  change (K *ᵥ (fun y => f (act σ y))) x = c*f (act σ x)
  rw [mulVec_act K hK]
  exact congrFun hf (act σ x)

lemma nonconstant_eigenvector (K : Matrix (Slice V w) (Slice V w) ℝ)
    (hzero : ∀ x, ∑ y, K x y=0) (c : ℝ) (hc : c ≠ 0)
    (f : Slice V w → ℝ) (hf : f ∈ eigenspace K.toLin' c) (hfn : f ≠ 0) :
    ∃ s t, f s ≠ f t := by
  classical
  by_contra h
  push Not at h
  apply hfn
  funext x
  have he := congrFun (mem_eigenspace_iff.mp hf) x
  change (∑ y, K x y*f y) = c*f x at he
  have hconst (y : Slice V w) : f y = f x := h y x
  simp only [hconst, ← Finset.sum_mul, hzero, zero_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hc

noncomputable def eigenEuclideanEquiv {X : Type*} [Fintype X] [DecidableEq X]
    (K : Matrix X X ℝ) (c : ℝ) :
    eigenspace K.toEuclideanLin c ≃ₗ[ℝ] eigenspace K.toLin' c where
  toFun x := ⟨ofLp x.1, by
    apply mem_eigenspace_iff.mpr
    exact congrArg ofLp (mem_eigenspace_iff.mp x.2)⟩
  invFun f := ⟨toLp 2 f.1, by
    apply mem_eigenspace_iff.mpr
    exact congrArg (toLp 2) (mem_eigenspace_iff.mp f.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma eigenspace_dimension (K : Matrix (Slice V w) (Slice V w) ℝ)
    (hK : ∀ σ : Equiv.Perm V, ∀ x y, K (act σ x) (act σ y)=K x y)
    (hzero : ∀ x, ∑ y, K x y=0) (c : ℝ) (hc : c ≠ 0)
    (heigen : HasEigenvalue K.toEuclideanLin c) :
    Fintype.card V-w ≤ Module.finrank ℝ (eigenspace K.toEuclideanLin c) := by
  obtain ⟨x,hx,hxn⟩ := heigen.exists_hasEigenvector
  let f : Slice V w → ℝ := ofLp x
  have hf : f ∈ eigenspace K.toLin' c := (eigenEuclideanEquiv K c ⟨x,hx⟩).2
  have hfn : f ≠ 0 := by
    intro h
    apply hxn
    exact congrArg (toLp 2) h
  rw [(eigenEuclideanEquiv K c).finrank_eq]
  exact slice_multiplicity _ (eigenspace_stable K hK c) f hf
    (nonconstant_eigenvector K hzero c hc f hf hfn)

theorem slice_quadratic_bound (K : Matrix (Slice V w) (Slice V w) ℝ)
    (hsym : ∀ x y, K x y=K y x)
    (hK : ∀ σ : Equiv.Perm V, ∀ x y, K (act σ x) (act σ y)=K x y)
    (hzero : ∀ x, ∑ y, K x y=0)
    (hw : w < Fintype.card V) (H θ : ℝ) (hθ : 0 ≤ θ)
    (htrace : Matrix.trace (K*K) ≤ H)
    (hH : H ≤ (Fintype.card V-w : ℕ)*θ^2) (f : Slice V w → ℝ) :
    (∑ x, f x*(K *ᵥ f) x) ≤ θ*∑ x, (f x)^2 := by
  have hHerm : K.IsHermitian := by
    ext x y
    simp only [Matrix.conjTranspose_apply, star_trivial]
    exact hsym y x
  have hsym' := Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm
  have ht : LinearMap.trace ℝ (EuclideanSpace ℝ (Slice V w))
      (K.toEuclideanLin*K.toEuclideanLin) = Matrix.trace (K*K) := by
    change LinearMap.trace ℝ _ (Matrix.toLpLin 2 2 K * Matrix.toLpLin 2 2 K) = _
    rw [Module.End.mul_eq_comp, ← Matrix.toLpLin_mul_same]
    exact Matrix.trace_toLin_eq (K*K) (EuclideanSpace.basisFun (Slice V w) ℝ).toBasis
  have hm : (0 : ℝ) < (Fintype.card V-w : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hw
  have hd : ∀ c : ℝ, c ≠ 0 → HasEigenvalue K.toEuclideanLin c →
      ((Fintype.card V-w : ℕ) : ℝ) ≤ Module.finrank ℝ (eigenspace K.toEuclideanLin c) := by
    intro c hc he
    exact_mod_cast eigenspace_dimension K hK hzero c hc he
  have hq := SpectralMultiplicity.quadratic_form_le_of_multiplicity
    K.toEuclideanLin hsym' ((Fintype.card V-w : ℕ) : ℝ) H θ hm hθ hd
    (ht ▸ htrace) hH (toLp 2 f)
  simpa only [PiLp.inner_apply, Matrix.toLpLin_toLp,
    Matrix.toLin'_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    EuclideanSpace.real_norm_sq_eq, mul_comm] using hq

#print axioms slice_quadratic_bound

end PSDHighGirth.LocalChannels
