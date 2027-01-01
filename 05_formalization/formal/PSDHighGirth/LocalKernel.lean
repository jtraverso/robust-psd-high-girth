import PSDHighGirth.SliceSpectral
import PSDHighGirth.LocalRestrictions

namespace PSDHighGirth.LocalChannels

open scoped BigOperators
open FiniteMatrixAverages ChannelKernel

variable {V : Type*} [Fintype V] [DecidableEq V] {w : ℕ}

def postcompose (τ : Equiv.Perm V) : Equiv.Perm (Equiv.Perm V) where
  toFun σ := σ.trans τ
  invFun σ := σ.trans τ.symm
  left_inv σ := by ext v; simp
  right_inv σ := by ext v; simp

lemma orbitWeight_covariance {Z : Type*} [Fintype Z] (A : Z → Slice V w)
    (σ τ : Equiv.Perm V) (x : Slice V w) :
    orbitWeight A (σ.trans τ) (act τ x) = orbitWeight A σ x := by
  unfold orbitWeight
  apply congrArg mean
  funext z
  have he : act (σ.trans τ) (A z) = act τ x ↔ act σ (A z) = x := by
    rw [act_trans]
    exact (actEquiv τ).injective.eq_iff
  simp only [he]

lemma orbit_kernel_invariant {Z : Type*} [Fintype Z] (A : Z → Slice V w)
    (τ : Equiv.Perm V) (x y : Slice V w) :
    kernel (orbitWeight A) (act τ x) (act τ y) = kernel (orbitWeight A) x y := by
  unfold kernel
  congr 1
  unfold mean
  rw [← OAI.SquareRootDegree.average_equiv (postcompose τ)
    (fun m => orbitWeight A m (act τ x)*orbitWeight A m (act τ y))]
  simp only [postcompose, Equiv.coe_fn_mk, orbitWeight_covariance]

lemma orbit_centered_kernel_invariant {Z : Type*} [Fintype Z] [Nonempty Z]
    (A : Z → Slice V w) (τ : Equiv.Perm V) (x y : Slice V w) :
    centeredKernel (orbitWeight A) (act τ x) (act τ y) =
      centeredKernel (orbitWeight A) x y := by
  letI : Nonempty (Slice V w) := ⟨A (Classical.choice inferInstance)⟩
  rw [centeredKernel_eq _ (orbitWeight_marginal A),
    centeredKernel_eq _ (orbitWeight_marginal A), orbit_kernel_invariant]

theorem orbit_variance_of_trace {Z : Type*} [Fintype Z] [Nonempty Z]
    (A : Z → Slice V w) (hw : w < Fintype.card V) (H θ : ℝ) (hθ : 0 ≤ θ)
    (htrace : Matrix.trace (kernel (orbitWeight A)*kernel (orbitWeight A)) ≤ H)
    (hH : H ≤ (Fintype.card V-w : ℕ)*θ^2) (f : Slice V w → ℝ) :
    mean (fun σ => ((∑ x, orbitWeight A σ x*f x)-mean f)^2) ≤
      θ*mean (fun x => (f x)^2) := by
  classical
  letI : Nonempty (Slice V w) := ⟨A (Classical.choice inferInstance)⟩
  have hzero := centeredKernel_row_sum (orbitWeight A) (orbitWeight_mass A)
  have ht : Matrix.trace (centeredKernel (orbitWeight A)*centeredKernel (orbitWeight A)) ≤ H := by
    rw [trace_centered_square _ (orbitWeight_mass A) (orbitWeight_marginal A)]
    linarith
  have hq := slice_quadratic_bound (centeredKernel (orbitWeight A))
    (centeredKernel_symmetric _) (orbit_centered_kernel_invariant A) hzero hw H θ hθ ht hH f
  rw [variance_quadratic]
  have hN : 0 ≤ (Fintype.card (Slice V w) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hm := mul_le_mul_of_nonneg_left hq hN
  simpa only [mean, OAI.SquareRootDegree.average, mul_left_comm] using hm

theorem channel_variance_of_trace {d h g w : ℕ} (y : Fin d → Bool)
    (hw : weight y+2*g=w) (hg : g ≤ h) (hwlt : w < d+2*h)
    (H θ : ℝ) (hθ : 0 ≤ θ)
    (htrace : Matrix.trace (kernel (channel (h := h) y hw)*kernel (channel y hw)) ≤ H)
    (hH : H ≤ (d+2*h-w : ℕ)*θ^2) (f : Slice (CellVertex d h) w → ℝ) :
    mean (fun σ => ((∑ x, channel y hw σ x*f x)-mean f)^2) ≤
      θ*mean (fun x => (f x)^2) := by
  letI := slice_nonempty (V := Fin h) (by simpa using hg)
  have hc : Fintype.card (CellVertex d h) = d+2*h := by
    simp [CellVertex, Fintype.card_sum, Fintype.card_prod, mul_comm]
  exact orbit_variance_of_trace (templateCut y hw) (hc ▸ hwlt) H θ hθ htrace (hc ▸ hH) f

#print axioms orbit_kernel_invariant
#print axioms channel_variance_of_trace

end PSDHighGirth.LocalChannels
