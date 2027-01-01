import PSDHighGirth.LocalKernel
import PSDHighGirth.SlicePairs

/-! The trace of an orbit channel, grouped by its two-sample orbit classes. -/
namespace PSDHighGirth.LocalChannels

open scoped BigOperators
open FiniteMatrixAverages ChannelKernel

attribute [local instance] Classical.propDecidable

lemma sum_subtype_eq_sum_ite {X : Type*} [Fintype X] (p : X → Prop)
    [DecidablePred p] [Fintype {x // p x}] (f : X → ℝ) :
    (∑ x : {x // p x}, f x.1) = ∑ x, if p x then f x else 0 := by
  classical
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) f).symm

lemma sum_sq_by_fibers {X D : Type*} [Fintype X] [Fintype D] [DecidableEq D]
    (ρ : X → D) (f : X → ℝ) (hf : ∀ x y, ρ x=ρ y → f x=f y) :
    (∑ x, (f x)^2) =
      ∑ j, (∑ x : {x // ρ x=j}, f x.1)^2 / (Fintype.card {x // ρ x=j} : ℝ) := by
  classical
  rw [← Fintype.sum_fiberwise ρ (fun x => (f x)^2)]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : Nonempty {x // ρ x=j}
  · let x₀ : {x // ρ x=j} := Classical.choice hj
    have he (x : {x // ρ x=j}) : f x.1=f x₀.1 := hf _ _ (x.2.trans x₀.2.symm)
    have hn : (Fintype.card {x // ρ x=j} : ℝ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (ne_of_gt (Fintype.card_pos_iff.mpr hj))
    simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  · letI : IsEmpty {x // ρ x=j} := ⟨fun x => hj ⟨x⟩⟩
    simp

variable {V Z : Type*} [Fintype V] [DecidableEq V] [Fintype Z] {w : ℕ}

noncomputable def jointLaw (A : Z → Slice V w) (p : Slice V w × Slice V w) : ℝ :=
  mean (fun σ : Equiv.Perm V => orbitWeight A σ p.1 * orbitWeight A σ p.2)

lemma two_sample_average (A : Z → Slice V w) (F : Slice V w → Slice V w → ℝ) :
    (∑ x, ∑ y, jointLaw A (x,y)*F x y) =
      mean (fun σ : Equiv.Perm V =>
        mean (fun z => mean (fun z' => F (act σ (A z)) (act σ (A z'))))) := by
  simp only [jointLaw, ← OAI.SquareRootDegree.average_mul_const,
    ← OAI.SquareRootDegree.average_sum]
  apply congrArg mean
  funext σ
  calc
    _ = ∑ x, orbitWeight A σ x*(∑ y, orbitWeight A σ y*F x y) := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = mean (fun z => ∑ y, orbitWeight A σ y*F (act σ (A z)) y) :=
      orbitWeight_average A σ _
    _ = _ := by
      apply congrArg mean
      funext z
      exact orbitWeight_average A σ _

lemma jointLaw_invariant [Nonempty Z] (A : Z → Slice V w)
    (σ : Equiv.Perm V) (x y : Slice V w) :
    jointLaw A (act σ x,act σ y)=jointLaw A (x,y) := by
  letI : Nonempty (Slice V w) := ⟨A (Classical.choice inferInstance)⟩
  have h := orbit_kernel_invariant A σ x y
  exact (mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) h

noncomputable def labelMass {D : Type*} [DecidableEq D] (A : Z → Slice V w)
    (ρ : Slice V w × Slice V w → D) (j : D) : ℝ :=
  mean (fun z => mean (fun z' => if ρ (A z,A z')=j then 1 else 0))

lemma joint_fiber_mass (A : Z → Slice V w) {D : Type*} [DecidableEq D]
    (ρ : Slice V w × Slice V w → D)
    (hρ : ∀ σ : Equiv.Perm V, ∀ x y, ρ (act σ x,act σ y)=ρ (x,y)) (j : D) :
    (∑ p : {p // ρ p=j}, jointLaw A p.1) = labelMass A ρ j := by
  rw [sum_subtype_eq_sum_ite (fun p => ρ p=j) (jointLaw A), Fintype.sum_prod_type]
  have he : (∑ x, ∑ y, if ρ (x,y)=j then jointLaw A (x,y) else 0) =
      ∑ x, ∑ y, jointLaw A (x,y)*(if ρ (x,y)=j then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    split_ifs <;> simp
  rw [he, two_sample_average]
  simp only [hρ]
  exact OAI.SquareRootDegree.average_const _

theorem orbit_trace_formula [Nonempty Z] (A : Z → Slice V w)
    {D : Type*} [Fintype D] [DecidableEq D]
    (ρ : Slice V w × Slice V w → D)
    (hρ : ∀ σ : Equiv.Perm V, ∀ x y, ρ (act σ x,act σ y)=ρ (x,y))
    (htrans : ∀ p q, ρ p=ρ q → ∃ σ : Equiv.Perm V, act σ p.1=q.1 ∧ act σ p.2=q.2) :
    Matrix.trace (kernel (orbitWeight A)*kernel (orbitWeight A)) =
      (Fintype.card (Slice V w) : ℝ)^2 *
        ∑ j, (labelMass A ρ j)^2 / (Fintype.card {p // ρ p=j} : ℝ) := by
  classical
  have hconst (p q : Slice V w × Slice V w) (he : ρ p=ρ q) : jointLaw A p=jointLaw A q := by
    obtain ⟨σ,h₁,h₂⟩ := htrans p q he
    change jointLaw A (p.1,p.2)=jointLaw A (q.1,q.2)
    rw [← h₁, ← h₂]
    exact (jointLaw_invariant A σ p.1 p.2).symm
  rw [trace_square_of_symmetric _ (kernel_symmetric _)]
  calc
    _ = (Fintype.card (Slice V w) : ℝ)^2 *
        ∑ x, ∑ y, (jointLaw A (x,y))^2 := by
      simp only [kernel, jointLaw, mul_pow, Finset.mul_sum]
    _ = (Fintype.card (Slice V w) : ℝ)^2 *
        ∑ p : Slice V w × Slice V w, (jointLaw A p)^2 := by
      rw [Fintype.sum_prod_type]
    _ = _ := by
      rw [sum_sq_by_fibers ρ (jointLaw A) hconst]
      simp only [joint_fiber_mass A ρ hρ]

#print axioms orbit_trace_formula

end PSDHighGirth.LocalChannels
