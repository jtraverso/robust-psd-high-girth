import PSDHighGirth.FiniteMatrixAverages
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype

/-! Concrete local restriction channels.  Columns are permutations of a fixed
terminal-and-pair template, so no quotient of matching data is needed. -/

namespace PSDHighGirth.LocalChannels

open scoped BigOperators
open FiniteMatrixAverages

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Slice (V : Type*) [Fintype V] (w : ℕ) := {s : Finset V // s.card = w}

noncomputable instance sliceFintype (w : ℕ) : Fintype (Slice V w) := Fintype.ofFinite _

def act {w : ℕ} (σ : Equiv.Perm V) (s : Slice V w) : Slice V w :=
  ⟨s.1.map σ.toEmbedding, by simpa using s.2⟩

@[simp] lemma act_refl {w : ℕ} (s : Slice V w) : act (Equiv.refl V) s = s := by
  apply Subtype.ext
  simp [act]

@[simp] lemma act_trans {w : ℕ} (σ τ : Equiv.Perm V) (s : Slice V w) :
    act (σ.trans τ) s = act τ (act σ s) := by
  apply Subtype.ext
  simp [act, Finset.map_map]

@[simp] lemma mem_act {w : ℕ} (σ : Equiv.Perm V) (s : Slice V w) (v : V) :
    v ∈ (act σ s).1 ↔ σ.symm v ∈ s.1 := by
  simp [act, Finset.mem_map, Equiv.eq_symm_apply]

def actEquiv {w : ℕ} (σ : Equiv.Perm V) : Equiv.Perm (Slice V w) where
  toFun := act σ
  invFun := act σ.symm
  left_inv s := by rw [← act_trans]; simp
  right_inv s := by rw [← act_trans]; simp

theorem act_transitive {w : ℕ} (s t : Slice V w) : ∃ σ : Equiv.Perm V, act σ s = t := by
  classical
  let e : {v // v ∈ s.1} ≃ {v // v ∈ t.1} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using s.2.trans t.2.symm)
  refine ⟨e.extendSubtype, ?_⟩
  apply Subtype.ext
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
    exact e.extendSubtype_mem u hu
  · simp only [act, Finset.card_map, s.2, t.2, le_refl]

lemma mean_indicator_orbit {w : ℕ} (s x : Slice V w) :
    mean (fun σ : Equiv.Perm V => if act σ s = x then (1 : ℝ) else 0) =
      (Fintype.card (Slice V w) : ℝ)⁻¹ := by
  classical
  letI : Nonempty (Slice V w) := ⟨s⟩
  let F (x : Slice V w) : ℝ := ∑ σ : Equiv.Perm V, if act σ s = x then 1 else 0
  have he (x z : Slice V w) : F x = F z := by
    obtain ⟨τ, hτ⟩ := act_transitive x z
    let e : Equiv.Perm V ≃ Equiv.Perm V :=
      { toFun := fun σ => σ.trans τ
        invFun := fun σ => σ.trans τ.symm
        left_inv := by intro σ; ext v; simp
        right_inv := by intro σ; ext v; simp }
    apply Fintype.sum_equiv e
    intro σ
    have hiff : act σ s = x ↔ act (σ.trans τ) s = z := by
      rw [act_trans, ← hτ]
      exact (actEquiv τ).injective.eq_iff.symm
    simp only [e, Equiv.coe_fn_mk, hiff]
  have hsum : (Fintype.card (Slice V w) : ℝ) * F x = Fintype.card (Equiv.Perm V) := by
    calc
      _ = ∑ z : Slice V w, F z := by simp_rw [← he x]; simp
      _ = ∑ σ : Equiv.Perm V, ∑ z : Slice V w,
            if act σ s = z then (1 : ℝ) else 0 := Finset.sum_comm
      _ = _ := by simp
  have hn : (Fintype.card (Slice V w) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm : (Fintype.card (Equiv.Perm V) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ * F x = _
  apply (mul_left_cancel₀ hn)
  rw [mul_inv_cancel₀ hn]
  calc
    _ = (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ *
          ((Fintype.card (Slice V w) : ℝ) * F x) := by ring
    _ = 1 := by rw [hsum, inv_mul_cancel₀ hm]

noncomputable def orbitWeight {Z : Type*} [Fintype Z] {w : ℕ}
    (A : Z → Slice V w) (σ : Equiv.Perm V) (x : Slice V w) : ℝ :=
  mean (fun z => if act σ (A z) = x then 1 else 0)

lemma orbitWeight_nonneg {Z : Type*} [Fintype Z] {w : ℕ}
    (A : Z → Slice V w) (σ : Equiv.Perm V) (x : Slice V w) :
    0 ≤ orbitWeight A σ x := by
  apply OAI.SquareRootDegree.average_nonneg
  intro z
  split_ifs <;> norm_num

lemma orbitWeight_mass {Z : Type*} [Fintype Z] [Nonempty Z] {w : ℕ}
    (A : Z → Slice V w) (σ : Equiv.Perm V) :
    ∑ x, orbitWeight A σ x = 1 := by
  classical
  unfold orbitWeight
  rw [← OAI.SquareRootDegree.average_sum]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact OAI.SquareRootDegree.average_const _

theorem orbitWeight_marginal {Z : Type*} [Fintype Z] [Nonempty Z] {w : ℕ}
    (A : Z → Slice V w) (x : Slice V w) :
    mean (fun σ : Equiv.Perm V => orbitWeight A σ x) =
      (Fintype.card (Slice V w) : ℝ)⁻¹ := by
  unfold orbitWeight
  rw [mean_swap]
  simp only [mean_indicator_orbit]
  exact OAI.SquareRootDegree.average_const _

lemma orbitWeight_average {Z : Type*} [Fintype Z] {w : ℕ}
    (A : Z → Slice V w) (σ : Equiv.Perm V) (f : Slice V w → ℝ) :
    (∑ x, orbitWeight A σ x * f x) = mean (fun z => f (act σ (A z))) := by
  classical
  unfold orbitWeight
  simp_rw [← OAI.SquareRootDegree.average_mul_const]
  rw [← OAI.SquareRootDegree.average_sum]
  apply congrArg mean
  funext z
  simp

#print axioms act_transitive
#print axioms orbitWeight_marginal

end PSDHighGirth.LocalChannels
