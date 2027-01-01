import PSDHighGirth.LocalChannels
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Dimension.Finite

/-! An elementary multiplicity bound for the permutation representation on a slice.
Evaluations on a star of subsets replace simultaneous diagonalization. -/
namespace PSDHighGirth.LocalChannels

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

def starRow (T : Finset V) (c : {v // v ∉ T}) : Slice V (T.card+1) :=
  ⟨insert c.1 T, Finset.card_insert_of_notMem c.2⟩

lemma subtype_swap_val {p : V → Prop} (a b c : Subtype p) :
    (Equiv.swap a b c).1 = Equiv.swap a.1 b.1 c.1 := by
  by_cases hca : c = a
  · subst c; simp
  · by_cases hcb : c = b
    · subst c; simp
    · rw [Equiv.swap_apply_of_ne_of_ne hca hcb,
        Equiv.swap_apply_of_ne_of_ne (Subtype.val_injective.ne hca) (Subtype.val_injective.ne hcb)]

lemma swap_map_of_notMem (T : Finset V) {a b : V} (ha : a ∉ T) (hb : b ∉ T) :
    T.map (Equiv.swap a b).toEmbedding = T := by
  rw [Finset.map_eq_image]
  calc
    _ = T.image id := Finset.image_congr (by
      intro v hv
      exact Equiv.swap_apply_of_ne_of_ne
        (fun he => ha (he ▸ hv)) (fun he => hb (he ▸ hv)))
    _ = _ := by simp

lemma act_star_swap (T : Finset V) (a b c : {v // v ∉ T}) :
    act (Equiv.swap a.1 b.1) (starRow T c) = starRow T (Equiv.swap a b c) := by
  apply Subtype.ext
  change (insert c.1 T).map (Equiv.swap a.1 b.1).toEmbedding = _
  rw [Finset.map_insert, swap_map_of_notMem T a.2 b.2]
  simp only [starRow, subtype_swap_val, Equiv.toEmbedding_apply]

lemma act_swap_fixed_iff {w : ℕ} (a b : V) (s : Slice V w) :
    act (Equiv.swap a b) s = s ↔ (a ∈ s.1 ↔ b ∈ s.1) := by
  constructor
  · intro he
    have hm := congrArg (fun x : Slice V w => a ∈ x.1) he
    have h : b ∈ s.1 ↔ a ∈ s.1 := by
      simpa only [mem_act, Equiv.symm_swap, Equiv.swap_apply_left] using Iff.of_eq hm
    exact h.symm
  · intro hab
    apply Subtype.ext
    ext v
    rw [mem_act]
    by_cases hva : v = a
    · subst v; simp only [Equiv.symm_swap, Equiv.swap_apply_left]; exact hab.symm
    · by_cases hvb : v = b
      · subst v; simp only [Equiv.symm_swap, Equiv.swap_apply_right]; exact hab
      · simp [Equiv.swap_apply_of_ne_of_ne hva hvb]

lemma constant_of_swaps {w : ℕ} (f : Slice V w → ℝ)
    (hf : ∀ a b s, f (act (Equiv.swap a b) s) = f s) : ∀ s t, f s = f t := by
  have hp (σ : Equiv.Perm V) : ∀ s, f (act σ s) = f s := by
    induction σ using Equiv.Perm.swap_induction_on with
    | one => intro s; exact congrArg f (act_refl s)
    | swap_mul σ a b hab ih =>
      intro s
      change f (act (σ.trans (Equiv.swap a b)) s) = _
      rw [act_trans, hf, ih]
  intro s t
  obtain ⟨σ, hσ⟩ := act_transitive s t
  rw [← hσ, hp]

theorem exists_distinguished_swap {w : ℕ} (f : Slice V w → ℝ)
    (hf : ∃ s t, f s ≠ f t) :
    ∃ a b s, a ∈ s.1 ∧ b ∉ s.1 ∧ f (act (Equiv.swap a b) s) ≠ f s := by
  classical
  have hs : ∃ a b s, f (act (Equiv.swap a b) s) ≠ f s := by
    by_contra hn
    push Not at hn
    obtain ⟨s,t,hst⟩ := hf
    exact hst (constant_of_swaps f hn s t)
  obtain ⟨a,b,s,hs⟩ := hs
  have hn : ¬(a ∈ s.1 ↔ b ∈ s.1) := fun hab =>
    hs (congrArg f ((act_swap_fixed_iff a b s).mpr hab))
  by_cases ha : a ∈ s.1
  · exact ⟨a,b,s,ha,fun hb => hn ⟨fun _ => hb,fun _ => ha⟩,hs⟩
  · have hb : b ∈ s.1 := by tauto
    exact ⟨b,a,s,hb,ha,by simpa only [Equiv.swap_comm b a] using hs⟩

def PermutationStable {w : ℕ} (W : Submodule ℝ (Slice V w → ℝ)) : Prop :=
  ∀ σ f, f ∈ W → (fun s => f (act σ s)) ∈ W

theorem star_multiplicity (T : Finset V)
    (W : Submodule ℝ (Slice V (T.card+1) → ℝ))
    (hW : PermutationStable W) (f : Slice V (T.card+1) → ℝ) (hf : f ∈ W)
    (a b : {v // v ∉ T}) (hab : f (starRow T a) ≠ f (starRow T b)) :
    Fintype.card {c : {v // v ∉ T} // c ≠ a} ≤ Module.finrank ℝ W := by
  classical
  let J := {c : {v // v ∉ T} // c ≠ a}
  let g : Slice V (T.card+1) → ℝ :=
    fun s => f s - f (act (Equiv.swap a.1 b.1) s)
  have hg : g ∈ W := W.sub_mem hf (hW _ f hf)
  let v : J → W := fun c =>
    ⟨fun s => g (act (Equiv.swap b.1 c.1.1) s), hW _ g hg⟩
  let δ := f (starRow T b)-f (starRow T a)
  have hδ : δ ≠ 0 := sub_ne_zero.mpr hab.symm
  have hba : b ≠ a := by intro h; subst b; exact hab rfl
  have he (c j : J) : (v c).1 (starRow T j.1) = if j = c then δ else 0 := by
    dsimp only [v, g]
    rw [act_star_swap, act_star_swap]
    by_cases hjc : j = c
    · subst j
      simp only [Equiv.swap_apply_right, Equiv.swap_apply_left, if_pos rfl]
      rfl
    · have hne : j.1 ≠ c.1 := fun hh => hjc (Subtype.ext hh)
      rw [if_neg hjc]
      by_cases hjb : j.1 = b
      · rw [hjb, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne c.2 (by intro hh; exact hne (hjb.trans hh.symm))]
        exact sub_self _
      · rw [Equiv.swap_apply_of_ne_of_ne hjb hne,
          Equiv.swap_apply_of_ne_of_ne j.2 hjb]
        exact sub_self _
  have hli : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    have hev := congrArg (fun z : W => z.1 (starRow T j.1)) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at hev
    have hcj : c j * δ = 0 := by
      rw [Finset.sum_eq_single j] at hev
      · simpa only [he, ite_true] using hev
      · intro k _ hkj
        rw [he, if_neg hkj.symm, mul_zero]
      · simp
    exact (mul_eq_zero.mp hcj).resolve_right hδ
  exact hli.fintype_card_le_finrank

def starCut {w : ℕ} (T : Finset V) (hT : T.card+1=w) (c : {v // v ∉ T}) :
    Slice V w := ⟨insert c.1 T, (Finset.card_insert_of_notMem c.2).trans hT⟩

lemma act_starCut_swap {w : ℕ} (T : Finset V) (hT : T.card+1=w)
    (a b c : {v // v ∉ T}) :
    act (Equiv.swap a.1 b.1) (starCut T hT c) = starCut T hT (Equiv.swap a b c) := by
  subst w
  exact act_star_swap T a b c

lemma star_multiplicity_of_card {w : ℕ} (T : Finset V) (hT : T.card+1=w)
    (W : Submodule ℝ (Slice V w → ℝ))
    (hW : PermutationStable W) (f : Slice V w → ℝ) (hf : f ∈ W)
    (a b : {v // v ∉ T}) (hab : f (starCut T hT a) ≠ f (starCut T hT b)) :
    Fintype.card V-w ≤ Module.finrank ℝ W := by
  have hc : Fintype.card {c : {v // v ∉ T} // c ≠ a} = Fintype.card V-w := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
    simp only [Fintype.card_coe, Fintype.card_unique]
    omega
  rw [← hc]
  subst w
  exact star_multiplicity T W hW f hf a b hab

/-- Every permutation-stable subspace containing a nonconstant function has
dimension at least the size of the complement of a row. -/
theorem slice_multiplicity {w : ℕ} (W : Submodule ℝ (Slice V w → ℝ))
    (hW : PermutationStable W) (f : Slice V w → ℝ) (hf : f ∈ W)
    (hnonconstant : ∃ s t, f s ≠ f t) :
    Fintype.card V-w ≤ Module.finrank ℝ W := by
  classical
  obtain ⟨a,b,s,ha,hb,hs⟩ := exists_distinguished_swap f hnonconstant
  let T := s.1.erase a
  have hT : T.card+1=w := by
    have h := Finset.card_erase_add_one ha
    exact h.trans s.2
  let aa : {v // v ∉ T} := ⟨a,Finset.notMem_erase a s.1⟩
  let bb : {v // v ∉ T} := ⟨b,fun h => hb (Finset.mem_of_mem_erase h)⟩
  have hea : starCut T hT aa = s := by
    apply Subtype.ext
    exact Finset.insert_erase ha
  have heb : act (Equiv.swap a b) s = starCut T hT bb := by
    rw [← hea]
    change act (Equiv.swap aa.1 bb.1) (starCut T hT aa) = _
    rw [act_starCut_swap, Equiv.swap_apply_left]
  exact star_multiplicity_of_card T hT W hW f hf aa bb (by
    rw [hea, ← heb]
    exact hs.symm)

#print axioms star_multiplicity
#print axioms slice_multiplicity

end PSDHighGirth.LocalChannels
