import PSDHighGirth.ParityMomentMatrix
import Mathlib.Data.Finset.SymmDiff

/-! Concrete cut algebra for a finite multigraph with distinguished edges. -/
namespace PSDHighGirth.CutParity
open scoped BigOperators symmDiff
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def cut (u v : E → V) (S : Finset V) : Finset E :=
  Finset.univ.filter fun e => (u e ∈ S ∧ v e ∉ S) ∨ (u e ∉ S ∧ v e ∈ S)

@[simp] lemma mem_cut (u v : E → V) (S : Finset V) (e : E) :
    e ∈ cut u v S ↔ (u e ∈ S ∧ v e ∉ S) ∨ (u e ∉ S ∧ v e ∈ S) := by simp [cut]

@[simp] lemma cut_empty (u v : E → V) : cut u v ∅ = ∅ := by ext e; simp
@[simp] lemma cut_univ (u v : E → V) : cut u v Finset.univ = ∅ := by ext e; simp

@[simp] lemma cut_compl (u v : E → V) (S : Finset V) : cut u v Sᶜ = cut u v S := by
  ext e
  simp only [mem_cut, Finset.mem_compl, not_not]
  tauto

lemma cut_symmDiff (u v : E → V) (S T : Finset V) :
    cut u v (S ∆ T) = cut u v S ∆ cut u v T := by
  ext e
  simp only [mem_cut, Finset.mem_symmDiff]
  tauto

lemma card_symmDiff_le {A : Type*} [DecidableEq A] (S T : Finset A) :
    (S ∆ T).card ≤ S.card + T.card :=
  (Finset.card_le_card Finset.symmDiff_subset_union).trans (Finset.card_union_le S T)

def Expands (u v : E → V) : Prop :=
  ∀ S : Finset V, min S.card (Fintype.card V - S.card) ≤ (cut u v S).card

lemma empty_cut_of_small (u v : E → V) (hexp : Expands u v) (S : Finset V)
    (hc : cut u v S = ∅) (hs : S.card < Fintype.card V) : S = ∅ := by
  have h := hexp S
  rw [hc] at h
  simp only [Finset.card_empty] at h
  apply Finset.card_eq_zero.mp
  omega

lemma equal_small_sides (u v : E → V) (hexp : Expands u v)
    (S T : Finset V) (hc : cut u v S = cut u v T)
    (hs : S.card + T.card < Fintype.card V) : S = T := by
  apply Finset.symmDiff_eq_empty.mp
  apply empty_cut_of_small u v hexp (S ∆ T)
  · rw [cut_symmDiff, hc]
    simp
  · exact (card_symmDiff_le S T).trans_lt hs

def IsCut (u v : E → V) (F : Finset E) : Prop := ∃ S : Finset V, cut u v S = F

lemma exists_small_side (u v : E → V) (hexp : Expands u v)
    (F : Finset E) {q : ℕ} (hc : IsCut u v F) (hF : F.card ≤ q) :
    ∃ S : Finset V, cut u v S = F ∧ S.card ≤ q := by
  obtain ⟨S, hS⟩ := hc
  have h := hexp S
  rw [hS] at h
  have hm : min S.card (Fintype.card V - S.card) ≤ q := h.trans hF
  rcases min_le_iff.mp hm with hs | hs
  · exact ⟨S, hS, hs⟩
  · refine ⟨Sᶜ, by simpa using hS, ?_⟩
    simpa only [Finset.card_compl] using hs

noncomputable def smallSide (u v : E → V) (F : Finset E) (q : ℕ) : Finset V :=
  if h : ∃ S : Finset V, cut u v S = F ∧ S.card ≤ q then Classical.choose h else ∅

lemma smallSide_spec (u v : E → V) (hexp : Expands u v)
    (F : Finset E) {q : ℕ} (hc : IsCut u v F) (hF : F.card ≤ q) :
    cut u v (smallSide u v F q) = F ∧ (smallSide u v F q).card ≤ q := by
  classical
  have h := exists_small_side u v hexp F hc hF
  simp only [smallSide, dif_pos h]
  exact Classical.choose_spec h

noncomputable def sign (σ : V → ℝ) (S : Finset V) : ℝ := ∏ x ∈ S, σ x

lemma sign_sq (σ : V → ℝ) (hσ : ∀ v, σ v ^ 2 = 1) (S : Finset V) : sign σ S ^ 2 = 1 := by
  simp [sign, ← Finset.prod_pow, hσ]

@[simp] lemma sign_empty (σ : V → ℝ) : sign σ ∅ = 1 := by simp [sign]

lemma sign_symmDiff (σ : V → ℝ) (hσ : ∀ v, σ v ^ 2 = 1) (S T : Finset V) :
    sign σ (S ∆ T) = sign σ S * sign σ T := by
  have hpoint (x : V) :
      (if x ∈ S ∆ T then σ x else 1) =
        (if x ∈ S then σ x else 1) * (if x ∈ T then σ x else 1) := by
    by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;>
      simp [Finset.mem_symmDiff, hs, ht, ← pow_two, hσ]
  calc
    _ = ∏ x : V, if x ∈ S ∆ T then σ x else 1 := (Finset.prod_ite_mem_eq _ _).symm
    _ = ∏ x : V, (if x ∈ S then σ x else 1) * (if x ∈ T then σ x else 1) :=
      Finset.prod_congr rfl (fun x _ => hpoint x)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_ite_mem_eq, Finset.prod_ite_mem_eq]; rfl

end PSDHighGirth.CutParity
