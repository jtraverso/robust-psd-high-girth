import PSDHighGirth.Expanders.ConstraintProbability
import Mathlib.Data.Finset.Powerset

noncomputable section
namespace PSDHighGirth.Expanders
open scoped BigOperators

variable {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω]

/-- Uniform mass on a finite sample space, used only as a finite counting ratio. -/
def density (S : Finset Ω) : ℝ := S.card / Fintype.card Ω

lemma density_nonneg (S : Finset Ω) : 0 ≤ density S := by unfold density; positivity

lemma density_mono {S T : Finset Ω} (h : S ⊆ T) : density S ≤ density T := by
  unfold density
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card h

lemma density_biUnion_le (I : Finset ι) (f : ι → Finset Ω) :
    density (I.biUnion f) ≤ ∑ i ∈ I, density (f i) := by
  unfold density
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast (Finset.card_biUnion_le : (I.biUnion f).card ≤ ∑ i ∈ I, (f i).card)

lemma exists_not_mem_of_density_lt_one [Nonempty Ω] (S : Finset Ω)
    (h : density S < 1) : ∃ ω : Ω, ω ∉ S := by
  have hc : S.card < Fintype.card Ω := by
    have hpos : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    have hh := (div_lt_one hpos).mp h
    exact_mod_cast hh
  obtain ⟨ω, _, hω⟩ := Finset.exists_mem_notMem_of_card_lt_card (t := Finset.univ)
    (by simpa using hc)
  exact ⟨ω,hω⟩

lemma density_filter_eq (p : Ω → Prop) [DecidablePred p] :
    density (Finset.univ.filter p) = (Fintype.card {ω // p ω}:ℝ) / Fintype.card Ω := by
  simp [density, Fintype.card_subtype]

/-- All exceptional source positions of cardinality at most w. -/
def exceptionPatterns (L : Finset Ω) (w : ℕ) : Finset (Finset Ω) :=
  (Finset.range (w+1)).biUnion (fun j => L.powersetCard j)

@[simp] lemma mem_exceptionPatterns (L : Finset Ω) (w : ℕ) (E : Finset Ω) :
    E ∈ exceptionPatterns L w ↔ E ⊆ L ∧ E.card ≤ w := by
  simp only [exceptionPatterns, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_powersetCard]
  constructor
  · rintro ⟨j,hj,hE,he⟩; exact ⟨hE, by omega⟩
  · rintro ⟨hE,hc⟩; exact ⟨E.card, by omega, hE, rfl⟩

lemma exceptionPatterns_card_bound (L : Finset Ω) {w : ℕ}
    (hw : 0 < w) (hL : L.card ≤ 100*w) :
    ((exceptionPatterns L w).card:ℝ) ≤ (600:ℝ)^w := by
  calc
    ((exceptionPatterns L w).card:ℝ) ≤
        ∑ j ∈ Finset.range (w+1), (L.card.choose j:ℝ) := by
      have h := Finset.card_biUnion_le (s := Finset.range (w+1))
        (t := fun j => L.powersetCard j)
      simp only [Finset.card_powersetCard] at h
      exact_mod_cast h
    _ ≤ (600:ℝ)^w := exception_patterns_bound hw hL

end PSDHighGirth.Expanders
