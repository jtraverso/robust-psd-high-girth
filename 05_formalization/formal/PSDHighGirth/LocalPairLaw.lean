import PSDHighGirth.SlicePairs

noncomputable section
namespace PSDHighGirth.LocalChannels
open scoped BigOperators
open FiniteMatrixAverages

lemma template_distance {d h g w : ℕ} (y : Fin d → Bool)
    (hw : weight y+2*g=w) (z z' : Slice (Fin h) g) :
    ((templateCut y hw z).1 \ (templateCut y hw z').1).card = 2*(z.1\z'.1).card := by
  have he : (templateCut y hw z).1 \ (templateCut y hw z').1 =
      (∅ : Finset (Fin d)).disjSum ((z.1\z'.1) ×ˢ (Finset.univ : Finset Bool)) := by
    ext v
    cases v with
    | inl i => simp [templateCut, templateSet]
    | inr p => simp [templateCut, templateSet]
  rw [he]
  simp only [Finset.card_disjSum, Finset.card_empty, Finset.card_product,
    Finset.card_univ, Fintype.card_bool]
  omega

lemma slice_distance_le {V : Type*} [Fintype V] [DecidableEq V] {g : ℕ}
    (z z' : Slice V g) : (z.1\z'.1).card ≤ min g (Fintype.card V-g) := by
  apply le_min
  · exact (Finset.card_le_card Finset.sdiff_subset).trans_eq z.property
  · have hc := Finset.card_sdiff_comm (z.property.trans z'.property.symm)
    rw [hc]
    have hs : z'.1\z.1 ⊆ z.1ᶜ := by
      intro x hx
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
    have hh := Finset.card_le_card hs
    simpa only [Finset.card_compl, z.property] using hh

lemma mean_distance_indicator {V : Type*} [Fintype V] [DecidableEq V] {g : ℕ}
    (z : Slice V g) (j : ℕ) :
    mean (fun z' : Slice V g => if (z.1\z'.1).card=j then (1:ℝ) else 0) =
      (g.choose j:ℝ)*((Fintype.card V-g).choose j:ℝ)/(Fintype.card V).choose g := by
  classical
  unfold mean OAI.SquareRootDegree.average
  simp only [Finset.sum_boole]
  have hc : (Finset.univ.filter (fun z' : Slice V g => (z.1\z'.1).card=j)).card =
      g.choose j * (Fintype.card V-g).choose j := by
    rw [← Fintype.card_subtype]
    exact card_at_distance z j
  rw [hc, card_slice]
  push_cast
  ring

lemma mean_two_sample_distance {h g : ℕ} (hg : g ≤ h) (j : ℕ) :
    mean (fun z : Slice (Fin h) g => mean (fun z' : Slice (Fin h) g =>
      if (z.1\z'.1).card=j then (1:ℝ) else 0)) =
        (g.choose j:ℝ)*((h-g).choose j:ℝ)/(h.choose g:ℝ) := by
  letI := slice_nonempty (V := Fin h) (by simpa using hg)
  simp_rw [mean_distance_indicator, Fintype.card_fin]
  exact OAI.SquareRootDegree.average_const _

#print axioms template_distance
#print axioms mean_two_sample_distance
end PSDHighGirth.LocalChannels
