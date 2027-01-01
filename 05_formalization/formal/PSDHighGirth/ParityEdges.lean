import PSDHighGirth.ParityIncidences

namespace PSDHighGirth.IncidenceSystem
set_option backward.isDefEq.respectTransparency false
open BlockFourier IncidenceFourier ParityFunctional
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {t a : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

noncomputable def edgeSign (φ : IncidenceEquiv t a E) (b : Fin t → Bool)
    (e : E) (y : Cube t a) : ℝ :=
  completedSign b y (φ.symm (e,false)).1 (φ.symm (e,false)).2 *
  completedSign b y (φ.symm (e,true)).1 (φ.symm (e,true)).2

lemma fullCharacter_edge (φ : IncidenceEquiv t a E) (b : Fin t → Bool)
    (e : E) (y : Cube t a) : fullCharacter b (edgePattern φ e) y = edgeSign φ b e y := by
  let f : E × Bool → ℝ := fun z =>
    if z.1 = e then completedSign b y (φ.symm z).1 (φ.symm z).2 else 1
  calc
    _ = ∏ z : Fin t × Fin (a+1), f (φ z) := by
      rw [Fintype.prod_prod_type]
      simp [fullCharacter, edgePattern, f, Equiv.symm_apply_apply, fullInc]
    _ = ∏ z : E × Bool, f z := φ.prod_comp f
    _ = _ := by
      rw [Fintype.prod_prod_type]
      simp only [f, Fintype.prod_bool]
      rw [Finset.prod_mul_distrib]
      simp [edgeSign, mul_comm]

lemma edgePattern_vertex (φ : IncidenceEquiv t a E) (e : E)
    (i : Fin t) (j : Fin (a+1)) (h : edgePattern φ e i j = true) :
    i = leftVertex φ e ∨ i = rightVertex φ e := by
  have he : (φ (i,j)).1 = e := of_decide_eq_true h
  have hr : φ.symm (e, (φ (i,j)).2) = (i,j) := by
    rw [← he]
    exact φ.symm_apply_apply (i,j)
  cases hb : (φ (i,j)).2
  · left
    simpa only [hb, leftVertex] using (congrArg Prod.fst hr).symm
  · right
    simpa only [hb, rightVertex] using (congrArg Prod.fst hr).symm

lemma lastSet_edge_card (φ : IncidenceEquiv t a E) (e : E) :
    (lastSet (edgePattern φ e)).card ≤ 2 := by
  have hs : lastSet (edgePattern φ e) ⊆ {leftVertex φ e, rightVertex φ e} := by
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    simpa using edgePattern_vertex φ e i (Fin.last a) hi'
  exact (Finset.card_le_card hs).trans (by
    by_cases he : leftVertex φ e = rightVertex φ e <;> simp [he])

lemma freePattern_edge_degree (φ : IncidenceEquiv t a E) (e : E) :
    blockDegree (freePattern (edgePattern φ e)) ≤ 2 := by
  have hs : (Finset.univ.filter fun i => ∃ j, freePattern (edgePattern φ e) i j = true) ⊆
      {leftVertex φ e, rightVertex φ e} := by
    intro i hi
    obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hi).2
    have hor : edgePattern φ e i j.castSucc = true ∨ edgePattern φ e i (Fin.last a) = true := by
      cases h₀ : edgePattern φ e i j.castSucc <;>
        cases h₁ : edgePattern φ e i (Fin.last a) <;> simp_all [freePattern]
    rcases hor with h | h
    · simpa using edgePattern_vertex φ e i j.castSucc h
    · simpa using edgePattern_vertex φ e i (Fin.last a) h
  exact (Finset.card_le_card hs).trans (by
    by_cases he : leftVertex φ e = rightVertex φ e <;> simp [he])

theorem parityFunctional_edge (φ : IncidenceEquiv t a E)
    (hexp : CutParity.Expands (leftVertex φ) (rightVertex φ))
    (b : Fin t → Bool) (D : ℕ) (ha : 0 < a) (hD : 0 < D)
    (hsize : 6 * (a * D) < t) (e : E) :
    parityFunctional (leftVertex φ) (rightVertex φ) (freeInc φ)
      (fun i => bitSign (b i)) D (edgeSign φ b e) = 1 := by
  have heq : edgeSign φ b e = fun y =>
      CutParity.sign (fun i => bitSign (b i)) (lastSet (edgePattern φ e)) *
        character (freePattern (edgePattern φ e)) y := by
    funext y
    rw [← fullCharacter_edge, fullCharacter_eq]
  rw [heq]
  apply parityFunctional_signed_character _ _ hexp _ _ (fun i => bitSign_sq (b i)) D hsize
  · exact (freePattern_edge_degree φ e).trans (by omega)
  · exact (edgePattern_free_image φ e).symm
  · have h := lastSet_edge_card φ e
    have hp := Nat.mul_pos ha hD
    omega

end PSDHighGirth.IncidenceSystem
