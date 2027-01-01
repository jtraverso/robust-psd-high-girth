import PSDHighGirth.ParityEdges

namespace PSDHighGirth.IncidenceSystem
set_option backward.isDefEq.respectTransparency false
open BlockFourier ParityFunctional
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {t a : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

lemma disagreements_real (φ : IncidenceEquiv t a E) (b : Fin t → Bool) (y : Cube t a) :
    (CellMatchings.disagreements φ (completedBits b y) : ℝ) =
      ∑ e, (1 - edgeSign φ b e y) / 2 := by
  unfold CellMatchings.disagreements
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro e _
  unfold edgeSign
  rw [← sign_completedBits, ← sign_completedBits]
  cases h₀ : completedBits b y (φ.symm (e,false)).1 (φ.symm (e,false)).2 <;>
    cases h₁ : completedBits b y (φ.symm (e,true)).1 (φ.symm (e,true)).2 <;>
    norm_num [h₀, h₁, bitSign, OAI.SquareRootDegree.sign]

theorem parityFunctional_disagreements (φ : IncidenceEquiv t a E)
    (hexp : CutParity.Expands (leftVertex φ) (rightVertex φ))
    (b : Fin t → Bool) (D : ℕ) (ha : 0 < a) (hD : 0 < D)
    (hsize : 6 * (a * D) < t) :
    parityFunctional (leftVertex φ) (rightVertex φ) (freeInc φ)
      (fun i => bitSign (b i)) D
      (fun y => (CellMatchings.disagreements φ (completedBits b y) : ℝ)) = 0 := by
  have heq : (fun y => (CellMatchings.disagreements φ (completedBits b y) : ℝ)) =
      ∑ e, (1/2 : ℝ) • ((fun _ : Cube t a => (1:ℝ)) - edgeSign φ b e) := by
    funext y
    rw [disagreements_real]
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [heq, map_sum]
  simp only [map_smul, map_sub,
    parityFunctional_one _ _ hexp _ _ D hsize,
    parityFunctional_edge φ hexp b D ha hD hsize, sub_self, smul_zero, Finset.sum_const_zero]

theorem parityFunctional_shifted_disagreements (φ : IncidenceEquiv t a E)
    (hexp : CutParity.Expands (leftVertex φ) (rightVertex φ))
    (b : Fin t → Bool) (D : ℕ) (ha : 0 < a) (hD : 0 < D)
    (hsize : 6 * (a * D) < t) (ε : ℝ) :
    parityFunctional (leftVertex φ) (rightVertex φ) (freeInc φ)
      (fun i => bitSign (b i)) D
      (fun y => (CellMatchings.disagreements φ (completedBits b y) : ℝ) - ε) = -ε := by
  have heq : (fun y => (CellMatchings.disagreements φ (completedBits b y) : ℝ) - ε) =
      (fun y => (CellMatchings.disagreements φ (completedBits b y) : ℝ)) -
        ε • (fun _ => (1:ℝ)) := by funext y; simp
  rw [heq, map_sub, map_smul, parityFunctional_disagreements φ hexp b D ha hD hsize,
    parityFunctional_one _ _ hexp _ _ D hsize]
  simp

lemma prod_edgeSign (φ : IncidenceEquiv t a E) (b : Fin t → Bool) (y : Cube t a) :
    (∏ e, edgeSign φ b e y) = ∏ i, bitSign (b i) := by
  calc
    _ = ∏ z : E × Bool, completedSign b y (φ.symm z).1 (φ.symm z).2 := by
      rw [Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro e _
      simp [edgeSign, mul_comm]
    _ = ∏ z : Fin t × Fin (a+1), completedSign b y z.1 z.2 :=
      φ.symm.prod_comp (fun z => completedSign b y z.1 z.2)
    _ = _ := by
      rw [Fintype.prod_prod_type]
      simp only [completedSign_product]

theorem disagreements_pos (φ : IncidenceEquiv t a E) (b : Fin t → Bool)
    (hb : (∏ i, bitSign (b i)) = -1) (y : Cube t a) :
    0 < CellMatchings.disagreements φ (completedBits b y) := by
  by_contra hn
  have hz : CellMatchings.disagreements φ (completedBits b y) = 0 := by omega
  have he (e : E) : edgeSign φ b e y = 1 := by
    have h := Finset.single_le_sum (fun e (_ : e ∈ (Finset.univ : Finset E)) =>
      Nat.zero_le (if completedBits b y (φ.symm (e,false)).1 (φ.symm (e,false)).2 ≠
        completedBits b y (φ.symm (e,true)).1 (φ.symm (e,true)).2 then 1 else 0))
      (Finset.mem_univ e)
    change (if _ then 1 else 0) ≤ CellMatchings.disagreements φ (completedBits b y) at h
    rw [hz] at h
    have heq : completedBits b y (φ.symm (e,false)).1 (φ.symm (e,false)).2 =
        completedBits b y (φ.symm (e,true)).1 (φ.symm (e,true)).2 := by
      split_ifs at h with hne
      · omega
      · exact not_ne_iff.mp hne
    unfold edgeSign
    rw [← sign_completedBits, ← sign_completedBits, heq, ← pow_two]
    exact bitSign_sq _
  have hprod := (prod_edgeSign φ b y).trans hb
  simp only [he, Finset.prod_const_one] at hprod
  norm_num at hprod

end PSDHighGirth.IncidenceSystem
