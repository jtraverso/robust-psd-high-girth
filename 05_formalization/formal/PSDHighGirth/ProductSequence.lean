import PSDHighGirth.ProductSupport

namespace PSDHighGirth.ProductSquareSmoothing
open ProductCubeSmoothing
open scoped BigOperators
variable {Y : Type} [Fintype Y] {θ : ℝ}

def channelList : {t : ℕ} → (Fin t → Channel Y θ) → List (Channel Y θ)
  | 0, _ => []
  | _+1, C => C 0 :: channelList (fun i => C i.succ)

@[simp] lemma channelList_length {t : ℕ} (C : Fin t → Channel Y θ) :
    (channelList C).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [channelList, List.length_cons, ih]

def sequenceInputs : {t : ℕ} → (C : Fin t → Channel Y θ) →
    Inputs (channelList C) ≃ (∀ i, (C i).X)
  | 0, _ => {
      toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => PUnit.unit
      left_inv := fun x => by
        change (PUnit.unit : PUnit) = x
        exact Subsingleton.elim _ _
      right_inv := fun _ => funext fun i => Fin.elim0 i }
  | _+1, C => (Equiv.prodCongr (Equiv.refl (C 0).X)
      (sequenceInputs (fun i => C i.succ))).trans (Fin.consEquiv (fun i => (C i).X))

def sequenceParameters : {t : ℕ} → (C : Fin t → Channel Y θ) →
    Parameters (channelList C) ≃ (∀ i, (C i).M)
  | 0, _ => {
      toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => PUnit.unit
      left_inv := fun x => by
        change (PUnit.unit : PUnit) = x
        exact Subsingleton.elim _ _
      right_inv := fun _ => funext fun i => Fin.elim0 i }
  | _+1, C => (Equiv.prodCongr (Equiv.refl (C 0).M)
      (sequenceParameters (fun i => C i.succ))).trans (Fin.consEquiv (fun i => (C i).M))

def sequencePoints : {t : ℕ} → (C : Fin t → Channel Y θ) →
    Points (channelList C) ≃ (Fin t → Y)
  | 0, _ => {
      toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => PUnit.unit
      left_inv := fun x => by
        change (PUnit.unit : PUnit) = x
        exact Subsingleton.elim _ _
      right_inv := fun _ => funext fun i => Fin.elim0 i }
  | t+1, C => ((Equiv.prodComm (Points (channelList (fun i => C i.succ))) Y).trans
      (Equiv.prodCongr (Equiv.refl Y) (sequencePoints (fun i => C i.succ)))).trans
        (Fin.consEquiv (fun _ : Fin (t+1) => Y))

theorem productWeight_sequence {t : ℕ} (C : Fin t → Channel Y θ)
    (m : ∀ i, (C i).M) (y : Fin t → Y) (x : ∀ i, (C i).X) :
    productWeight (channelList C) ((sequenceParameters C).symm m)
      ((sequencePoints C).symm y) ((sequenceInputs C).symm x) =
      ∏ i, (C i).π (m i) (y i) (x i) := by
  induction t with
  | zero => simp [channelList, productWeight]
  | succ t ih =>
    change (C 0).π (m 0) (y 0) (x 0) *
      productWeight (channelList (fun i => C i.succ))
        ((sequenceParameters (fun i => C i.succ)).symm (fun i => m i.succ))
        ((sequencePoints (fun i => C i.succ)).symm (fun i => y i.succ))
        ((sequenceInputs (fun i => C i.succ)).symm (fun i => x i.succ)) = _
    rw [ih, Fin.prod_univ_succ]

theorem productWeight_sequence_support {t : ℕ} (C : Fin t → Channel Y θ)
    (m : Parameters (channelList C)) (y : Points (channelList C)) (x : Inputs (channelList C))
    (hx : productWeight (channelList C) m y x ≠ 0) (i : Fin t) :
    (C i).π (sequenceParameters C m i) (sequencePoints C y i) (sequenceInputs C x i) ≠ 0 := by
  have he := productWeight_sequence C (sequenceParameters C m) (sequencePoints C y) (sequenceInputs C x)
  simp only [Equiv.symm_apply_apply] at he
  rw [he] at hx
  exact (Finset.prod_ne_zero_iff.mp hx) i (Finset.mem_univ i)

theorem sequencePoints_apply {t : ℕ} (C : Fin t → Channel Y θ)
    (p : Points (channelList C)) (i : Fin t) :
    sequencePoints C p i = pointEquiv (channelList C) p
      ⟨i.val, by rw [channelList_length]; exact i.isLt⟩ := by
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih (fun k => C k.succ) p.1 j

end PSDHighGirth.ProductSquareSmoothing
