import PSDHighGirth.ProductSquareSmoothing
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic

namespace PSDHighGirth.ProductSquareSmoothing
variable {Y : Type} [Fintype Y] {θ : ℝ}

def inputEquiv : (Cs : List (Channel Y θ)) →
    Inputs Cs ≃ (∀ i : Fin Cs.length, (Cs.get i).X)
  | [] => {
      toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => funext fun i => Fin.elim0 i }
  | C::Cs => (Equiv.prodCongr (Equiv.refl C.X) (inputEquiv Cs)).trans
      (Fin.consEquiv (fun i : Fin (Cs.length+1) => ((C::Cs).get i).X))

def parameterEquiv : (Cs : List (Channel Y θ)) →
    Parameters Cs ≃ (∀ i : Fin Cs.length, (Cs.get i).M)
  | [] => {
      toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => PUnit.unit
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => funext fun i => Fin.elim0 i }
  | C::Cs => (Equiv.prodCongr (Equiv.refl C.M) (parameterEquiv Cs)).trans
      (Fin.consEquiv (fun i : Fin (Cs.length+1) => ((C::Cs).get i).M))

def inputOfFnEquiv : {t : ℕ} → (C : Fin t → Channel Y θ) →
    Inputs (List.ofFn C) ≃ (∀ i, (C i).X)
  | 0, C => by
      rw [List.ofFn_zero]
      exact {
        toFun := fun _ i => Fin.elim0 i
        invFun := fun _ => PUnit.unit
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => funext fun i => Fin.elim0 i }
  | t+1, C => by
      rw [List.ofFn_succ]
      exact (Equiv.prodCongr (Equiv.refl (C 0).X)
        (inputOfFnEquiv (fun i => C i.succ))).trans
          (Fin.consEquiv (fun i => (C i).X))

def parameterOfFnEquiv : {t : ℕ} → (C : Fin t → Channel Y θ) →
    Parameters (List.ofFn C) ≃ (∀ i, (C i).M)
  | 0, C => by
      rw [List.ofFn_zero]
      exact {
        toFun := fun _ i => Fin.elim0 i
        invFun := fun _ => PUnit.unit
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => funext fun i => Fin.elim0 i }
  | t+1, C => by
      rw [List.ofFn_succ]
      exact (Equiv.prodCongr (Equiv.refl (C 0).M)
        (parameterOfFnEquiv (fun i => C i.succ))).trans
          (Fin.consEquiv (fun i => (C i).M))

def pointOfFnEquiv : {t : ℕ} → (C : Fin t → Channel Y θ) →
    Points (List.ofFn C) ≃ (Fin t → Y)
  | 0, C => by
      rw [List.ofFn_zero]
      exact {
        toFun := fun _ i => Fin.elim0 i
        invFun := fun _ => PUnit.unit
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => funext fun i => Fin.elim0 i }
  | t+1, C => by
      rw [List.ofFn_succ]
      exact ((Equiv.prodComm (Points (List.ofFn (fun i => C i.succ))) Y).trans
        (Equiv.prodCongr (Equiv.refl Y) (pointOfFnEquiv (fun i => C i.succ)))).trans
          (Fin.consEquiv (fun _ : Fin (t+1) => Y))

end PSDHighGirth.ProductSquareSmoothing
