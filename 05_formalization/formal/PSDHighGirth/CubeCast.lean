import PSDHighGirth.BlockFourier

namespace PSDHighGirth.BlockFourier

def cubeCast {t u a : ℕ} (h : t = u) : Cube t a ≃ Cube u a where
  toFun y i := y (Fin.cast h.symm i)
  invFun y i := y (Fin.cast h i)
  left_inv y := by subst u; rfl
  right_inv y := by subst u; rfl

theorem degree_cubeCast {t u a D : ℕ} (h : t = u) (f : Cube t a → ℝ) :
    DegreeAtMost D (fun y => f ((cubeCast h).symm y)) ↔ DegreeAtMost D f := by
  subst u
  rfl

end PSDHighGirth.BlockFourier
