import PSDHighGirth.Graph.CycleReservoir

namespace PSDHighGirth.Graph

open SimpleGraph

universe u
variable {V : Type u}

/-- A potential varying by at most one along every edge gives a lower bound
on the length of every actual walk. -/
theorem potential_le_add_walk_length (G : SimpleGraph V) (f : V → ℕ)
    (hf : ∀ x y, G.Adj x y → f x ≤ f y + 1)
    {x y : V} (p : G.Walk x y) : f x ≤ f y + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
      have hs := hf _ _ h
      simp only [Walk.length_cons]
      omega

def cycleHeight {n : ℕ} (v : Fin n) : ℕ := min v.val (n - v.val)

set_option backward.isDefEq.respectTransparency false in
theorem cycleHeight_step {n : ℕ} (u v : Fin (n + 2)) (h : u = v + 1) :
    cycleHeight u ≤ cycleHeight v + 1 ∧ cycleHeight v ≤ cycleHeight u + 1 := by
  have heq := congrArg Fin.val h
  rw [Fin.val_add_eq_ite] at heq
  simp only [Fin.val_one] at heq
  have hu := u.isLt
  have hv := v.isLt
  split_ifs at heq with hwrap
  · have hvlast : v.val + 1 = n + 2 := by omega
    have hu0 : u.val = 0 := by omega
    have hvrem : n + 2 - v.val = 1 := by omega
    simpa only [cycleHeight, hu0, hvrem, zero_min, Nat.zero_le, true_and, zero_add]
      using (Nat.min_le_right v.val 1)
  · have hsucc : u.val = v.val + 1 := heq
    have hrem : n + 2 - v.val = (n + 2 - u.val) + 1 := by omega
    have hrem' : n + 2 - v.val = (n + 2 - (v.val + 1)) + 1 := by omega
    simp only [cycleHeight, hsucc, hrem']
    by_cases hsmall : v.val ≤ n + 2 - (v.val + 1)
    · have h₁ : v.val ≤ (n + 2 - (v.val + 1)) + 1 := by omega
      rw [Nat.min_eq_left h₁]
      constructor
      · exact Nat.min_le_left _ _
      · have hh := Nat.le_min.mpr ⟨(show v.val ≤ v.val + 1 by omega), hsmall⟩
        omega
    · have h₁ : n + 2 - (v.val + 1) ≤ v.val + 1 := by omega
      have h₂ : n + 2 - (v.val + 1) + 1 ≤ v.val := by omega
      rw [Nat.min_eq_right h₁, Nat.min_eq_right h₂]
      omega

theorem cycleHeight_adj {n : ℕ} (u v : Fin (n + 2))
    (h : (cycleGraph (n + 2)).Adj u v) : cycleHeight u ≤ cycleHeight v + 1 := by
  rcases cycleGraph_adj.mp h with h | h
  · have hu : u = v + 1 := by rw [sub_eq_iff_eq_add] at h; simpa [add_comm] using h
    exact (cycleHeight_step u v hu).1
  · have hv : v = u + 1 := by rw [sub_eq_iff_eq_add] at h; simpa [add_comm] using h
    exact (cycleHeight_step v u hv).2

theorem cycleHeight_walk_bound {n : ℕ} {u v : Fin (n + 2)}
    (p : (cycleGraph (n + 2)).Walk u v) : cycleHeight u ≤ cycleHeight v + p.length :=
  potential_le_add_walk_length _ cycleHeight cycleHeight_adj p

end PSDHighGirth.Graph

#print axioms PSDHighGirth.Graph.cycleHeight_walk_bound
