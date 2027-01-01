import PSDHighGirth.Selectors.PortMatching

namespace OddPathMatching

/-- The rank of `v` in the increasing list of all vertices other than `u`. -/
def otherRank {n : Nat} (u v : Fin n) : Nat :=
  if v.val < u.val then v.val else v.val - 1

theorem otherRank_bound {n : Nat} (hn : 2 ≤ n) (u v : Fin n) (h : u ≠ v) :
    otherRank u v ≤ n-2 := by
  have hu := u.isLt
  have hv := v.isLt
  have huv : u.val ≠ v.val := by intro he; exact h (Fin.ext he)
  unfold otherRank
  split <;> omega

theorem otherRank_injective {n : Nat} (u v w : Fin n)
    (huv : u ≠ v) (huw : u ≠ w) (h : otherRank u v = otherRank u w) : v = w := by
  have h₁ : u.val ≠ v.val := by intro he; exact huv (Fin.ext he)
  have h₂ : u.val ≠ w.val := by intro he; exact huw (Fin.ext he)
  apply Fin.ext
  unfold otherRank at h
  split at h <;> split at h <;> omega

/-- The concrete complete-graph gadget: ports at zero-based positions `2*t*j`. -/
def completeGraphPorts (n t : Nat) (hn : 2 ≤ n) (ht : 0 < t) :
    PortSystem (Fin n) (t*(n-2)) where
  Adj u v := u ≠ v
  symmetric := by intro u v huv h; exact huv h.symm
  loopless := by intro u h; exact h rfl
  port u v := t * otherRank u v
  port_bound := by
    intro u v huv
    exact Nat.mul_le_mul_left t (otherRank_bound hn u v huv)
  port_injective := by
    intro u v w huv huw he
    apply otherRank_injective u v w huv huw
    exact Nat.eq_of_mul_eq_mul_left ht he

/-- Any locally valid perfect matching of the concrete gadget projects to K_n. -/
noncomputable def completeGraphProjection (n t : Nat) (hn : 2 ≤ n) (ht : 0 < t)
    (C : ExpandedCover (completeGraphPorts n t hn ht)) :
    BaseMatching (completeGraphPorts n t hn ht) := projection C

/-- Every perfect matching of K_n has an explicit completion in the concrete gadget. -/
noncomputable def completeGraphLift (n t : Nat) (hn : 2 ≤ n) (ht : 0 < t)
    (M : BaseMatching (completeGraphPorts n t hn ht)) :
    ExpandedCover (completeGraphPorts n t hn ht) := lift M

theorem completeGraph_roundtrip (n t : Nat) (hn : 2 ≤ n) (ht : 0 < t)
    (M : BaseMatching (completeGraphPorts n t hn ht)) (u : Fin n) :
    (completeGraphProjection n t hn ht (completeGraphLift n t hn ht M)).mate u = M.mate u :=
  projection_lift M u

end OddPathMatching

#print axioms OddPathMatching.otherRank_bound
#print axioms OddPathMatching.otherRank_injective
#print axioms OddPathMatching.completeGraphPorts
#print axioms OddPathMatching.completeGraphProjection
#print axioms OddPathMatching.completeGraphLift
#print axioms OddPathMatching.completeGraph_roundtrip

