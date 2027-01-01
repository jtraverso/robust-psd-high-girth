import PSDHighGirth.UpstreamImports
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace PSDHighGirth.EnvironmentSmoke

theorem finset_univ_card (n : ℕ) :
    (Finset.univ : Finset (Fin n)).card = n := by
  simp

#check Matrix.PosSemidef
#check SimpleGraph
#print axioms finset_univ_card

end PSDHighGirth.EnvironmentSmoke
