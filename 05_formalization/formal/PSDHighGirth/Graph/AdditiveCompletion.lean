import PSDHighGirth.Graph.CubicCompletion
import PSDHighGirth.Graph.TwoBridgeConnectivity
import PSDHighGirth.Graph.TwoBridgeDegree
import PSDHighGirth.Graph.CycleMatching

namespace PSDHighGirth.Graph

open SimpleGraph

universe u
variable {V : Type u}

theorem cycleGraph_degree_of_three_le (n : ℕ) (hn : 3 ≤ n) :
    ∀ v : Fin n, (cycleGraph n).degree v = 2 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  have heq : n = k + 3 := by omega
  clear hk
  subst n
  intro v
  simpa only [← SimpleGraph.ncard_neighborSet] using (cycleGraph_degree_three_le (v := v))

theorem cycleGraph_girth_of_three_le (n : ℕ) (hn : 3 ≤ n) :
    GirthAtLeast (cycleGraph n) n := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  have heq : n = k + 3 := by omega
  clear hk
  subst n
  exact cycleGraph_girthAtLeast k

theorem cycleGraph_connected_of_three_le (n : ℕ) (hn : 3 ≤ n) :
    (cycleGraph n).Connected := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  have heq : n = k + 3 := by omega
  clear hk
  subst n
  exact cycleGraph_connected

theorem cycleGraph_deleted_connected_of_three_le (n : ℕ) (hn : 3 ≤ n) (v : Fin n) :
    ((cycleGraph n).induce {x | x ≠ v}).Connected := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  have heq : n = k + 3 := by omega
  clear hk
  subst n
  exact cycleGraph_vertex_deleted_connected k v

theorem cycleHeight_adj_of_two_le (n : ℕ) (hn : 2 ≤ n) :
    ∀ x y : Fin n, (cycleGraph n).Adj x y → cycleHeight x ≤ cycleHeight y + 1 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  have heq : n = k + 2 := by omega
  clear hk
  subst n
  exact cycleHeight_adj

theorem two_pow_split (g : ℕ) (hg : 1 ≤ g) : 2 ^ g = 2 * 2 ^ (g - 1) := by
  have heq : g = (g - 1) + 1 := by omega
  conv_lhs => rw [heq, pow_succ]
  exact Nat.mul_comm _ _

def exteriorPortZero (g : ℕ) : Fin (2 ^ g) := ⟨0, Nat.two_pow_pos g⟩

def exteriorPortHalf (g : ℕ) (hg : 1 ≤ g) : Fin (2 ^ g) :=
  ⟨2 ^ (g - 1), by have h := two_pow_split g hg; have hp := Nat.two_pow_pos (g - 1); omega⟩

theorem exterior_ports_ne (g : ℕ) (hg : 1 ≤ g) :
    exteriorPortZero g ≠ exteriorPortHalf g hg := by
  intro h
  have hh := congrArg Fin.val h
  have hp := Nat.two_pow_pos (g - 1)
  simp only [exteriorPortZero, exteriorPortHalf] at hh
  omega

theorem exterior_height_zero (g : ℕ) : cycleHeight (exteriorPortZero g) = 0 := by
  simp [cycleHeight, exteriorPortZero]

theorem exterior_height_half (g : ℕ) (hg : 1 ≤ g) :
    cycleHeight (exteriorPortHalf g hg) = 2 ^ (g - 1) := by
  have h := two_pow_split g hg
  have hh : 2 ^ g - 2 ^ (g - 1) = 2 ^ (g - 1) := by omega
  simp [cycleHeight, exteriorPortHalf, hh]

/-- The protected graph is the original core, a fresh 2^g-cycle, and two links
to opposite cycle vertices. -/
def exteriorProtectedGraph (G : SimpleGraph V) (a b : V) (g : ℕ) (hg : 1 ≤ g) :
    SimpleGraph (V ⊕ Fin (2 ^ g)) :=
  twoBridgeGraph G (cycleGraph (2 ^ g)) a b (exteriorPortZero g) (exteriorPortHalf g hg)

variable [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

/-- Additive cubic completion: the host has exactly |V|+2^g vertices, contains
the concrete core-cycle graph, has girth at least g, and remains connected after
deleting any vertex. No cubic host or augmentation invariant is an input. -/
theorem exists_additive_cubic_completion (G : SimpleGraph V) (a b : V) (g : ℕ) (hg : 4 ≤ g)
    (hab : a ≠ b) (ha : G.degree a = 2) (hb : G.degree b = 2)
    (hdeg : ∀ v, G.degree v = 2 ∨ G.degree v = 3)
    (hEven : Even (Fintype.card V)) (hGirth : GirthAtLeast G g)
    (hConn : G.Connected) (hDeleted : ∀ v, (G.induce {x | x ≠ v}).Connected) :
    ∃ H : SimpleGraph (V ⊕ Fin (2 ^ g)),
      exteriorProtectedGraph G a b g (by omega) ≤ H ∧
      (∀ v, H.degree v = 3) ∧ GirthAtLeast H g ∧
      (∀ v, (H.induce {x | x ≠ v}).Connected) := by
  classical
  have hg1 : 1 ≤ g := by omega
  let B := exteriorProtectedGraph G a b g hg1
  let p := exteriorPortZero g
  let q := exteriorPortHalf g hg1
  have hpq : p ≠ q := exterior_ports_ne g hg1
  have hpower : g < 2 ^ g := Nat.lt_two_pow_self
  have hm3 : 3 ≤ 2 ^ g := by omega
  have hcycleDeg := cycleGraph_degree_of_three_le (2 ^ g) hm3
  have hBdeg : ∀ v, B.degree v = 2 ∨ B.degree v = 3 := by
    intro v
    simp only [← SimpleGraph.ncard_neighborSet]
    have h := twoBridgeGraph_degree_two_or_three G (cycleGraph (2 ^ g)) a b p q hab hpq
      hdeg (by intro x; simpa only [← SimpleGraph.ncard_neighborSet] using hcycleDeg x) ha hb v
    simpa only [B, exteriorProtectedGraph, p, q, ← SimpleGraph.ncard_neighborSet] using h
  have hBGirth : GirthAtLeast B g := by
    apply girthAtLeast_twoBridgeGraph G (cycleGraph (2 ^ g)) a b p q g (by omega) hGirth
      (f := cycleHeight)
    · intro v walk hw
      exact (by omega : g ≤ 2 ^ g).trans (cycleGraph_girth_of_three_le _ hm3 v walk hw)
    · exact cycleHeight_adj_of_two_le _ (by omega)
    · exact exterior_height_zero g
    · rw [exterior_height_half g hg1]
      exact (show g - 1 < 2 ^ (g - 1) from Nat.lt_two_pow_self).le
  have hBConn : ∀ v, (B.induce {x | x ≠ v}).Connected :=
    twoBridgeGraph_vertex_deleted_connected G (cycleGraph (2 ^ g)) a b p q hab hpq hConn
      (cycleGraph_connected_of_three_le _ hm3) hDeleted
      (cycleGraph_deleted_connected_of_three_le _ hm3)
  let C : Finset (V ⊕ Fin (2 ^ g)) := Finset.univ.image Sum.inr
  have hC : C.card = 2 ^ g := by
    dsimp only [C]
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  have hCdeg : ∀ w ∈ C, w ≠ Sum.inr p → w ≠ Sum.inr q → B.degree w = 2 := by
    intro w hw hwp hwq
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hw
    have hzp : z ≠ p := fun h => hwp (congrArg Sum.inr h)
    have hzq : z ≠ q := fun h => hwq (congrArg Sum.inr h)
    have hd := twoBridgeGraph_degree_inr G (cycleGraph (2 ^ g)) a b p q hpq z
    have hc := hcycleDeg z
    simp only [← SimpleGraph.ncard_neighborSet] at hd hc ⊢
    simpa only [B, exteriorProtectedGraph, p, q, hc, hzp, hzq, or_self,
      ite_false, Nat.add_zero] using hd
  have hNEven : Even (Fintype.card (V ⊕ Fin (2 ^ g))) := by
    have hPowEven : Even (2 ^ g) := ⟨2 ^ (g - 1), by have h := two_pow_split g hg1; omega⟩
    simpa only [Fintype.card_sum, Fintype.card_fin] using hEven.add hPowEven
  exact exists_cubic_two_connected_extension_of_reservoir B g hg C (Sum.inr p) (Sum.inr q)
    (by intro v; simpa only [← SimpleGraph.ncard_neighborSet] using hBdeg v)
    hNEven hBGirth hC
    (by intro w hw hwp hwq; simpa only [← SimpleGraph.ncard_neighborSet] using hCdeg w hw hwp hwq)
    hBConn

omit [DecidableEq V] in
theorem additive_completion_order (g : ℕ) :
    Fintype.card (V ⊕ Fin (2 ^ g)) = Fintype.card V + 2 ^ g := by
  simp only [Fintype.card_sum, Fintype.card_fin]

end PSDHighGirth.Graph

#print axioms PSDHighGirth.Graph.exists_additive_cubic_completion
#print axioms PSDHighGirth.Graph.additive_completion_order
