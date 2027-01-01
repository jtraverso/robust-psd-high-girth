import PSDHighGirth.IncidenceSystem
import PSDHighGirth.Expanders.Existence

namespace PSDHighGirth.IncidenceSystem
open Expanders

def permutationIncidence {l : ℕ} (π : Permutations l) :
    (Vertices l × Fin 100) ≃ (Edges l × Bool) where
  toFun z := ((z.2, if z.1.2 then (π z.2).symm z.1.1 else z.1.1), z.1.2)
  invFun z := ((if z.2 then π z.1.1 z.1.2 else z.1.2, z.2), z.1.1)
  left_inv z := by rcases z with ⟨⟨x,b⟩,j⟩; cases b <;> simp
  right_inv z := by rcases z with ⟨⟨j,x⟩,b⟩; cases b <;> simp

noncomputable def vertexEnumeration (l : ℕ) : Vertices l ≃ Fin (2*l) :=
  Fintype.equivOfCardEq (by simp [Vertices, Nat.mul_comm])

noncomputable def enumeratedIncidence {l : ℕ} (π : Permutations l) :
    IncidenceEquiv (2*l) 99 (Edges l) :=
  (Equiv.prodCongr (vertexEnumeration l).symm (Equiv.refl (Fin 100))).trans
    (permutationIncidence π)

lemma expands_reindex {V W E : Type*} [Fintype V] [Fintype W] [Fintype E]
    [DecidableEq V] [DecidableEq W] [DecidableEq E]
    (e : V ≃ W) (u v : E → V) (h : CutParity.Expands u v) :
    CutParity.Expands (e ∘ u) (e ∘ v) := by
  intro S
  let T : Finset V := S.map e.symm.toEmbedding
  have hc : T.card = S.card := Finset.card_map _
  have hcut : CutParity.cut u v T = CutParity.cut (e ∘ u) (e ∘ v) S := by
    ext z
    simp [CutParity.mem_cut, T]
  have he := h T
  rw [hc, hcut, Fintype.card_congr e] at he
  exact he

theorem exists_expanding_incidence (l : ℕ) :
    ∃ φ : IncidenceEquiv (2*l) 99 (Edges l),
      CutParity.Expands (leftVertex φ) (rightVertex φ) := by
  obtain ⟨π,hπ⟩ := exists_expanding_permutations l
  refine ⟨enumeratedIncidence π, ?_⟩
  have h := expands_reindex (vertexEnumeration l) leftEndpoint (rightEndpoint π) hπ
  convert h using 1 <;> funext e <;>
    simp [enumeratedIncidence, permutationIncidence, leftVertex, rightVertex,
      leftEndpoint, rightEndpoint]

end PSDHighGirth.IncidenceSystem
