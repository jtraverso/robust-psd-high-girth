import PSDHighGirth.ParityFunctional
import Mathlib.Algebra.CharP.Two

/-! An incidence equivalence realizes a regular multigraph and its parity patterns. -/
namespace PSDHighGirth.IncidenceSystem
open BlockFourier IncidenceFourier
open scoped BigOperators symmDiff
variable {t a : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

abbrev IncidenceEquiv (t a : ℕ) (E : Type*) := (Fin t × Fin (a + 1)) ≃ (E × Bool)

def leftVertex (φ : IncidenceEquiv t a E) (e : E) : Fin t := (φ.symm (e, false)).1
def rightVertex (φ : IncidenceEquiv t a E) (e : E) : Fin t := (φ.symm (e, true)).1
def fullInc (φ : IncidenceEquiv t a E) (z : Fin t × Fin (a + 1)) : E := (φ z).1
def freeInc (φ : IncidenceEquiv t a E) (z : Fin t × Fin a) : E := (φ (z.1, z.2.castSucc)).1

def edgePattern (φ : IncidenceEquiv t a E) (e : E) : Cube t (a + 1) :=
  fun i j => decide (fullInc φ (i,j) = e)

def vertexMask (q : Cube t (a + 1)) : Cube t (a + 1) := fun i _ => q i (Fin.last a)

def freePattern (q : Cube t (a + 1)) : Cube t a :=
  fun i j => Bool.xor (q i j.castSucc) (q i (Fin.last a))

def lastSet (q : Cube t (a + 1)) : Finset (Fin t) :=
  Finset.univ.filter fun i => q i (Fin.last a) = true

lemma parity_via_equiv (φ : IncidenceEquiv t a E) (q : Cube t (a + 1)) (e : E) :
    edgeParity (fullInc φ) q e =
      bit (q (φ.symm (e, false)).1 (φ.symm (e, false)).2) +
      bit (q (φ.symm (e, true)).1 (φ.symm (e, true)).2) := by
  let f : E × Bool → ZMod 2 := fun z =>
    if z.1 = e then bit (q (φ.symm z).1 (φ.symm z).2) else 0
  calc
    _ = ∑ z : Fin t × Fin (a + 1), f (φ z) := by
      rw [Fintype.sum_prod_type]
      simp only [f, Equiv.symm_apply_apply, fullInc, edgeParity]
      rfl
    _ = ∑ z : E × Bool, f z := φ.sum_comp f
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [f, ← ite_add_zero, add_comm]

lemma edgePattern_image_empty (φ : IncidenceEquiv t a E) (e : E) :
    edgeImage (fullInc φ) (edgePattern φ e) = ∅ := by
  ext e'
  rw [mem_edgeImage, parity_via_equiv]
  change bit (decide ((φ (φ.symm (e', false))).1 = e)) +
    bit (decide ((φ (φ.symm (e', true))).1 = e)) ≠ 0 ↔ e' ∈ (∅ : Finset E)
  simp only [Equiv.apply_symm_apply]
  simp [CharTwo.add_self_eq_zero]

lemma bit_add_nonzero (b c : Bool) :
    bit b + bit c ≠ 0 ↔ (b = true ∧ c ≠ true) ∨ (b ≠ true ∧ c = true) := by
  cases b <;> cases c <;> decide

lemma vertexMask_image (φ : IncidenceEquiv t a E) (q : Cube t (a + 1)) :
    edgeImage (fullInc φ) (vertexMask q) = CutParity.cut (leftVertex φ) (rightVertex φ) (lastSet q) := by
  ext e
  rw [mem_edgeImage, parity_via_equiv, CutParity.mem_cut]
  simp only [vertexMask, lastSet, Finset.mem_filter, Finset.mem_univ, true_and,
    leftVertex, rightVertex, bit_add_nonzero]

lemma freePattern_image (φ : IncidenceEquiv t a E) (q : Cube t (a + 1)) :
    edgeImage (freeInc φ) (freePattern q) =
      edgeImage (fullInc φ) q ∆ CutParity.cut (leftVertex φ) (rightVertex φ) (lastSet q) := by
  have heq : edgeImage (freeInc φ) (freePattern q) =
      edgeImage (fullInc φ) (BlockFourier.xor q (vertexMask q)) := by
    ext e
    simp only [mem_edgeImage]
    suffices edgeParity (freeInc φ) (freePattern q) e =
        edgeParity (fullInc φ) (BlockFourier.xor q (vertexMask q)) e by rw [this]
    unfold edgeParity
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_castSucc]
    simp [freeInc, fullInc, freePattern, BlockFourier.xor, vertexMask, bit]
  rw [heq, edgeImage_xor, vertexMask_image]

theorem edgePattern_free_image (φ : IncidenceEquiv t a E) (e : E) :
    edgeImage (freeInc φ) (freePattern (edgePattern φ e)) =
      CutParity.cut (leftVertex φ) (rightVertex φ) (lastSet (edgePattern φ e)) := by
  rw [freePattern_image, edgePattern_image_empty]
  simp

end PSDHighGirth.IncidenceSystem
