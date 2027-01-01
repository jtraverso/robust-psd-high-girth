import PSDHighGirth.OrbitTrace
import PSDHighGirth.LocalPairLaw
import PSDHighGirth.LocalBinomialBounds

namespace PSDHighGirth.LocalChannels

open scoped BigOperators
open FiniteMatrixAverages ChannelKernel

variable {V : Type*} [Fintype V] [DecidableEq V] {w : ℕ}

def distanceLabel (p : Slice V w × Slice V w) : Fin (w+1) :=
  ⟨(p.1.1\p.2.1).card, Nat.lt_succ_of_le
    ((Finset.card_le_card Finset.sdiff_subset).trans_eq p.1.2)⟩

lemma distanceLabel_invariant (σ : Equiv.Perm V) (x y : Slice V w) :
    distanceLabel (act σ x,act σ y)=distanceLabel (x,y) := by
  apply Fin.ext
  change ((x.1.map σ.toEmbedding)\(y.1.map σ.toEmbedding)).card = _
  rw [← Finset.map_sdiff, Finset.card_map]
  rfl

lemma distanceLabel_transitive (p q : Slice V w × Slice V w)
    (he : distanceLabel p=distanceLabel q) :
    ∃ σ : Equiv.Perm V, act σ p.1=q.1 ∧ act σ p.2=q.2 :=
  pair_transitive p.1 p.2 q.1 q.2 (congrArg Fin.val he)

lemma distanceLabel_fiber_card (j : Fin (w+1)) :
    Fintype.card {p : Slice V w × Slice V w // distanceLabel p=j} =
      Fintype.card (Slice V w) * (w.choose j.val * (Fintype.card V-w).choose j.val) := by
  classical
  let e : {p : Slice V w × Slice V w // distanceLabel p=j} ≃
      (Σ a : Slice V w, {b : Slice V w // (a.1\b.1).card=j.val}) :=
    { toFun p := ⟨p.1.1,⟨p.1.2,congrArg Fin.val p.2⟩⟩
      invFun p := ⟨(p.1,p.2.1),Fin.ext p.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [card_at_distance, Finset.sum_const, Finset.card_univ, smul_eq_mul]

def evenLabel {g h w : ℕ} (hw : 2*g ≤ w) (j : Fin (min g (h-g)+1)) : Fin (w+1) :=
  ⟨2*j.val, by have hj := j.isLt; have hm := min_le_left g (h-g); omega⟩

lemma evenLabel_injective {g h w : ℕ} (hw : 2*g ≤ w) :
    Function.Injective (evenLabel (h := h) hw) := by
  intro i j he
  apply Fin.ext
  have hv := congrArg Fin.val he
  dsimp only [evenLabel] at hv
  omega

lemma template_label_mass {d h g w : ℕ} (y : Fin d → Bool)
    (hw : weight y+2*g=w) (hg : g ≤ h) (j : Fin (min g (h-g)+1)) :
    labelMass (templateCut (h := h) y hw) distanceLabel (evenLabel (by omega) j) =
      (g.choose j.val : ℝ)*((h-g).choose j.val : ℝ)/(h.choose g : ℝ) := by
  have he (z z' : Slice (Fin h) g) :
      distanceLabel (templateCut y hw z,templateCut y hw z')=evenLabel (by omega) j ↔
        (z.1\z'.1).card=j.val := by
    rw [Fin.ext_iff]
    change ((templateCut y hw z).1\(templateCut y hw z').1).card=2*j.val ↔ _
    rw [template_distance]
    omega
  unfold labelMass
  simp only [he]
  exact mean_two_sample_distance hg j.val

lemma template_label_zero {d h g w : ℕ} (y : Fin d → Bool)
    (hw : weight y+2*g=w) (k : Fin (w+1))
    (hk : k ∉ Set.range (evenLabel (h := h) (g := g) (w := w) (by omega))) :
    labelMass (templateCut (h := h) y hw) distanceLabel k=0 := by
  have he (z z' : Slice (Fin h) g) :
      distanceLabel (templateCut y hw z,templateCut y hw z') ≠ k := by
    intro heq
    apply hk
    let j : Fin (min g (h-g)+1) :=
      ⟨(z.1\z'.1).card, Nat.lt_succ_of_le (by simpa using slice_distance_le z z')⟩
    refine ⟨j, ?_⟩
    apply Fin.ext
    have hv := congrArg Fin.val heq
    change ((templateCut y hw z).1\(templateCut y hw z').1).card=k.val at hv
    rw [template_distance] at hv
    exact hv
  unfold labelMass
  simp [he, mean, OAI.SquareRootDegree.average]

theorem channel_trace_formula {d h g w : ℕ} (y : Fin d → Bool)
    (hw : weight y+2*g=w) (hg : g ≤ h) :
    Matrix.trace (kernel (channel (h := h) y hw)*kernel (channel y hw)) =
      ((d+2*h).choose w : ℝ)/(h.choose g : ℝ)^2 *
        ∑ j ∈ Finset.range (min g (h-g)+1),
          (g.choose j : ℝ)^2*((h-g).choose j : ℝ)^2 /
            ((w.choose (2*j) : ℝ)*((d+2*h-w).choose (2*j) : ℝ)) := by
  classical
  letI := slice_nonempty (V := Fin h) (by simpa using hg)
  have hdim : Fintype.card (CellVertex d h)=d+2*h := by
    simp [CellVertex, Fintype.card_sum, Fintype.card_prod, mul_comm]
  have hs := weight_le y
  have hwN : w ≤ d+2*h := by omega
  have hN : ((d+2*h).choose w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hwN)
  have hZ : (h.choose g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hg)
  change Matrix.trace (kernel (orbitWeight (templateCut y hw))*
    kernel (orbitWeight (templateCut y hw))) = _
  rw [orbit_trace_formula (templateCut y hw) distanceLabel distanceLabel_invariant distanceLabel_transitive]
  let F (k : Fin (w+1)) : ℝ :=
    (labelMass (templateCut (h := h) y hw) distanceLabel k)^2 /
      (Fintype.card {p : Slice (CellVertex d h) w × Slice (CellVertex d h) w //
        distanceLabel p=k} : ℝ)
  have hsum : (∑ k : Fin (w+1), F k) =
      ∑ j : Fin (min g (h-g)+1), F (evenLabel (by omega) j) := by
    symm
    apply Fintype.sum_of_injective (evenLabel (by omega)) (evenLabel_injective _)
    · intro k hk
      simp only [F, template_label_zero y hw k hk, zero_pow (by decide : 2 ≠ 0), zero_div]
    · intro j; rfl
  change (Fintype.card (Slice (CellVertex d h) w) : ℝ)^2 * (∑ k, F k) = _
  rw [hsum]
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [F]
  rw [template_label_mass y hw hg, distanceLabel_fiber_card, card_slice, hdim]
  dsimp only [evenLabel]
  push_cast
  have hj := j.isLt
  have hjg : j.val ≤ g := (Nat.le_of_lt_succ hj).trans (min_le_left _ _)
  have hjh : j.val ≤ h-g := (Nat.le_of_lt_succ hj).trans (min_le_right _ _)
  have hQ₁ : (w.choose (2*j.val) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega))
  have hQ₂ : ((d+2*h-w).choose (2*j.val) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega))
  field_simp

theorem prescribed_channel_trace (r : ℕ) (b : Bool) (y : Fin 100 → Bool)
    (hr : 50 ≤ r) (hy : weight y%2=if b then 1 else 0) :
    Matrix.trace (kernel (channel (h := 2*r) y (local_parameters r hr b y hy).1) *
      kernel (channel (h := 2*r) y (local_parameters r hr b y hy).1)) =
        LocalBinomialBounds.localTrace r (pairCount r b y) (cellWeight r b) := by
  rw [channel_trace_formula y (local_parameters r hr b y hy).1 (local_parameters r hr b y hy).2]
  unfold LocalBinomialBounds.localTrace
  rw [show 100+2*(2*r)=4*r+100 by omega]

#print axioms channel_trace_formula
#print axioms prescribed_channel_trace

end PSDHighGirth.LocalChannels
