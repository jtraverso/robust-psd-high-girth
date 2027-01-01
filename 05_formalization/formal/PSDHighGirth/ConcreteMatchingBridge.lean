import PSDHighGirth.LocalAveraging
import PSDHighGirth.MatchingRealization
import PSDHighGirth.ProductSequence
import PSDHighGirth.ParitySystem

namespace PSDHighGirth.ConcreteMatchingBridge
open LocalChannels ProductSquareSmoothing BlockFourier IncidenceSystem CellMatchings
  ShiftedMatching OAI.PerfectMatchingPSD
open scoped BigOperators
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

noncomputable def channels (θ : ℝ) (hθ : 0 < θ) (l : ℕ) :
    Fin (2*l) → Channel LocalBits θ :=
  fun i => concreteChannel θ hθ (ParitySystem.charge (2*l) i)

abbrev Vertices (θ : ℝ) (hθ : 0 < θ) (l q : ℕ) :=
  SourceVertex (Fin (2*l)) 100 (2*channelRadius θ hθ) q

theorem card_vertices (θ : ℝ) (hθ : 0 < θ) (l q : ℕ) :
    Fintype.card (Vertices θ hθ l q) = (2*l)*(100+4*channelRadius θ hθ)+2*q := by
  simp [Vertices, SourceVertex, CellVertex, Fintype.card_sum, Fintype.card_prod]
  ring

lemma localBits_eq {t : ℕ} (b : Fin t → Bool) (y : Cube t 99) (i : Fin t) :
    completedLocalBits (b i) (y i) = completedBits b y i := rfl

noncomputable def rowCut (θ : ℝ) (hθ : 0 < θ) {l q n : ℕ} (hl : 0 < l)
    (e : Vertices θ hθ l q ≃ Fin n)
    (x : Inputs (channelList (channels θ hθ l))) : OddCut n :=
  realizingCut e (sequenceInputs (channels θ hθ l) x)
    (ParitySystem.charge_cellWeight_odd (by omega) (channelRadius θ hθ))

noncomputable def columnMatching (θ : ℝ) (hθ : 0 < θ) {l q n : ℕ}
    (e : Vertices θ hθ l q ≃ Fin n)
    (m : Parameters (channelList (channels θ hθ l))) : PerfectMatching n :=
  realizingMatching e (ParitySystem.incidence l) (sequenceParameters (channels θ hθ l) m)

theorem support_crossing (θ : ℝ) (hθ : 0 < θ) {l q n : ℕ} (hl : 0 < l)
    (e : Vertices θ hθ l q ≃ Fin n)
    (m : Parameters (channelList (channels θ hθ l))) (y : Cube (2*l) 99)
    (x : Inputs (channelList (channels θ hθ l)))
    (hx : productWeight (channelList (channels θ hθ l)) m
      ((sequencePoints (channels θ hθ l)).symm y) x ≠ 0) :
    crossingCount (rowCut θ hθ hl e x).1 (columnMatching θ hθ e m) =
      CellMatchings.disagreements (ParitySystem.incidence l)
        (completedBits (ParitySystem.charge (2*l)) y) := by
  let r := channelRadius θ hθ
  have hr : 50 ≤ r := by have h := channelRadius_ge θ hθ; dsimp [r]; omega
  let b := ParitySystem.charge (2*l)
  have hw (i : Fin (2*l)) : weight (completedBits b y i)+
      2*pairCount r (b i) (completedBits b y i) = cellWeight r (b i) :=
    (local_parameters r hr (b i) _ (completedBits_weight_parity b y i)).1
  apply channel_matching_realization e (ParitySystem.incidence l)
    (sequenceParameters (channels θ hθ l) m) (sequenceInputs (channels θ hθ l) x)
    (ParitySystem.charge_cellWeight_odd (by omega) r) (completedBits b y) hw
  intro i
  have h := productWeight_sequence_support (channels θ hθ l) m
    ((sequencePoints (channels θ hθ l)).symm y) x hx i
  simp only [Equiv.apply_symm_apply] at h
  exact h

theorem pairing_exact (θ : ℝ) (hθ : 0 < θ) {l q n s : ℕ} (hl : 0 < l)
    (e : Vertices θ hθ l q ≃ Fin n)
    (A : OddCut n → Matrix (Fin s) (Fin s) ℝ)
    (B : PerfectMatching n → Matrix (Fin s) (Fin s) ℝ)
    (hab : ∀ U M, shiftedSlack (1/2:ℝ) U M = Matrix.trace (A U * B M))
    (m : Parameters (channelList (channels θ hθ l))) (y : Cube (2*l) 99) :
    Matrix.trace (productAverage (channelList (channels θ hθ l))
      (fun x => A (rowCut θ hθ hl e x)) m ((sequencePoints (channels θ hθ l)).symm y) *
        B (columnMatching θ hθ e m)) = ParitySystem.shiftedDisagreements l (1/2) y := by
  apply trace_productAverage_of_support
  intro x hx
  rw [← hab]
  unfold shiftedSlack
  rw [support_crossing θ hθ hl e m y x hx]
  unfold ParitySystem.shiftedDisagreements
  ring

theorem pairing_le_vertices (θ : ℝ) (hθ : 0 < θ) {l q n s : ℕ} (hl : 0 < l)
    (e : Vertices θ hθ l q ≃ Fin n)
    (A : OddCut n → Matrix (Fin s) (Fin s) ℝ)
    (B : PerfectMatching n → Matrix (Fin s) (Fin s) ℝ)
    (hab : ∀ U M, shiftedSlack (1/2:ℝ) U M = Matrix.trace (A U * B M))
    (m : Parameters (channelList (channels θ hθ l)))
    (y : Points (channelList (channels θ hθ l))) :
    Matrix.trace (productAverage (channelList (channels θ hθ l))
      (fun x => A (rowCut θ hθ hl e x)) m y * B (columnMatching θ hθ e m)) ≤ n := by
  apply trace_productAverage_le
  intro x
  rw [← hab]
  exact shiftedSlack_le_vertices (by norm_num) _ _

#print axioms pairing_exact
end PSDHighGirth.ConcreteMatchingBridge
