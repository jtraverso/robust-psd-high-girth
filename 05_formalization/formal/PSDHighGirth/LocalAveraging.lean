import PSDHighGirth.LocalTrace
import PSDHighGirth.ParityWeights
import PSDHighGirth.ProductSquareSmoothing

/-! The internally constructed local channel, with arbitrarily small scalar variance. -/
namespace PSDHighGirth.LocalChannels

open scoped BigOperators
open FiniteMatrixAverages ChannelKernel ProductSquareSmoothing

theorem exists_uniform_channel_threshold {θ : ℝ} (hθ : 0 < θ) :
    ∃ R : ℕ, 100 ≤ R ∧ ∀ (r : ℕ) (hr50 : 50 ≤ r), R ≤ r → ∀ (b : Bool) (y : Fin 100 → Bool)
      (hy : weight y%2=if b then 1 else 0)
      (f : Slice (CellVertex 100 (2*r)) (cellWeight r b) → ℝ),
      mean (fun σ => ((∑ x, channel y
        (local_parameters r hr50 b y hy).1 σ x*f x)-mean f)^2) ≤
          θ*mean (fun x => (f x)^2) := by
  obtain ⟨R,hR,hbound⟩ := LocalBinomialBounds.exists_uniform_trace_threshold (sq_pos_of_pos hθ)
  refine ⟨R,hR,?_⟩
  intro r hr50 hr b y hy f
  have hr100 : 100 ≤ r := hR.trans hr
  let β : ℕ := if b then 1 else 0
  have hβ : β ≤ 1 := by dsimp only [β]; split_ifs <;> omega
  have hs := weight_le y
  have hdim : 100+2*(2*r)-cellWeight r b = 2*r+50-β := by
    unfold cellWeight β
    split_ifs <;> omega
  have hwlt : cellWeight r b < 100+2*(2*r) := by
    unfold cellWeight
    split_ifs <;> omega
  have hD : (0 : ℝ) < ((2*r+50-β : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2*r+50-β by omega)
  have hratio := hbound r hr β (weight y) hβ hs hy
  have hH : LocalBinomialBounds.localTrace r (pairCount r b y) (cellWeight r b) ≤
      ((100+2*(2*r)-cellWeight r b : ℕ) : ℝ)*θ^2 := by
    rw [hdim]
    have he := (div_lt_iff₀ hD).mp hratio
    simpa only [pairCount, cellWeight, β, mul_comm] using he.le
  apply channel_variance_of_trace y (local_parameters r hr50 b y hy).1
    (local_parameters r hr50 b y hy).2 hwlt
    (LocalBinomialBounds.localTrace r (pairCount r b y) (cellWeight r b)) θ hθ.le
  · exact (prescribed_channel_trace r b y hr50 hy).le
  · exact hH

abbrev LocalBits := Fin 99 → Bool

noncomputable def completedLocalBits (b : Bool) (y : LocalBits) : Fin 100 → Bool :=
  IncidenceSystem.completedBits (fun _ : Fin 1 => b) (fun _ => y) 0

lemma completedLocalBits_parity (b : Bool) (y : LocalBits) :
    weight (completedLocalBits b y)%2=if b then 1 else 0 :=
  IncidenceSystem.completedBits_weight_parity (fun _ : Fin 1 => b) (fun _ => y) 0

noncomputable def channelRadius (θ : ℝ) (hθ : 0 < θ) : ℕ :=
  Classical.choose (exists_uniform_channel_threshold hθ)

lemma channelRadius_ge (θ : ℝ) (hθ : 0 < θ) : 100 ≤ channelRadius θ hθ :=
  (Classical.choose_spec (exists_uniform_channel_threshold hθ)).1

noncomputable def concreteChannel (θ : ℝ) (hθ : 0 < θ) (b : Bool) :
    Channel LocalBits θ := by
  let r := channelRadius θ hθ
  have hr : 50 ≤ r := (by have := channelRadius_ge θ hθ; dsimp [r]; omega)
  let X := Slice (CellVertex 100 (2*r)) (cellWeight r b)
  have hw (y : LocalBits) : weight (completedLocalBits b y)+2*pairCount r b (completedLocalBits b y)=
      cellWeight r b := (local_parameters r hr b _ (completedLocalBits_parity b y)).1
  have hg (y : LocalBits) : pairCount r b (completedLocalBits b y) ≤ 2*r :=
    (local_parameters r hr b _ (completedLocalBits_parity b y)).2
  have hX : Nonempty X := slice_nonempty (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    unfold cellWeight
    split_ifs <;> omega)
  refine {
    X := X
    M := Equiv.Perm (CellVertex 100 (2*r))
    finiteX := inferInstance
    finiteM := inferInstance
    inhabitedX := hX
    inhabitedM := inferInstance
    π := fun σ y x => channel (completedLocalBits b y) (hw y) σ x
    positive := fun σ y x => channel_nonneg _ _ _ _
    mass := fun σ y => channel_mass _ _ (hg y) σ
    marginal := fun y x => channel_marginal _ _ (hg y) x
    variance := ?_ }
  intro y f
  exact (Classical.choose_spec (exists_uniform_channel_threshold hθ)).2 r hr le_rfl
    b (completedLocalBits b y) (completedLocalBits_parity b y) f

#print axioms exists_uniform_channel_threshold
#print axioms concreteChannel

end PSDHighGirth.LocalChannels
