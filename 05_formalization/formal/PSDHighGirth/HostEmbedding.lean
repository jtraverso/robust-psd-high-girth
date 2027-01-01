import PSDHighGirth.Graph.HighGirthFamily
import PSDHighGirth.Selectors.CoreCuts
import PSDHighGirth.PairingTransport
import PSDHighGirth.RobustTransfer

/-! The actual source matchings and odd sets inside the concrete completed host. -/
namespace PSDHighGirth.HostEmbedding
open OAI.PerfectMatchingPSD
open InvolutionMatching Selectors Graph Parameters ShiftedMatching

abbrev hostSize (n g : ℕ) := coreOrder n g + 2 ^ g

noncomputable def hostEquiv (n g : ℕ) : HostVertex n g ≃ Fin (hostSize n g) :=
  Fintype.equivFinOfCardEq (host_order n g)

lemma even_exterior_order (g : ℕ) (hg : 1 ≤ g) : Even (2 ^ g) :=
  ⟨2 ^ (g - 1), by have h := two_pow_split g hg; omega⟩

noncomputable def nativePairing (n g : ℕ) (hn : 2 ≤ n) (hg : 1 ≤ g)
    (M : PerfectMatching n) : Pairing (HostVertex n g) :=
  Pairing.sum (corePairing hn (toPairing M)) (cyclePairing (even_exterior_order g hg))

noncomputable def hostMatching (n g : ℕ) (hn : 2 ≤ n) (hg : 1 ≤ g)
    (M : PerfectMatching n) : PerfectMatching (hostSize n g) :=
  (Pairing.transport (hostEquiv n g) (nativePairing n g hn hg M)).toPerfectMatching

def nativeCut (n g : ℕ) (S : Finset (Fin n)) : Finset (HostVertex n g) :=
  (selectorUnion (t := selectorSpacing g) S).image Sum.inl

noncomputable def hostCut (n g : ℕ) (S : OddCut n) : OddCut (hostSize n g) := by
  classical
  refine ⟨(nativeCut n g S.1).image (hostEquiv n g), ?_⟩
  rw [Finset.card_image_of_injective _ (hostEquiv n g).injective]
  dsimp only [nativeCut]
  rw [Finset.card_image_of_injective _ Sum.inl_injective]
  exact selectorUnion_odd S.1 S.2

theorem hostCut_card (n g : ℕ) (S : OddCut n) :
    (hostCut n g S).1.card = S.1.card * selectorLength n g := by
  classical
  simp only [hostCut, nativeCut, Finset.card_image_of_injective _ (hostEquiv n g).injective,
    Finset.card_image_of_injective _ Sum.inl_injective, selectorUnion_card]
  rfl

theorem host_crossingCount (n g : ℕ) (hn : 2 ≤ n) (hg : 1 ≤ g)
    (S : OddCut n) (M : PerfectMatching n) :
    crossingCount (hostCut n g S).1 (hostMatching n g hn hg M) = crossingCount S.1 M := by
  classical
  rw [hostMatching, Pairing.crossingCount_eq]
  calc
    _ = Fintype.card {x : HostVertex n g // x ∈ nativeCut n g S.1 ∧
        (nativePairing n g hn hg M).partner x ∉ nativeCut n g S.1} :=
      Fintype.card_congr (Pairing.boundaryTransport (hostEquiv n g)
        (nativePairing n g hn hg M) (nativeCut n g S.1))
    _ = Fintype.card {x : CoreVertex n (selectorSpacing g) // x ∈ selectorUnion S.1 ∧
        (corePairing hn (toPairing M)).partner x ∉ selectorUnion S.1} :=
      Fintype.card_congr (Pairing.boundarySum (corePairing hn (toPairing M))
        (cyclePairing (even_exterior_order g hg)) (selectorUnion S.1))
    _ = Fintype.card {u : Fin n // u ∈ S.1 ∧ (toPairing M).partner u ∉ S.1} :=
      core_boundary_card hn (toPairing M) S.1
    _ = crossingCount S.1 M := by
      rw [← Pairing.crossingCount_eq, toPerfectMatching_toPairing]

noncomputable def finiteHost {n g : ℕ} (H : SimpleGraph (HostVertex n g)) :
    SimpleGraph (Fin (hostSize n g)) := H.comap (hostEquiv n g).symm

theorem nativePairing_adjacent (n g : ℕ) (hn : 2 ≤ n) (hg : 1 ≤ g)
    (a b : CoreVertex n (selectorSpacing g)) (H : SimpleGraph (HostVertex n g))
    (hH : exteriorProtectedGraph (coreGraph n (selectorSpacing g)) a b g hg ≤ H)
    (M : PerfectMatching n) (x : HostVertex n g) :
    H.Adj x ((nativePairing n g hn hg M).partner x) := by
  apply hH
  apply Or.inl
  apply Or.inl
  cases x with
  | inl x => exact corePairing_adjacent hn (toPairing M) x
  | inr x => exact cyclePairing_adj (even_exterior_order g hg) x

theorem hostMatching_edges (n g : ℕ) (hn : 2 ≤ n) (hg : 1 ≤ g)
    (a b : CoreVertex n (selectorSpacing g)) (H : SimpleGraph (HostVertex n g))
    (hH : exteriorProtectedGraph (coreGraph n (selectorSpacing g)) a b g hg ≤ H)
    (M : PerfectMatching n) (e : Edge (hostSize n g))
    (he : e ∈ (hostMatching n g hn hg M).1) :
    (finiteHost H).Adj e.1.1 e.1.2 := by
  have hp := (Pairing.mem_toPerfectMatching
    (Pairing.transport (hostEquiv n g) (nativePairing n g hn hg M)) e).mp he
  have hadj := nativePairing_adjacent n g hn hg a b H hH M ((hostEquiv n g).symm e.1.1)
  change H.Adj ((hostEquiv n g).symm e.1.1) ((hostEquiv n g).symm e.1.2)
  rw [← hp]
  simpa only [Pairing.transport, Equiv.symm_apply_apply] using hadj

theorem hostCut_small_bound (n g : ℕ) (S : SmallOddCut n) :
    2 * (hostCut n g S.1).1.card ≤ coreOrder n g := by
  rw [hostCut_card]
  calc
    2 * (S.1.1.card * selectorLength n g) =
        (2 * S.1.1.card) * selectorLength n g := by ring
    _ ≤ n * selectorLength n g := Nat.mul_le_mul_right _ S.2
    _ = coreOrder n g := rfl

theorem hostCut_budget (n g : ℕ) (S : SmallOddCut n) {ε : ℝ}
    (hε : 0 ≤ ε) (herr : ε * (coreOrder n g : ℝ) ≤ 1) :
    ε * (((hostCut n g S.1).1.card : ℝ) - 1) ≤ (1 / 2 : ℝ) := by
  apply RobustTransfer.half_shift_budget hε (by positivity) _ herr
  exact_mod_cast hostCut_small_bound n g S

end PSDHighGirth.HostEmbedding
