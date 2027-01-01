import PSDHighGirth.HostEmbedding
import PSDHighGirth.GraphReindex

/-! Concrete cubic high-girth hosts and the complete robust rank transfer.
The numerical lower bound for the shifted source rank is proved in
ShiftedRankSource.lean; it is not a hypothesis of this transfer result. -/
namespace PSDHighGirth
open OAI.PerfectMatchingPSD
open HostEmbedding Graph Parameters ShiftedMatching MatchingPolytope
attribute [local instance] Classical.propDecidable

theorem exists_cubic_host_robust_transfer (n g : ℕ)
    (hn : 4 ≤ n) (heven : Even n) (hg : 4 ≤ g) :
    ∃ H : SimpleGraph (Fin (hostSize n g)),
      (∀ v, H.degree v = 3) ∧ GirthAtLeast H g ∧
      (∀ v, (H.induce {x | x ≠ v}).Connected) ∧
      ∀ (ε : ℝ), 0 ≤ ε → ε * (coreOrder n g : ℝ) ≤ 1 →
      ∀ (K : Set (Edge (hostSize n g) → ℝ)) (q : ℕ),
        HasAffinePSDLift K q → polytope H ⊆ K →
        K ⊆ (fun y => (1 + ε) • y) '' polytope H →
        shiftedPsdRank n (1 / 2) ≤ q + 1 := by
  classical
  obtain ⟨a, b, H, _, hprotected, hdegree, hgirth, hdeleted⟩ :=
    exists_high_girth_cubic_family n g hn heven hg
  have hn2 : 2 ≤ n := by omega
  have hg1 : 1 ≤ g := by omega
  refine ⟨finiteHost H, ?_, ?_, ?_, ?_⟩
  · intro v
    have hd := degree_comap_equiv (hostEquiv n g).symm H v
    have hc := hdegree ((hostEquiv n g).symm v)
    simp only [← SimpleGraph.ncard_neighborSet] at hd hc ⊢
    exact hd.trans hc
  · exact girthAtLeast_comap_equiv (hostEquiv n g).symm H hgirth
  · exact deleted_connected_comap_equiv (hostEquiv n g).symm H hdeleted
  · intro ε hε herror K q hlift hinner houter
    apply RobustTransfer.shifted_rank_le_lift_add_one heven (finiteHost H) hlift
      hinner houter (by linarith) (fun S => hostCut n g S.1)
      (hostMatching n g hn2 hg1)
    · intro M e he
      exact hostMatching_edges n g hn2 hg1 a b H hprotected M e he
    · intro S
      exact hostCut_budget n g S hε herror
    · intro S M
      exact host_crossingCount n g hn2 hg1 S.1 M

end PSDHighGirth
