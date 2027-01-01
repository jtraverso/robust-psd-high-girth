import PSDHighGirth.MatchingFace
import PSDHighGirth.InvolutionMatching
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

noncomputable section
namespace PSDHighGirth.MatchingPolytope
open OAI.PerfectMatchingPSD
open scoped BigOperators

abbrev incident {n : ℕ} (M : Finset (Edge n)) (v : Fin n) :=
  M.filter (fun e => e.1.1=v ∨ e.1.2=v)

def EdgesInside {n : ℕ} (S : Finset (Fin n)) (F : Finset (Edge n)) : Prop :=
  ∀ e ∈ F, e.1.1 ∈ S ∧ e.1.2 ∈ S

/-- Perfect matchings of the core, expressed in host edge coordinates with exterior
coordinates zero. Only vertices of S are required to be covered. -/
def CorePerfect {n : ℕ} (S : Finset (Fin n)) (F M : Finset (Edge n)) : Prop :=
  M ⊆ F ∧ ∀ v ∈ S, (incident M v).card = 1

/-- A fixed perfect matching on the complementary vertex set. -/
def ExteriorPerfect {n : ℕ} (S : Finset (Fin n)) (P : Finset (Edge n)) : Prop :=
  ∀ v, (incident P v).card = if v ∈ S then 0 else 1

def corePerfectPolytope {n : ℕ} (S : Finset (Fin n)) (F : Finset (Edge n)) :
    Set (Edge n → ℝ) := convexHull ℝ {x | ∃ M, CorePerfect S F M ∧ incidence M=x}

lemma exterior_matching {n : ℕ} {S : Finset (Fin n)} {P : Finset (Edge n)}
    (hP : ExteriorPerfect S P) : IsMatching P := by
  intro v
  rw [hP v]
  split_ifs <;> omega

lemma exterior_endpoints {n : ℕ} {S : Finset (Fin n)} {P : Finset (Edge n)}
    (hP : ExteriorPerfect S P) (e : Edge n) (he : e ∈ P) :
    e.1.1 ∉ S ∧ e.1.2 ∉ S := by
  have hzero (v : Fin n) (hv : v ∈ S) : (incident P v).card=0 := by rw [hP v, if_pos hv]
  constructor
  · intro hh
    have hp : 0 < (incident P e.1.1).card := Finset.card_pos.mpr
      ⟨e, Finset.mem_filter.mpr ⟨he,Or.inl rfl⟩⟩
    rw [hzero _ hh] at hp
    omega
  · intro hh
    have hp : 0 < (incident P e.1.2).card := Finset.card_pos.mpr
      ⟨e, Finset.mem_filter.mpr ⟨he,Or.inr rfl⟩⟩
    rw [hzero _ hh] at hp
    omega

lemma core_exterior_disjoint {n : ℕ} {S : Finset (Fin n)} {F P : Finset (Edge n)}
    (hF : EdgesInside S F) (hP : ExteriorPerfect S P) : Disjoint F P := by
  apply Finset.disjoint_left.mpr
  intro e heF heP
  exact (exterior_endpoints hP e heP).1 (hF e heF).1

lemma core_incident_empty {n : ℕ} {S : Finset (Fin n)} {F M : Finset (Edge n)}
    (hF : EdgesInside S F) (hM : M ⊆ F) (v : Fin n) (hv : v ∉ S) :
    incident M v = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨heM,heV⟩ := Finset.mem_filter.mp he
  obtain ⟨h1,h2⟩ := hF e (hM heM)
  rcases heV with rfl | rfl <;> contradiction

lemma core_matching {n : ℕ} {S : Finset (Fin n)} {F M : Finset (Edge n)}
    (hF : EdgesInside S F) (hM : CorePerfect S F M) : IsMatching M := by
  intro v
  change (incident M v).card ≤ 1
  by_cases hv : v ∈ S
  · rw [hM.2 v hv]
  · rw [core_incident_empty hF hM.1 v hv]
    simp

lemma incident_unique {n : ℕ} {M : Finset (Edge n)} (hM : IsMatching M)
    (v : Fin n) {e f : Edge n} (he : e ∈ M) (hf : f ∈ M)
    (hev : e.1.1=v ∨ e.1.2=v) (hfv : f.1.1=v ∨ f.1.2=v) : e=f :=
  Finset.card_le_one.mp (hM v) e (Finset.mem_filter.mpr ⟨he,hev⟩)
    f (Finset.mem_filter.mpr ⟨hf,hfv⟩)

lemma exterior_subset_of_perfect_kept {n : ℕ} {S : Finset (Fin n)}
    {F P M : Finset (Edge n)} (hF : EdgesInside S F) (hP : ExteriorPerfect S P)
    (hM : IsPerfectMatching M) (hkeep : M ⊆ F ∪ P) : P ⊆ M := by
  intro e heP
  have hev : e.1.1 ∉ S := (exterior_endpoints hP e heP).1
  have hpos : 0 < (incident M e.1.1).card := by rw [hM]; omega
  obtain ⟨f,hf⟩ := Finset.card_pos.mp hpos
  obtain ⟨hfM,hfv⟩ := Finset.mem_filter.mp hf
  have hfP : f ∈ P := by
    rcases Finset.mem_union.mp (hkeep hfM) with hfF | hfP
    · obtain ⟨h1,h2⟩ := hF f hfF
      rcases hfv with hh | hh <;> exact False.elim (hev (hh ▸ ‹_›))
    · exact hfP
  have heq := incident_unique (exterior_matching hP) e.1.1 heP hfP (Or.inl rfl) hfv
  exact heq ▸ hfM

lemma remove_exterior_corePerfect {n : ℕ} {S : Finset (Fin n)}
    {F P M : Finset (Edge n)} (hF : EdgesInside S F) (hP : ExteriorPerfect S P)
    (hM : IsPerfectMatching M) (hkeep : M ⊆ F ∪ P) : CorePerfect S F (M\P) := by
  constructor
  · intro e he
    obtain ⟨heM,heP⟩ := Finset.mem_sdiff.mp he
    exact (Finset.mem_union.mp (hkeep heM)).resolve_right heP
  · intro v hv
    have heq : incident (M\P) v = incident M v := by
      ext e
      simp only [incident, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · tauto
      · rintro ⟨heM,hev⟩
        refine ⟨⟨heM,?_⟩,hev⟩
        intro heP
        have hp := exterior_endpoints hP e heP
        rcases hev with rfl | rfl <;> tauto
    rw [heq,hM]

lemma add_exterior_perfect {n : ℕ} {S : Finset (Fin n)}
    {F P M : Finset (Edge n)} (hF : EdgesInside S F) (hP : ExteriorPerfect S P)
    (hM : CorePerfect S F M) : IsPerfectMatching (M ∪ P) := by
  intro v
  by_cases hv : v ∈ S
  · have hzero : incident P v=∅ := Finset.card_eq_zero.mp (by rw [hP v,if_pos hv])
    change ((M ∪ P).filter _).card=1
    rw [Finset.filter_union]
    change (incident M v ∪ incident P v).card = 1
    rw [hzero, Finset.union_empty]
    exact hM.2 v hv
  · have hzero := core_incident_empty hF hM.1 v hv
    change ((M ∪ P).filter _).card=1
    rw [Finset.filter_union]
    change (incident M v ∪ incident P v).card = 1
    rw [hzero, Finset.empty_union, hP v, if_neg hv]

lemma incidence_union_disjoint {n : ℕ} {M P : Finset (Edge n)} (h : Disjoint M P) :
    incidence (M ∪ P) = incidence M + incidence P := by
  classical
  funext e
  have hd : ¬(e ∈ M ∧ e ∈ P) := fun hh => Finset.disjoint_left.mp h hh.1 hh.2
  by_cases heM : e ∈ M <;> by_cases heP : e ∈ P <;>
    simp [incidence, heM, heP] at *

/-- Adding the fixed exterior matching is a genuine affine isomorphism, represented
by translation on the ambient host coordinates. -/
def completionTranslation {n : ℕ} (P : Finset (Edge n)) :
    (Edge n → ℝ) ≃ᵃ[ℝ] (Edge n → ℝ) :=
  AffineEquiv.constVAdd ℝ (Edge n → ℝ) (incidence P)

@[simp] lemma completionTranslation_apply {n : ℕ} (P : Finset (Edge n)) (x : Edge n → ℝ) :
    completionTranslation P x = incidence P + x := rfl

 theorem completion_face_affine_image {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (F P : Finset (Edge n))
    (hF : EdgesInside S F) (hP : ExteriorPerfect S P)
    (hFG : ∀ e ∈ F, G.Adj e.1.1 e.1.2)
    (hPG : ∀ e ∈ P, G.Adj e.1.1 e.1.2) :
    (completionTranslation P) '' corePerfectPolytope S F =
      polytope G ∩ {x | keptWeight (F ∪ P) x = (n:ℝ)/2} := by
  classical
  rw [kept_edges_face]
  unfold corePerfectPolytope
  change (completionTranslation P).toAffineMap ''
    convexHull ℝ {x | ∃ M, CorePerfect S F M ∧ incidence M=x} = _
  rw [(completionTranslation P).toAffineMap.image_convexHull]
  congr 1
  ext x
  constructor
  · rintro ⟨y,⟨M,hM,rfl⟩,rfl⟩
    have hp := add_exterior_perfect hF hP hM
    have hdis : Disjoint M P := (core_exterior_disjoint hF hP).mono_left hM.1
    refine ⟨M ∪ P,⟨fun v => (hp v).le,?_⟩,hp,Finset.union_subset_union_left hM.1,?_⟩
    · intro e he
      rcases Finset.mem_union.mp he with he | he
      · exact hFG e (hM.1 he)
      · exact hPG e he
    · rw [incidence_union_disjoint hdis]
      change incidence M + incidence P = incidence P + incidence M
      exact add_comm _ _
  · rintro ⟨M,hMG,hM,hkeep,rfl⟩
    have hsub := exterior_subset_of_perfect_kept hF hP hM hkeep
    refine ⟨incidence (M\P),⟨M\P,remove_exterior_corePerfect hF hP hM hkeep,rfl⟩,?_⟩
    change incidence P + incidence (M\P) = incidence M
    rw [add_comm, ← incidence_union_disjoint Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset hsub]

#print axioms completion_face_affine_image
end PSDHighGirth.MatchingPolytope
