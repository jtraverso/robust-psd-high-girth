import PSDHighGirth.PairingCoordinateEmbedding

/-! Exact coordinate identification for an arbitrary finite core in a disjoint
union. The exterior pairing is used only to construct finite matching edge sets;
the reverse map recovers a native pairing from their unique incidences. -/

noncomputable section
namespace PSDHighGirth.GeneralCoreCoordinates
open OAI.PerfectMatchingPSD InvolutionMatching MatchingPolytope PairingCoordinates
  Selectors.CoreAffineIso
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] {N : ℕ}

def coreVertices (η : (V ⊕ W) ≃ Fin N) : Finset (Fin N) :=
  Finset.univ.image (fun x : V => η (Sum.inl x))

@[simp] lemma inl_mem_coreVertices (η : (V ⊕ W) ≃ Fin N) (x : V) :
    η (Sum.inl x) ∈ coreVertices η :=
  Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩

@[simp] lemma inr_not_mem_coreVertices (η : (V ⊕ W) ≃ Fin N) (x : W) :
    η (Sum.inr x) ∉ coreVertices η := by
  intro hx
  obtain ⟨y,_,he⟩ := Finset.mem_image.mp hx
  have hh := η.injective he
  cases hh

def coreEdges (η : (V ⊕ W) ≃ Fin N) (G : SimpleGraph V) : Finset (Edge N) :=
  Finset.univ.filter (fun f => ∃ x y : V,
    η (Sum.inl x)=f.1.1 ∧ η (Sum.inl y)=f.1.2 ∧ G.Adj x y)

theorem coreEdges_inside (η : (V ⊕ W) ≃ Fin N) (G : SimpleGraph V) :
    EdgesInside (coreVertices η) (coreEdges η G) := by
  intro f hf
  obtain ⟨x,y,hx,hy,_⟩ := (Finset.mem_filter.mp hf).2
  rw [← hx,← hy]
  exact ⟨inl_mem_coreVertices η x,inl_mem_coreVertices η y⟩

def completedPairing (η : (V ⊕ W) ≃ Fin N) (Q : Pairing W) (P : Pairing V) :
    Pairing (Fin N) := Pairing.transport η (Pairing.sum P Q)

lemma completedPairing_preserves_core (η : (V ⊕ W) ≃ Fin N)
    (Q : Pairing W) (P : Pairing V) (v : Fin N) :
    v∈coreVertices η ↔ (completedPairing η Q P).partner v∈coreVertices η := by
  obtain ⟨x,rfl⟩ := η.surjective v
  cases x with
  | inl x => simp [completedPairing,Pairing.transport,Pairing.sum]
  | inr x => simp [completedPairing,Pairing.transport,Pairing.sum]

def corePart (η : (V ⊕ W) ≃ Fin N) (Q : Pairing W) (P : Pairing V) : Finset (Edge N) :=
  exteriorPart (coreVertices η)ᶜ (completedPairing η Q P)

lemma corePart_mem (η : (V ⊕ W) ≃ Fin N) (Q : Pairing W) (P : Pairing V) (f : Edge N) :
    f∈corePart η Q P ↔ ∃ x y : V,
      η (Sum.inl x)=f.1.1 ∧ η (Sum.inl y)=f.1.2 ∧ P.partner x=y := by
  simp only [corePart,exteriorPart,Finset.mem_filter,Finset.mem_compl,not_not,
    Pairing.mem_toPerfectMatching]
  constructor
  · rintro ⟨hp,h₁,h₂⟩
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp h₁
    obtain ⟨y,_,hy⟩ := Finset.mem_image.mp h₂
    refine ⟨x,y,hx,hy,?_⟩
    rw [← hx,← hy] at hp
    simpa [completedPairing,Pairing.transport,Pairing.sum] using hp
  · rintro ⟨x,y,hx,hy,hp⟩
    refine ⟨?_,?_,?_⟩
    · rw [← hx,← hy]
      simpa [completedPairing,Pairing.transport,Pairing.sum] using hp
    · rw [← hx]
      exact inl_mem_coreVertices η x
    · rw [← hy]
      exact inl_mem_coreVertices η y

theorem corePart_perfect (η : (V ⊕ W) ≃ Fin N) (G : SimpleGraph V)
    (Q : Pairing W) (P : Pairing V) (hP : ∀ x,G.Adj x (P.partner x)) :
    CorePerfect (coreVertices η) (coreEdges η G) (corePart η Q P) := by
  constructor
  · intro f hf
    obtain ⟨x,y,hx,hy,hp⟩ := (corePart_mem η Q P f).mp hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,y,hx,hy,hp ▸ hP x⟩
  · intro v hv
    have hcomp : ∀ v : Fin N,
        v∈(coreVertices η)ᶜ ↔ (completedPairing η Q P).partner v∈(coreVertices η)ᶜ := by
      intro v
      simp only [Finset.mem_compl]
      exact not_congr (completedPairing_preserves_core η Q P v)
    have h := exteriorPart_perfect (coreVertices η)ᶜ (completedPairing η Q P) hcomp v
    simpa [corePart,hv] using h

theorem extension_pairing_incidence (η : (V ⊕ W) ≃ Fin N) (Q : Pairing W) (P : Pairing V) :
    extension η (pairingMatrix P)=incidence (corePart η Q P) := by
  funext f
  rw [extension_pairing_apply]
  simp only [incidence,corePart_mem]
  split_ifs <;> rfl

abbrev coreEmbed (η : (V ⊕ W) ≃ Fin N) (x : V) := η (Sum.inl x)

theorem coreEmbed_injective (η : (V ⊕ W) ≃ Fin N) : Function.Injective (coreEmbed η) :=
  fun _ _ h => Sum.inl_injective (η.injective h)

def CoreMatched (η : (V ⊕ W) ≃ Fin N) (M : Finset (Edge N)) (x y : V) : Prop :=
  ∃ e ∈ M, (coreEmbed η x=e.1.1 ∧ coreEmbed η y=e.1.2) ∨
    (coreEmbed η x=e.1.2 ∧ coreEmbed η y=e.1.1)

theorem coreMatched_symm {η : (V ⊕ W) ≃ Fin N} {M : Finset (Edge N)}
    {x y : V} (h : CoreMatched η M x y) : CoreMatched η M y x := by
  obtain ⟨e,he,h | h⟩ := h
  · exact ⟨e,he,Or.inr ⟨h.2,h.1⟩⟩
  · exact ⟨e,he,Or.inl ⟨h.2,h.1⟩⟩

theorem coreMatched_adjacent {η : (V ⊕ W) ≃ Fin N} {G : SimpleGraph V}
    {M : Finset (Edge N)} (hM : M ⊆ coreEdges η G) {x y : V}
    (h : CoreMatched η M x y) : G.Adj x y := by
  obtain ⟨e,he,h⟩ := h
  obtain ⟨a,b,ha,hb,hab⟩ := (Finset.mem_filter.mp (hM he)).2
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · have hxa : x=a := coreEmbed_injective η (hx.trans ha.symm)
    have hyb : y=b := coreEmbed_injective η (hy.trans hb.symm)
    simpa only [hxa,hyb] using hab
  · have hxb : x=b := coreEmbed_injective η (hx.trans hb.symm)
    have hya : y=a := coreEmbed_injective η (hy.trans ha.symm)
    simpa only [hxb,hya] using hab.symm

theorem coreMatched_unique {η : (V ⊕ W) ≃ Fin N} {G : SimpleGraph V}
    {M : Finset (Edge N)} (hM : CorePerfect (coreVertices η) (coreEdges η G) M)
    {x y z : V} (hy : CoreMatched η M x y) (hz : CoreMatched η M x z) : y=z := by
  obtain ⟨e,he,hexy⟩ := hy
  obtain ⟨f,hf,hfxz⟩ := hz
  have hev : e.1.1=coreEmbed η x ∨ e.1.2=coreEmbed η x :=
    hexy.elim (fun h => Or.inl h.1.symm) (fun h => Or.inr h.1.symm)
  have hfv : f.1.1=coreEmbed η x ∨ f.1.2=coreEmbed η x :=
    hfxz.elim (fun h => Or.inl h.1.symm) (fun h => Or.inr h.1.symm)
  have hef := incident_unique (core_matching (coreEdges_inside η G) hM) _ he hf hev hfv
  subst f
  rcases hexy with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> rcases hfxz with ⟨hx',hz⟩ | ⟨hx',hz⟩
  · exact coreEmbed_injective η (hy.trans hz.symm)
  · exact False.elim (ne_of_lt e.2 (hx.symm.trans hx'))
  · exact False.elim (ne_of_lt e.2 (hx'.symm.trans hx))
  · exact coreEmbed_injective η (hy.trans hz.symm)

theorem coreMatched_exists {η : (V ⊕ W) ≃ Fin N} {G : SimpleGraph V}
    {M : Finset (Edge N)} (hM : CorePerfect (coreVertices η) (coreEdges η G) M)
    (x : V) : ∃ y, CoreMatched η M x y := by
  have hc := hM.2 (coreEmbed η x) (inl_mem_coreVertices η x)
  have hp : 0 < (incident M (coreEmbed η x)).card := by rw [hc]; omega
  obtain ⟨e,he⟩ := Finset.card_pos.mp hp
  obtain ⟨heM,heX⟩ := Finset.mem_filter.mp he
  obtain ⟨a,b,ha,hb,hab⟩ := (Finset.mem_filter.mp (hM.1 heM)).2
  rcases heX with hx | hx
  · exact ⟨b,e,heM,Or.inl ⟨hx.symm,hb⟩⟩
  · exact ⟨a,e,heM,Or.inr ⟨hx.symm,ha⟩⟩

def pairingOfCorePerfect {η : (V ⊕ W) ≃ Fin N} {G : SimpleGraph V}
    {M : Finset (Edge N)} (hM : CorePerfect (coreVertices η) (coreEdges η G) M) : Pairing V where
  partner x := Classical.choose (coreMatched_exists hM x)
  involutive x := by
    have hx := Classical.choose_spec (coreMatched_exists hM x)
    have hy := Classical.choose_spec
      (coreMatched_exists hM (Classical.choose (coreMatched_exists hM x)))
    exact coreMatched_unique hM hy (coreMatched_symm hx)
  no_fixed x := (coreMatched_adjacent hM.1
    (Classical.choose_spec (coreMatched_exists hM x))).ne.symm

theorem pairingOfCorePerfect_matched {η : (V ⊕ W) ≃ Fin N} {G : SimpleGraph V}
    {M : Finset (Edge N)} (hM : CorePerfect (coreVertices η) (coreEdges η G) M)
    (x : V) : CoreMatched η M x ((pairingOfCorePerfect hM).partner x) :=
  Classical.choose_spec (coreMatched_exists hM x)

theorem pairingOfCorePerfect_adjacent {η : (V ⊕ W) ≃ Fin N} {G : SimpleGraph V}
    {M : Finset (Edge N)} (hM : CorePerfect (coreVertices η) (coreEdges η G) M)
    (x : V) : G.Adj x ((pairingOfCorePerfect hM).partner x) :=
  coreMatched_adjacent hM.1 (pairingOfCorePerfect_matched hM x)

theorem pairingOfCorePerfect_edge_iff {η : (V ⊕ W) ≃ Fin N} {G : SimpleGraph V}
    {M : Finset (Edge N)} (hM : CorePerfect (coreVertices η) (coreEdges η G) M) (f : Edge N) :
    (∃ x y : V, coreEmbed η x=f.1.1 ∧ coreEmbed η y=f.1.2 ∧
      (pairingOfCorePerfect hM).partner x=y) ↔ f ∈ M := by
  constructor
  · rintro ⟨x,y,hx,hy,hxy⟩
    have hm := pairingOfCorePerfect_matched hM x
    rw [hxy] at hm
    obtain ⟨e,he,hexy⟩ := hm
    rcases hexy with ⟨hex,hey⟩ | ⟨hex,hey⟩
    · have hef : e=f := Subtype.ext (Prod.ext (hex.symm.trans hx) (hey.symm.trans hy))
      simpa only [hef] using he
    · have hfxy : coreEmbed η x < coreEmbed η y := by simpa only [hx,hy] using f.2
      have hexy : coreEmbed η y < coreEmbed η x := by simpa only [hex,hey] using e.2
      exact False.elim (lt_asymm hfxy hexy)
  · intro hf
    obtain ⟨x,y,hx,hy,hxy⟩ := (Finset.mem_filter.mp (hM.1 hf)).2
    refine ⟨x,y,hx,hy,?_⟩
    exact coreMatched_unique hM (pairingOfCorePerfect_matched hM x) ⟨f,hf,Or.inl ⟨hx,hy⟩⟩

theorem pairingOfCorePerfect_incidence {η : (V ⊕ W) ≃ Fin N} {G : SimpleGraph V}
    {M : Finset (Edge N)} (hM : CorePerfect (coreVertices η) (coreEdges η G) M) :
    extension η (pairingMatrix (pairingOfCorePerfect hM)) = incidence M := by
  funext f
  rw [extension_pairing_apply]
  have he := pairingOfCorePerfect_edge_iff hM f
  by_cases hf : f ∈ M
  · rw [ite_eq_left (he.mpr hf)]
    simp [incidence,hf]
  · rw [ite_eq_right (fun h => hf (he.mp h))]
    simp [incidence,hf]

theorem exists_pairing_of_corePerfect (η : (V ⊕ W) ≃ Fin N) (G : SimpleGraph V)
    (M : Finset (Edge N)) (hM : CorePerfect (coreVertices η) (coreEdges η G) M) :
    ∃ P : Pairing V, (∀ x,G.Adj x (P.partner x)) ∧
      extension η (pairingMatrix P)=incidence M :=
  ⟨pairingOfCorePerfect hM,pairingOfCorePerfect_adjacent hM,pairingOfCorePerfect_incidence hM⟩

theorem extension_graphPairingPolytope_eq (η : (V ⊕ W) ≃ Fin N) (G : SimpleGraph V)
    (Q : Pairing W) :
    extension η '' graphPairingPolytope G=corePerfectPolytope (coreVertices η) (coreEdges η G) := by
  apply Set.Subset.antisymm
  · unfold graphPairingPolytope corePerfectPolytope
    rw [LinearMap.image_convexHull]
    apply convexHull_mono
    rintro a ⟨b,⟨P,hP,rfl⟩,rfl⟩
    exact ⟨corePart η Q P,corePart_perfect η G Q P hP,
      (extension_pairing_incidence η Q P).symm⟩
  · apply convexHull_min ?_ ?_
    · rintro a ⟨M,hM,rfl⟩
      obtain ⟨P,hP,he⟩ := exists_pairing_of_corePerfect η G M hM
      exact ⟨pairingMatrix P,subset_convexHull ℝ _ ⟨P,hP,rfl⟩,he⟩
    · exact (convex_convexHull ℝ _).linear_image _

#print axioms corePart_perfect
#print axioms exists_pairing_of_corePerfect
#print axioms extension_graphPairingPolytope_eq

end PSDHighGirth.GeneralCoreCoordinates
