import PSDHighGirth.PairingCoordinateEmbedding

/-! Recover the actual native core pairing from any perfect core edge set in
the host coordinates. This closes the coordinate-surjectivity assertion. -/

noncomputable section
namespace PSDHighGirth.HostCorePairing
open OAI.PerfectMatchingPSD InvolutionMatching Selectors Parameters HostEmbedding
open MatchingPolytope HostCompletionFace PairingCoordinates Selectors.CoreAffineIso
attribute [local instance] Classical.propDecidable

abbrev coreEmbed (n g : ℕ) (x : CoreVertex n (selectorSpacing g)) :=
  hostEquiv n g (Sum.inl x)

theorem coreEmbed_injective (n g : ℕ) : Function.Injective (coreEmbed n g) :=
  fun _ _ h => Sum.inl_injective ((hostEquiv n g).injective h)

def CoreMatched (n g : ℕ) (M : Finset (Edge (hostSize n g)))
    (x y : CoreVertex n (selectorSpacing g)) : Prop :=
  ∃ e ∈ M, (coreEmbed n g x=e.1.1 ∧ coreEmbed n g y=e.1.2) ∨
    (coreEmbed n g x=e.1.2 ∧ coreEmbed n g y=e.1.1)

theorem coreMatched_symm {n g : ℕ} {M : Finset (Edge (hostSize n g))}
    {x y : CoreVertex n (selectorSpacing g)} (h : CoreMatched n g M x y) :
    CoreMatched n g M y x := by
  obtain ⟨e,he,h | h⟩ := h
  · exact ⟨e,he,Or.inr ⟨h.2,h.1⟩⟩
  · exact ⟨e,he,Or.inl ⟨h.2,h.1⟩⟩

theorem coreMatched_adjacent {n g : ℕ} {M : Finset (Edge (hostSize n g))}
    (hM : M ⊆ coreEdges n g) {x y : CoreVertex n (selectorSpacing g)}
    (h : CoreMatched n g M x y) : (coreGraph n (selectorSpacing g)).Adj x y := by
  obtain ⟨e,he,h⟩ := h
  obtain ⟨a,b,ha,hb,hab⟩ := (Finset.mem_filter.mp (hM he)).2
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · have hxa : x=a := coreEmbed_injective n g (hx.trans ha.symm)
    have hyb : y=b := coreEmbed_injective n g (hy.trans hb.symm)
    simpa only [hxa,hyb] using hab
  · have hxb : x=b := coreEmbed_injective n g (hx.trans hb.symm)
    have hya : y=a := coreEmbed_injective n g (hy.trans ha.symm)
    simpa only [hxb,hya] using hab.symm

theorem coreMatched_unique {n g : ℕ} {M : Finset (Edge (hostSize n g))}
    (hM : CorePerfect (coreVertices n g) (coreEdges n g) M)
    {x y z : CoreVertex n (selectorSpacing g)}
    (hy : CoreMatched n g M x y) (hz : CoreMatched n g M x z) : y=z := by
  obtain ⟨e,he,hexy⟩ := hy
  obtain ⟨f,hf,hfxz⟩ := hz
  have hev : e.1.1=coreEmbed n g x ∨ e.1.2=coreEmbed n g x :=
    hexy.elim (fun h => Or.inl h.1.symm) (fun h => Or.inr h.1.symm)
  have hfv : f.1.1=coreEmbed n g x ∨ f.1.2=coreEmbed n g x :=
    hfxz.elim (fun h => Or.inl h.1.symm) (fun h => Or.inr h.1.symm)
  have hef := incident_unique (core_matching (coreEdges_inside n g) hM) _ he hf hev hfv
  subst f
  rcases hexy with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> rcases hfxz with ⟨hx',hz⟩ | ⟨hx',hz⟩
  · exact coreEmbed_injective n g (hy.trans hz.symm)
  · exact False.elim (ne_of_lt e.2 (hx.symm.trans hx'))
  · exact False.elim (ne_of_lt e.2 (hx'.symm.trans hx))
  · exact coreEmbed_injective n g (hy.trans hz.symm)

theorem coreMatched_exists {n g : ℕ} {M : Finset (Edge (hostSize n g))}
    (hM : CorePerfect (coreVertices n g) (coreEdges n g) M)
    (x : CoreVertex n (selectorSpacing g)) : ∃ y, CoreMatched n g M x y := by
  have hc := hM.2 (coreEmbed n g x) (inl_mem_coreVertices n g x)
  have hp : 0 < (incident M (coreEmbed n g x)).card := by rw [hc]; omega
  obtain ⟨e,he⟩ := Finset.card_pos.mp hp
  obtain ⟨heM,heX⟩ := Finset.mem_filter.mp he
  obtain ⟨a,b,ha,hb,hab⟩ := (Finset.mem_filter.mp (hM.1 heM)).2
  rcases heX with hx | hx
  · exact ⟨b,e,heM,Or.inl ⟨hx.symm,hb⟩⟩
  · exact ⟨a,e,heM,Or.inr ⟨hx.symm,ha⟩⟩

def pairingOfCorePerfect {n g : ℕ} {M : Finset (Edge (hostSize n g))}
    (hM : CorePerfect (coreVertices n g) (coreEdges n g) M) :
    Pairing (CoreVertex n (selectorSpacing g)) where
  partner x := Classical.choose (coreMatched_exists hM x)
  involutive x := by
    have hx := Classical.choose_spec (coreMatched_exists hM x)
    have hy := Classical.choose_spec
      (coreMatched_exists hM (Classical.choose (coreMatched_exists hM x)))
    exact coreMatched_unique hM hy (coreMatched_symm hx)
  no_fixed x := (coreMatched_adjacent hM.1
    (Classical.choose_spec (coreMatched_exists hM x))).ne.symm

theorem pairingOfCorePerfect_matched {n g : ℕ} {M : Finset (Edge (hostSize n g))}
    (hM : CorePerfect (coreVertices n g) (coreEdges n g) M)
    (x : CoreVertex n (selectorSpacing g)) :
    CoreMatched n g M x ((pairingOfCorePerfect hM).partner x) :=
  Classical.choose_spec (coreMatched_exists hM x)

theorem pairingOfCorePerfect_adjacent {n g : ℕ} {M : Finset (Edge (hostSize n g))}
    (hM : CorePerfect (coreVertices n g) (coreEdges n g) M)
    (x : CoreVertex n (selectorSpacing g)) :
    (coreGraph n (selectorSpacing g)).Adj x ((pairingOfCorePerfect hM).partner x) :=
  coreMatched_adjacent hM.1 (pairingOfCorePerfect_matched hM x)

theorem pairingOfCorePerfect_edge_iff {n g : ℕ} {M : Finset (Edge (hostSize n g))}
    (hM : CorePerfect (coreVertices n g) (coreEdges n g) M) (f : Edge (hostSize n g)) :
    (∃ x y : CoreVertex n (selectorSpacing g), coreEmbed n g x=f.1.1 ∧
      coreEmbed n g y=f.1.2 ∧ (pairingOfCorePerfect hM).partner x=y) ↔ f ∈ M := by
  constructor
  · rintro ⟨x,y,hx,hy,hxy⟩
    have hm := pairingOfCorePerfect_matched hM x
    rw [hxy] at hm
    obtain ⟨e,he,hexy⟩ := hm
    rcases hexy with ⟨hex,hey⟩ | ⟨hex,hey⟩
    · have hef : e=f := Subtype.ext (Prod.ext (hex.symm.trans hx) (hey.symm.trans hy))
      simpa only [hef] using he
    · have hfxy : coreEmbed n g x < coreEmbed n g y := by simpa only [hx,hy] using f.2
      have hexy : coreEmbed n g y < coreEmbed n g x := by simpa only [hex,hey] using e.2
      exact False.elim (lt_asymm hfxy hexy)
  · intro hf
    obtain ⟨x,y,hx,hy,hxy⟩ := (Finset.mem_filter.mp (hM.1 hf)).2
    refine ⟨x,y,hx,hy,?_⟩
    exact coreMatched_unique hM (pairingOfCorePerfect_matched hM x) ⟨f,hf,Or.inl ⟨hx,hy⟩⟩

theorem pairingOfCorePerfect_incidence {n g : ℕ} {M : Finset (Edge (hostSize n g))}
    (hM : CorePerfect (coreVertices n g) (coreEdges n g) M) :
    extension (hostEquiv n g) (pairingMatrix (pairingOfCorePerfect hM)) = incidence M := by
  funext f
  rw [extension_pairing_apply]
  have he := pairingOfCorePerfect_edge_iff hM f
  by_cases hf : f ∈ M
  · rw [ite_eq_left (he.mpr hf)]
    simp [incidence,hf]
  · rw [ite_eq_right (fun h => hf (he.mp h))]
    simp [incidence,hf]

theorem exists_pairing_of_corePerfect (n g : ℕ) (M : Finset (Edge (hostSize n g)))
    (hM : CorePerfect (coreVertices n g) (coreEdges n g) M) :
    ∃ P : Pairing (CoreVertex n (selectorSpacing g)),
      (∀ x, (coreGraph n (selectorSpacing g)).Adj x (P.partner x)) ∧
      extension (hostEquiv n g) (pairingMatrix P) = incidence M :=
  ⟨pairingOfCorePerfect hM, pairingOfCorePerfect_adjacent hM, pairingOfCorePerfect_incidence hM⟩

#print axioms exists_pairing_of_corePerfect
#print axioms pairingOfCorePerfect_edge_iff

end PSDHighGirth.HostCorePairing
