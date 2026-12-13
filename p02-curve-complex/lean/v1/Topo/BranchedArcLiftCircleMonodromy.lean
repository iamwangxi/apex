import Topo.BranchedArcLiftCircleConnectivity

/-! Exact connectedness criterion for an unbranched embedded circle.
It does not assume that a 3|3 boundary swaps sheets. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwoCoverInputs
open GenusTwoPreimages

/-- Frozen HL supplies a lift of one traversal of any unbranched circle. -/
theorem circle_interval_lift (C : Cover) (hL : UnbranchedHomotopyLifting)
    (a : C(Circle, Sphere)) (ha : ∀ z, a z ∉ MarkedSphere.marks) :
    ∃ f : C(unitInterval, GenusTwo.Space), ∀ t, C.p (f t) = a (closeInterval t) := by
  let H : C(unitInterval × Unit, PuncturedSphere) :=
    ⟨fun q ↦ ⟨a (closeInterval q.1), ha _⟩,
      ((a.continuous.comp closeInterval_continuous).comp continuous_fst).subtype_mk _⟩
  obtain ⟨x, hx⟩ := C.surjective (a 1)
  let f0 : C(Unit, C.UnbranchedTotal) :=
    ⟨fun _ ↦ ⟨x, by simpa only [hx] using ha 1⟩, continuous_const⟩
  obtain ⟨F, hF, _⟩ := hL C Unit H f0 (by
    intro u
    apply Subtype.ext
    simpa [H, f0, Cover.unbranchedProjection] using hx)
  refine ⟨⟨fun t ↦ (F (t, ())).1,
    continuous_subtype_val.comp (F.continuous.comp (continuous_id.prodMk continuous_const))⟩, ?_⟩
  intro t
  exact congrArg Subtype.val (hF.2 t ())

/-- A closed lift descends to a section of the entire downstairs circle. -/
theorem circle_section_of_closed_lift (C : Cover) (a : C(Circle, Sphere))
    (f : C(unitInterval, GenusTwo.Space))
    (hp : ∀ t, C.p (f t) = a (closeInterval t)) (hf : f 0 = f 1) :
    ∃ g : C(Circle, GenusTwo.Space), ∀ z, C.p (g z) = a z := by
  obtain ⟨g, hg⟩ := descend_closed_interval f hf
  refine ⟨g, ?_⟩
  intro z
  obtain ⟨t, rfl⟩ := closeInterval_surjective z
  rw [hg]
  exact hp t

/-- In the unbranched case a section and its deck translate are disjoint. -/
theorem unbranched_circle_section_disjoint (C : Cover) (a : C(Circle, Sphere))
    (hai : Function.Injective a) (ha : ∀ z, a z ∉ MarkedSphere.marks)
    (g : C(Circle, GenusTwo.Space)) (hg : ∀ z, C.p (g z) = a z) :
    Disjoint (Set.range g) (Set.range (C.deck ∘ g)) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨z, rfl⟩ ⟨w, hw⟩
  have hzw : w = z := hai ((hg w).symm.trans
    (((deck_over C (g w)).symm.trans (congrArg C.p hw)).trans (hg z)))
  subst w
  exact ha z (by rw [← hg]; exact (C.fixed_iff _).mp hw)

theorem circle_preimage_disconnected_of_closed_lift (C : Cover) (a : C(Circle, Sphere))
    (hai : Function.Injective a) (ha : ∀ z, a z ∉ MarkedSphere.marks)
    (f : C(unitInterval, GenusTwo.Space))
    (hp : ∀ t, C.p (f t) = a (closeInterval t)) (hf : f 0 = f 1) :
    ¬ IsPreconnected (C.p ⁻¹' Set.range a) := by
  obtain ⟨g, hg⟩ := circle_section_of_closed_lift C a f hp hf
  let d : C(Circle, GenusTwo.Space) := ⟨C.deck ∘ g, C.deck.continuous.comp g.continuous⟩
  have hd : Disjoint (Set.range g) (Set.range d) := unbranched_circle_section_disjoint C a hai ha g hg
  have he : Set.range g ∪ Set.range d = C.p ⁻¹' Set.range a := by
    ext x
    constructor
    · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩)
      · exact ⟨z, (hg z).symm⟩
      · exact ⟨z, ((deck_over C (g z)).trans (hg z)).symm⟩
    · rintro ⟨z, hz⟩
      rcases (C.fibers (g z) x).mp ((hg z).trans hz) with h | h
      · exact Or.inl ⟨z, h.symm⟩
      · exact Or.inr ⟨z, h.symm⟩
  intro hc
  have hdi : (C.p ⁻¹' Set.range a) ∩ (Set.range g ∩ Set.range d) = ∅ := by
    rw [hd.inter_eq, inter_empty]
  have : T2Space GenusTwo.Space := C.regular.1
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hc (Set.range g) (Set.range d)
    (isCompact_range g.continuous).isClosed (isCompact_range d.continuous).isClosed he.ge hdi with h | h
  · exact Set.disjoint_left.mp hd (h ⟨1, ((deck_over C (g 1)).trans (hg 1)).symm⟩) ⟨1, rfl⟩
  · exact Set.disjoint_left.mp hd ⟨1, rfl⟩ (h ⟨1, (hg 1).symm⟩)

/-- Exact geometric criterion. Its hypothesis is an actual lifted path,
not the paper's preimage lemma or a claimed monodromy homomorphism. -/
theorem circle_preimage_connected_iff_sheet_swap (C : Cover) (a : C(Circle, Sphere))
    (hai : Function.Injective a) (ha : ∀ z, a z ∉ MarkedSphere.marks)
    (f : C(unitInterval, GenusTwo.Space))
    (hp : ∀ t, C.p (f t) = a (closeInterval t)) :
    IsConnected (C.p ⁻¹' Set.range a) ↔ f 1 = C.deck (f 0) := by
  constructor
  · intro hc
    rcases (C.fibers (f 0) (f 1)).mp (by
      calc C.p (f 0) = a 1 := by simpa using hp 0
           _ = C.p (f 1) := by simpa using (hp 1).symm) with h | h
    · exact False.elim (circle_preimage_disconnected_of_closed_lift C a hai ha f hp h.symm
        hc.isPreconnected)
    · exact h
  · exact circle_preimage_connected_of_swap C a f hp

end Topo.GenusTwoCoverInputs
