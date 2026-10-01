import Topo.BranchedArcLiftArcCircle

/-! The loop preimage is an ACTUAL pair of embedded circles meeting at
one point, and that point is a cut point. No loop-preimage claim is input. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwoPreimages
open GenusTwoCoverInputs

abbrev unitCircleHomeo : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero

def closeInterval (t : unitInterval) : Circle := unitCircleHomeo (t : ℝ)

theorem closeInterval_continuous : Continuous closeInterval :=
  unitCircleHomeo.continuous.comp ((AddCircle.continuous_mk' 1).comp continuous_subtype_val)

@[simp] theorem closeInterval_zero : closeInterval 0 = 1 := by
  simp [closeInterval, unitCircleHomeo, AddCircle.homeomorphCircle_apply]

@[simp] theorem closeInterval_one : closeInterval 1 = 1 := by
  simp [closeInterval, unitCircleHomeo, AddCircle.homeomorphCircle_apply, AddCircle.coe_period]

theorem closeInterval_surjective : Function.Surjective closeInterval := by
  intro z
  obtain ⟨t, ht, he⟩ := AddCircle.eq_coe_Ico (unitCircleHomeo.symm z)
  exact ⟨⟨t, ht.1, ht.2.le⟩, by
    change unitCircleHomeo (t : AddCircle (1 : ℝ)) = z
    rw [he, Homeomorph.apply_symm_apply]⟩

theorem closeInterval_ne_one {t : unitInterval} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    closeInterval t ≠ 1 := by
  intro h
  have he : (t : ℝ) = 0 := by
    apply (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ))
      (show (t : ℝ) ∈ Set.Ico (0 : ℝ) 1 from ⟨t.2.1,
        lt_of_le_of_ne t.2.2 (fun he ↦ h1 (Subtype.ext he))⟩)).mp
    apply unitCircleHomeo.injective
    simpa [closeInterval, unitCircleHomeo, AddCircle.homeomorphCircle_apply] using h
  exact h0 (Subtype.ext he)

/-- Universal property of the interval with its two endpoints identified. -/
theorem descend_closed_interval {X : Type*} [TopologicalSpace X]
    (f : C(unitInterval, X)) (hf : f 0 = f 1) :
    ∃ g : C(Circle, X), ∀ t, g (closeInterval t) = f t := by
  let q := AddCircle.homeoIccQuot (1 : ℝ) 0
  let h : Set.Icc (0 : ℝ) (0 + 1) → X := fun t ↦ f ⟨t, by simpa using t.2⟩
  have hh : ∀ s t, AddCircle.EndpointIdent (1 : ℝ) 0 s t → h s = h t := by
    rintro s t ⟨⟩
    simpa [h] using hf
  have hc : Continuous h := f.continuous.comp (continuous_subtype_val.subtype_mk _)
  let g : C(Circle, X) := ⟨Quot.lift h hh ∘ q ∘ unitCircleHomeo.symm,
    (continuous_quot_lift hh hc).comp (q.continuous.comp unitCircleHomeo.symm.continuous)⟩
  refine ⟨g, ?_⟩
  intro t
  have he : q ((t : ℝ) : AddCircle (1 : ℝ)) =
      Quot.mk (AddCircle.EndpointIdent (1 : ℝ) 0) ⟨t, by simp⟩ := by
    apply q.symm.injective
    rw [Homeomorph.symm_apply_apply]
    rfl
  change Quot.lift h hh (q (unitCircleHomeo.symm (unitCircleHomeo (t : ℝ)))) = f t
  rw [Homeomorph.symm_apply_apply, he]

/-- A loop admits a continuous section because the open interval is lifted
and its two branch endpoints are the same singleton fiber. -/
theorem loop_circle_section (C : Cover) (hL : UnbranchedHomotopyLifting)
    {Z : Set MarkedSphere.Space} (a : MarkedSphere.CircleWitness Z) :
    ∃ g : C(Circle, GenusTwo.Space), ∀ z, C.p (g z) = a.param z := by
  let path : C(unitInterval, MarkedSphere.Space) :=
    ⟨a.param ∘ closeInterval, a.continuous.comp closeInterval_continuous⟩
  obtain ⟨f, hp⟩ := interval_lift C hL path
    (fun t h0 h1 ↦ a.avoids _ (closeInterval_ne_one h0 h1)) a.base a.base
    (by simpa [path] using a.based) (by simpa [path] using a.based)
  have hf : f 0 = f 1 := by
    rcases (C.fibers (f 0) (f 1)).mp (by
      calc C.p (f 0) = a.param 1 := by simpa [path] using hp 0
           _ = C.p (f 1) := by simpa [path] using (hp 1).symm) with h | h
    · exact h.symm
    · have hd : C.deck (f 0) = f 0 := (C.fixed_iff _).mpr
        ⟨a.base, by simpa [path, a.based] using (hp 0).symm⟩
      exact (h.trans hd).symm
  obtain ⟨g, hg⟩ := descend_closed_interval f hf
  refine ⟨g, ?_⟩
  intro z
  obtain ⟨t, rfl⟩ := closeInterval_surjective z
  rw [hg]
  exact hp t

/-- Concrete wedge witness: two embedded circles, exact full range, and
an exact singleton intersection. The joint is based at parameter 1. -/
structure WedgeWitness (Z : Set GenusTwo.Space) where
  first : C(Circle, GenusTwo.Space)
  second : C(Circle, GenusTwo.Space)
  embedding_first : IsEmbedding first
  embedding_second : IsEmbedding second
  joint : GenusTwo.Space
  based_first : first 1 = joint
  based_second : second 1 = joint
  cover : Set.range first ∪ Set.range second = Z
  intersection : Set.range first ∩ Set.range second = {joint}

theorem loop_preimage_wedge (C : Cover) (hL : UnbranchedHomotopyLifting)
    {Z : Set MarkedSphere.Space} (a : MarkedSphere.CircleWitness Z) :
    Nonempty (WedgeWitness (C.p ⁻¹' Z)) := by
  obtain ⟨g, hg⟩ := loop_circle_section C hL a
  let d : C(Circle, GenusTwo.Space) := ⟨C.deck ∘ g, C.deck.continuous.comp g.continuous⟩
  have hi : Function.Injective g := by
    intro z w he
    apply a.injective
    exact (hg z).symm.trans ((congrArg C.p he).trans (hg w))
  have hid : Function.Injective d := C.deck.injective.comp hi
  have : T2Space GenusTwo.Space := C.regular.1
  have hd1 : d 1 = g 1 := (C.fixed_iff _).mpr ⟨a.base, (hg 1).trans a.based |>.symm⟩
  refine ⟨⟨g, d, g.continuous.isClosedEmbedding hi |>.isEmbedding,
    d.continuous.isClosedEmbedding hid |>.isEmbedding, g 1, rfl, hd1, ?_, ?_⟩⟩
  · ext x
    constructor
    · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩)
      · exact a.image.le ⟨z, (hg z).symm⟩
      · exact a.image.le ⟨z, ((deck_over C (g z)).trans (hg z)).symm⟩
    · intro hx
      obtain ⟨z, hz⟩ := a.image.ge hx
      rcases (C.fibers (g z) x).mp ((hg z).trans hz) with h | h
      · exact Or.inl ⟨z, h.symm⟩
      · exact Or.inr ⟨z, h.symm⟩
  · ext x
    constructor
    · rintro ⟨⟨z, rfl⟩, ⟨w, hw⟩⟩
      have hzw : w = z := by
        apply a.injective
        exact (hg w).symm.trans
          (((deck_over C (g w)).symm.trans (congrArg C.p hw)).trans (hg z))
      subst w
      have hmark : a.param z ∈ MarkedSphere.marks := by
        rw [← hg]
        exact (C.fixed_iff _).mp hw
      have hz1 : z = 1 := by
        by_contra hne
        exact a.avoids z hne hmark
      simp only [hz1, mem_singleton_iff]
    · intro hx
      have he : x = g 1 := mem_singleton_iff.mp hx
      subst x
      exact ⟨⟨1, rfl⟩, ⟨1, hd1⟩⟩

end Topo.GenusTwoPreimages
