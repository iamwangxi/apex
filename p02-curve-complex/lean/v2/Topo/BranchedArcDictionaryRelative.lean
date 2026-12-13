import Topo.BranchedArcDictionaryInjectivityReduction

/-! A genuinely proved partial reverse direction: an upstairs isotopy
fixing all Weierstrass points projects to a proper arc homotopy.
Ordinary curve isotopy does not have this fixed-point condition. -/
noncomputable section
open Set Topology

namespace Topo.AmbientIsotopy

theorem mem_fixedSet_iff {X : Type*} [TopologicalSpace X] {B : Set X}
    (H : AmbientIsotopy B) (t : unitInterval) (x : X) :
    H.slice t x ∈ B ↔ x ∈ B := by
  constructor
  · intro hx
    have he : x = H.slice t x := (H.slice t).injective (H.fixed t _ hx |>.symm)
    exact he.symm ▸ hx
  · intro hx
    simpa only [H.fixed t x hx] using hx

end Topo.AmbientIsotopy

namespace Topo.MarkedSphere

def SegmentWitness.homeomorph {Z : Set Space} (w : SegmentWitness Z) :
    unitInterval ≃ₜ Z :=
  w.isClosedEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr w.image)

@[simp] theorem SegmentWitness.homeomorph_coe {Z : Set Space} (w : SegmentWitness Z)
    (s : unitInterval) : (w.homeomorph s).1 = w.param s := rfl

end Topo.MarkedSphere

namespace Topo.GenusTwoCoverInputs
open GenusTwo SurfaceCurves

/-- Two continuous lifts on a connected parameter space differ by one
constant deck choice. This uses the actual two-point fibers and Hausdorffness. -/
theorem lifts_eq_or_deck {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    (C : Cover) (g h : Y → Space) (hg : Continuous g) (hh : Continuous h)
    (hover : ∀ y, C.p (g y) = C.p (h y))
    (hn : ∀ y, C.p (h y) ∉ MarkedSphere.marks) :
    g = h ∨ g = C.deck ∘ h := by
  have : T2Space Space := C.regular.1
  let A : Set Y := {y | g y = h y}
  let B : Set Y := {y | g y = C.deck (h y)}
  have hA : IsClosed A := isClosed_eq hg hh
  have hB : IsClosed B := isClosed_eq hg (C.deck.continuous.comp hh)
  have hcover : Set.univ ⊆ A ∪ B := by
    intro y _
    exact (C.fibers (h y) (g y)).mp (hover y).symm
  have hd : Set.univ ∩ (A ∩ B) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro y ⟨_, ha, hb⟩
    exact hn y ((C.fixed_iff (h y)).mp (hb.symm.trans ha))
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_univ
    A B hA hB hcover hd with ha | hb
  · exact Or.inl (funext fun y ↦ ha (mem_univ y))
  · exact Or.inr (funext fun y ↦ hb (mem_univ y))

def openParameter (s : OpenInterval) : unitInterval := ⟨s.1, s.2.1.le, s.2.2.le⟩

theorem openParameter_continuous : Continuous openParameter :=
  continuous_subtype_val.subtype_mk _

theorem openParameter_ne_zero (s : OpenInterval) : openParameter s ≠ 0 := by
  intro h
  have he := congrArg Subtype.val h
  exact s.2.1.ne' he

theorem openParameter_ne_one (s : OpenInterval) : openParameter s ≠ 1 := by
  intro h
  have he := congrArg Subtype.val h
  exact s.2.2.ne he

/-- An embedded interval in the lift of an arc, with branch endpoints and
no branch point in its interior, projects injectively to that arc. -/
theorem projected_interval_injective (C : Cover) (hL : UnbranchedHomotopyLifting)
    {Z : Set Sphere} (b : MarkedSphere.SegmentWitness Z)
    (g : C(unitInterval, Space)) (hg : Function.Injective g)
    (hZ : ∀ s, C.p (g s) ∈ Z)
    (hn : ∀ s, s ≠ 0 → s ≠ 1 → C.p (g s) ∉ MarkedSphere.marks)
    (h0 : C.p (g 0) ∈ MarkedSphere.marks) (h1 : C.p (g 1) ∈ MarkedSphere.marks) :
    Function.Injective (C.p ∘ g) := by
  let e := b.homeomorph
  let r : C(unitInterval, unitInterval) :=
    ⟨fun s ↦ e.symm ⟨C.p (g s), hZ s⟩,
      e.symm.continuous.comp ((C.p.continuous.comp g.continuous).subtype_mk _)⟩
  have hr (s) : b.param (r s) = C.p (g s) := by
    exact congrArg Subtype.val (e.apply_symm_apply ⟨C.p (g s), hZ s⟩)
  obtain ⟨f, hf⟩ := interval_lift C hL ⟨b.param, b.continuous⟩ b.avoids
    b.first b.last b.start b.finish
  have : PreconnectedSpace OpenInterval :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have he := lifts_eq_or_deck C (g ∘ openParameter) (f ∘ r ∘ openParameter)
    (g.continuous.comp openParameter_continuous)
    (f.continuous.comp (r.continuous.comp openParameter_continuous))
    (fun s ↦ ((hf _).trans (hr _)).symm)
    (fun s ↦ by
      change C.p (f (r (openParameter s))) ∉ MarkedSphere.marks
      rw [hf]
      change b.param (r (openParameter s)) ∉ MarkedSphere.marks
      rw [hr]
      exact hn _ (openParameter_ne_zero s) (openParameter_ne_one s))
  intro s t hst
  change C.p (g s) = C.p (g t) at hst
  by_cases hm : C.p (g s) ∈ MarkedSphere.marks
  · exact hg (C.fiber_eq_at_branch hm hst.symm |>.symm)
  have hs0 : s ≠ 0 := fun he ↦ hm (he ▸ h0)
  have hs1 : s ≠ 1 := fun he ↦ hm (he ▸ h1)
  have ht0 : t ≠ 0 := fun he ↦ hm (hst.symm ▸ (he ▸ h0))
  have ht1 : t ≠ 1 := fun he ↦ hm (hst.symm ▸ (he ▸ h1))
  have strict (u : unitInterval) (hu0 : u ≠ 0) (hu1 : u ≠ 1) :
      (u : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    exact ⟨lt_of_le_of_ne u.2.1 (fun h ↦ hu0 (Subtype.ext h.symm)),
      lt_of_le_of_ne u.2.2 (fun h ↦ hu1 (Subtype.ext h))⟩
  let so : OpenInterval := ⟨s.1, strict s hs0 hs1⟩
  let to' : OpenInterval := ⟨t.1, strict t ht0 ht1⟩
  have hrt : r s = r t := b.injective ((hr s).trans (hst.trans (hr t).symm))
  apply hg
  rcases he with he | he
  · have hgs := congrFun he so
    have hgt := congrFun he to'
    change g s = f (r s) at hgs
    change g t = f (r t) at hgt
    rw [hgs, hgt, hrt]
  · have hgs := congrFun he so
    have hgt := congrFun he to'
    change g s = C.deck (f (r s)) at hgs
    change g t = C.deck (f (r t)) at hgt
    rw [hgs, hgt, hrt]

/-- A continuous interval lying in an arc and joining its two branch
endpoints covers the entire arc; this is an interval intermediate-value proof. -/
theorem range_eq_segment_of_endpoints {Z : Set Sphere}
    (b : MarkedSphere.SegmentWitness Z) (q : C(unitInterval, Sphere))
    (hZ : ∀ s, q s ∈ Z) (h0 : q 0 ∈ MarkedSphere.marks)
    (h1 : q 1 ∈ MarkedSphere.marks) (hne : q 0 ≠ q 1) : Set.range q = Z := by
  let e := b.homeomorph
  let r : C(unitInterval, unitInterval) :=
    ⟨fun s ↦ e.symm ⟨q s, hZ s⟩, e.symm.continuous.comp (q.continuous.subtype_mk _)⟩
  have hr (s) : b.param (r s) = q s :=
    congrArg Subtype.val (e.apply_symm_apply ⟨q s, hZ s⟩)
  have hend (s : unitInterval) (hs : q s ∈ MarkedSphere.marks) :
      r s = 0 ∨ r s = 1 := by
    by_cases hz : r s = 0
    · exact Or.inl hz
    by_cases ho : r s = 1
    · exact Or.inr ho
    exact False.elim (b.avoids (r s) hz ho ((hr s).symm ▸ hs))
  have hrne : r 0 ≠ r 1 := by
    intro he
    exact hne ((hr 0).symm.trans ((congrArg b.param he).trans (hr 1)))
  have hc : Continuous (fun s ↦ (r s : ℝ)) := continuous_subtype_val.comp r.continuous
  have hsurj : Function.Surjective r := by
    intro u
    rcases hend 0 h0 with hz | ho <;> rcases hend 1 h1 with hz' | ho'
    · exact False.elim (hrne (hz.trans hz'.symm))
    · have h := isPreconnected_univ.intermediate_value (mem_univ (0 : unitInterval))
        (mem_univ (1 : unitInterval)) hc.continuousOn
      have hu : (u : ℝ) ∈ Set.Icc (r 0 : ℝ) (r 1 : ℝ) := by
        simp [hz, ho']
      obtain ⟨s, _, hs⟩ := h hu
      exact ⟨s, Subtype.ext hs⟩
    · have h := isPreconnected_univ.intermediate_value (mem_univ (1 : unitInterval))
        (mem_univ (0 : unitInterval)) hc.continuousOn
      have hu : (u : ℝ) ∈ Set.Icc (r 1 : ℝ) (r 0 : ℝ) := by
        simp [hz', ho]
      obtain ⟨s, _, hs⟩ := h hu
      exact ⟨s, Subtype.ext hs⟩
    · exact False.elim (hrne (ho.trans ho'.symm))
  apply Set.Subset.antisymm
  · rintro _ ⟨s, rfl⟩
    exact hZ s
  · intro x hx
    obtain ⟨u, rfl⟩ := b.image.symm ▸ hx
    obtain ⟨s, hs⟩ := hsurj u
    exact ⟨s, (hr s).symm.trans (congrArg b.param hs)⟩

theorem projected_interval_witness (C : Cover) (hL : UnbranchedHomotopyLifting)
    {Z : Set Sphere} (b : MarkedSphere.SegmentWitness Z)
    (g : C(unitInterval, Space)) (hg : Function.Injective g)
    (hZ : ∀ s, C.p (g s) ∈ Z)
    (hn : ∀ s, s ≠ 0 → s ≠ 1 → C.p (g s) ∉ MarkedSphere.marks)
    (j k : MarkedSphere.Mark) (hjk : j ≠ k)
    (h0 : C.p (g 0) = MarkedSphere.mark j) (h1 : C.p (g 1) = MarkedSphere.mark k) :
    ∃ w : MarkedSphere.SegmentWitness Z,
      w.first = j ∧ w.last = k ∧ ∀ s, w.param s = C.p (g s) := by
  let q : C(unitInterval, Sphere) := ⟨C.p ∘ g, C.p.continuous.comp g.continuous⟩
  have hm0 : q 0 ∈ MarkedSphere.marks := ⟨j, h0.symm⟩
  have hm1 : q 1 ∈ MarkedSphere.marks := ⟨k, h1.symm⟩
  have hne : q 0 ≠ q 1 := by
    intro he
    exact hjk (MarkedSphere.mark_injective (h0.symm.trans (he.trans h1)))
  let w : MarkedSphere.SegmentWitness Z :=
    ⟨j, k, hjk, q, q.continuous, projected_interval_injective C hL b g hg hZ hn hm0 hm1,
      range_eq_segment_of_endpoints b q hZ hm0 hm1 hne, h0, h1, hn⟩
  exact ⟨w, rfl, rfl, fun _ ↦ rfl⟩

/-- Projection of a W-fixed upstairs isotopy gives a homotopy whose
interior avoids ALL six marks at every time, as required by the corrected PA. -/
theorem proper_homotopy_of_weierstrass_isotopy (C : Cover)
    (hL : UnbranchedHomotopyLifting) {Z W : Set Sphere}
    (a : MarkedSphere.SegmentWitness Z) (b : MarkedSphere.SegmentWitness W)
    (H : AmbientIsotopy C.weierstrass)
    (himage : H.slice 1 '' (C.p ⁻¹' Z) = C.p ⁻¹' W) :
    GenusTwoSphereInputs.ProperHomotopic Z W := by
  obtain ⟨f, hf⟩ := interval_lift C hL ⟨a.param, a.continuous⟩ a.avoids
    a.first a.last a.start a.finish
  have hfi : Function.Injective f := by
    intro s t he
    apply a.injective
    exact (hf s).symm.trans ((congrArg C.p he).trans (hf t))
  have hstart : C.p (f 0) = MarkedSphere.mark a.first := (hf 0).trans a.start
  have hfinish : C.p (f 1) = MarkedSphere.mark a.last := (hf 1).trans a.finish
  have hw0 : f 0 ∈ C.weierstrass := ⟨a.first, hstart.symm⟩
  have hw1 : f 1 ∈ C.weierstrass := ⟨a.last, hfinish.symm⟩
  have havoid (s t : unitInterval) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
      C.p (H.slice t (f s)) ∉ MarkedSphere.marks := by
    intro hm
    have hw : H.slice t (f s) ∈ C.weierstrass := hm
    have hfW := (H.mem_fixedSet_iff t (f s)).mp hw
    apply a.avoids s hs0 hs1
    change C.p (f s) ∈ MarkedSphere.marks at hfW
    rw [hf] at hfW
    exact hfW
  let g : C(unitInterval, Space) :=
    ⟨H.slice 1 ∘ f, (H.slice 1).continuous.comp f.continuous⟩
  have hgZ (s : unitInterval) : C.p (g s) ∈ W := by
    have hz : C.p (f s) ∈ Z := a.image ▸ ⟨s, (hf s).symm⟩
    have hw : g s ∈ H.slice 1 '' (C.p ⁻¹' Z) := ⟨f s, hz, rfl⟩
    rw [himage] at hw
    exact hw
  have hg0 : C.p (g 0) = MarkedSphere.mark a.first := by
    change C.p (H.slice 1 (f 0)) = _
    rw [H.fixed 1 _ hw0, hstart]
  have hg1 : C.p (g 1) = MarkedSphere.mark a.last := by
    change C.p (H.slice 1 (f 1)) = _
    rw [H.fixed 1 _ hw1, hfinish]
  obtain ⟨b', hbfirst, hblast, hbparam⟩ := projected_interval_witness C hL b g
    ((H.slice 1).injective.comp hfi) hgZ (fun s ↦ havoid s 1)
    a.first a.last a.distinct hg0 hg1
  let hom : C(unitInterval × unitInterval, Sphere) :=
    ⟨fun q ↦ C.p (H.slice q.2 (f q.1)),
      C.p.continuous.comp (H.continuous.comp
        ((f.continuous.comp continuous_fst).prodMk continuous_snd))⟩
  refine ⟨a, b', hbfirst.symm, hblast.symm, hom, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    change C.p (H.slice 0 (f s)) = a.param s
    rw [H.at_zero]
    exact hf s
  · intro s
    exact (hbparam s).symm
  · intro t
    change C.p (H.slice t (f 0)) = _
    rw [H.fixed t _ hw0, hstart]
  · intro t
    change C.p (H.slice t (f 1)) = _
    rw [H.fixed t _ hw1, hfinish]
  · exact havoid

theorem isotopic_downstairs_of_weierstrass_isotopy (C : Cover)
    (hL : UnbranchedHomotopyLifting) (hPA : GenusTwoSphereInputs.ProperArcBaer)
    (a b : MarkedSphere.Arc) (ha : ¬ a.Loop) (hb : ¬ b.Loop)
    (hi : AmbientIsotopic C.weierstrass (C.p ⁻¹' a.1) (C.p ⁻¹' b.1)) :
    AmbientIsotopic MarkedSphere.marks a.1 b.1 := by
  obtain ⟨wa⟩ := a.nonloop_iff_segment.mp ha
  obtain ⟨wb⟩ := b.nonloop_iff_segment.mp hb
  obtain ⟨H, hH⟩ := hi
  exact hPA a.1 b.1 (proper_homotopy_of_weierstrass_isotopy C hL wa wb H hH)

/-- A relative upstairs version of the dictionary is injective. This does
not identify W-fixed isotopy with the ordinary curve equivalence relation. -/
theorem weierstrass_isotopy_iff_downstairs (C : Cover)
    (hL : UnbranchedHomotopyLifting) (hPA : GenusTwoSphereInputs.ProperArcBaer)
    (a b : MarkedSphere.Arc) (ha : ¬ a.Loop) (hb : ¬ b.Loop) :
    AmbientIsotopic C.weierstrass (C.p ⁻¹' a.1) (C.p ⁻¹' b.1) ↔
      AmbientIsotopic MarkedSphere.marks a.1 b.1 := by
  constructor
  · exact isotopic_downstairs_of_weierstrass_isotopy C hL hPA a b ha hb
  · rintro ⟨H, hH⟩
    refine ⟨C.liftIsotopy hL H, ?_⟩
    rw [C.liftIsotopy_image_preimage, hH]

end Topo.GenusTwoCoverInputs

namespace Topo.GenusTwoDictionary
open GenusTwoCoverInputs SurfaceCurves

/-- Alternative exact formulation of the outstanding adjustment: upgrade
ordinary curve isotopy to W-relative isotopy ONLY for full non-loop lifts.
This is an equivalence of goals, not a proof of the upgrade. -/
theorem psi_injective_iff_weierstrass_upgrade (C : Cover)
    (hL : UnbranchedHomotopyLifting) (hPA : GenusTwoSphereInputs.ProperArcBaer)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement) :
    Function.Injective (psi C hL hJ hA) ↔
      ∀ (a b : MarkedSphere.Arc) (_ha : ¬ a.Loop) (_hb : ¬ b.Loop),
        Isotopic (C.p ⁻¹' a.1) (C.p ⁻¹' b.1) →
          AmbientIsotopic C.weierstrass (C.p ⁻¹' a.1) (C.p ⁻¹' b.1) := by
  constructor
  · intro hinj a b ha hb hi
    apply (weierstrass_isotopy_iff_downstairs C hL hPA a b ha hb).mpr
    apply (arcVertex_eq_iff hA a b ha hb).mp
    exact hinj ((psi_eq_iff_lifts_isotopic C hL hJ hA a b ha hb).mpr hi)
  · intro hu a b he
    have har := representative_nonloop a
    have hbr := representative_nonloop b
    have hi := (classOf_eq_iff
      (GenusTwoPreimages.arcPreimageCurve C hL hJ hA a.1.rep.1 har)
      (GenusTwoPreimages.arcPreimageCurve C hL hJ hA b.1.rep.1 hbr)).mp
        (congrArg Subtype.val he)
    have hr := hu a.1.rep.1 b.1.rep.1 har hbr hi
    have hd := isotopic_downstairs_of_weierstrass_isotopy C hL hPA _ _ har hbr hr
    have hv := (arcVertex_eq_iff hA _ _ har hbr).mpr hd
    exact (arcVertex_representative hA a).symm.trans
      (hv.trans (arcVertex_representative hA b))

end Topo.GenusTwoDictionary
