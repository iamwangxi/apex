import Topo.BranchedArcDictionaryDictionary
import Topo.BranchedArcDictionaryDescent

/-! Proven reductions for the remaining injectivity problem.
The missing stabilizer/endpoint adjustment is NOT a classical input and
no unconditional injectivity or bijection is asserted in this module. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwoCoverInputs
open GenusTwo SurfaceCurves

theorem FiberPreserving.refl (C : Cover) : FiberPreserving C (Homeomorph.refl Space) :=
  ⟨Homeomorph.refl Sphere, Set.image_id _, fun _ ↦ rfl⟩

theorem FiberPreserving.trans {C : Cover} {f k : Space ≃ₜ Space}
    (hf : FiberPreserving C f) (hk : FiberPreserving C k) :
    FiberPreserving C (f.trans k) := by
  obtain ⟨g, hg, hover⟩ := hf
  obtain ⟨l, hl, kover⟩ := hk
  refine ⟨g.trans l, ?_, ?_⟩
  · change (l ∘ g) '' MarkedSphere.marks = MarkedSphere.marks
    calc
      (l ∘ g) '' MarkedSphere.marks = l '' (g '' MarkedSphere.marks) :=
        (Set.image_image l g MarkedSphere.marks).symm
      _ = MarkedSphere.marks := by rw [hg, hl]
  · intro x
    change C.p (k (f x)) = l (g (C.p x))
    rw [kover, hover]

theorem FiberPreserving.symm {C : Cover} {f : Space ≃ₜ Space}
    (hf : FiberPreserving C f) : FiberPreserving C f.symm := by
  obtain ⟨g, hg, hover⟩ := hf
  refine ⟨g.symm, ?_, ?_⟩
  · calc
      g.symm '' MarkedSphere.marks = g.symm '' (g '' MarkedSphere.marks) :=
        congrArg (Set.image g.symm) hg.symm
      _ = MarkedSphere.marks := by rw [Set.image_image]; simp
  · intro x
    apply g.injective
    rw [← hover, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

/-- For full preimages, relative downstairs isotopy is exactly the existence
of a symmetric, identity-isotopic endpoint carrying the preimages.
BH is used only in the reverse implication. -/
theorem relative_isotopy_iff_symmetric_transport (C : Cover)
    (hL : UnbranchedHomotopyLifting) (hBH : BirmanHilden) (Z W : Set Sphere) :
    AmbientIsotopic MarkedSphere.marks Z W ↔
      ∃ f : Space ≃ₜ Space, FiberPreserving C f ∧ IsotopicToIdentity f ∧
        f '' (C.p ⁻¹' Z) = C.p ⁻¹' W := by
  constructor
  · rintro ⟨H, hH⟩
    let L := C.liftMotion hL H
    refine ⟨L.slice 1, ?_, ⟨L, rfl⟩, ?_⟩
    · refine ⟨H.slice 1, ?_, C.liftIsotopy_over hL H 1⟩
      apply Set.Subset.antisymm
      · rintro _ ⟨b, hb, rfl⟩
        simpa only [H.fixed 1 b hb] using hb
      · intro b hb
        exact ⟨b, hb, H.fixed 1 b hb⟩
    · change (C.liftIsotopy hL H).slice 1 '' (C.p ⁻¹' Z) = _
      rw [C.liftIsotopy_image_preimage, hH]
  · rintro ⟨f, hf, hi, himage⟩
    exact isotopic_downstairs_of_BH C hBH f hf hi himage

/-- Concrete stabilizer correction. A symmetric transporter can be repaired
using a symmetric source stabilizer in the same mapping class.
The actual stabilizer `k` and its isotopy witness remain explicit data. -/
theorem descent_of_stabilizer_correction (C : Cover) (hBH : BirmanHilden)
    {Z W : Set Sphere} (f k : Space ≃ₜ Space)
    (hf : FiberPreserving C f) (hk : FiberPreserving C k)
    (himage : f '' (C.p ⁻¹' Z) = C.p ⁻¹' W)
    (hstab : k '' (C.p ⁻¹' Z) = C.p ⁻¹' Z)
    (hclass : IsotopicToIdentity (k.symm.trans f)) :
    AmbientIsotopic MarkedSphere.marks Z W := by
  apply isotopic_downstairs_of_BH C hBH (k.symm.trans f) (hk.symm.trans hf) hclass
  have hstabs : k.symm '' (C.p ⁻¹' Z) = C.p ⁻¹' Z := by
    calc
      k.symm '' (C.p ⁻¹' Z) = k.symm '' (k '' (C.p ⁻¹' Z)) :=
        congrArg (Set.image k.symm) hstab.symm
      _ = C.p ⁻¹' Z := by rw [Set.image_image]; simp
  change (f ∘ k.symm) '' (C.p ⁻¹' Z) = C.p ⁻¹' W
  calc
    (f ∘ k.symm) '' (C.p ⁻¹' Z) = f '' (k.symm '' (C.p ⁻¹' Z)) :=
      (Set.image_image f k.symm (C.p ⁻¹' Z)).symm
    _ = C.p ⁻¹' W := by rw [hstabs, himage]

end Topo.GenusTwoCoverInputs

namespace Topo.GenusTwoDictionary
open GenusTwoCoverInputs GenusTwoPreimages SurfaceCurves

theorem psi_eq_iff_lifts_isotopic (C : Cover) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (a b : MarkedSphere.Arc) (ha : ¬ a.Loop) (hb : ¬ b.Loop) :
    psi C hL hJ hA (arcVertex hA a ha) = psi C hL hJ hA (arcVertex hA b hb) ↔
      Isotopic (C.p ⁻¹' a.1) (C.p ⁻¹' b.1) := by
  rw [psi_arcVertex, psi_arcVertex, Subtype.ext_iff]
  exact classOf_eq_iff _ _

/-- This isolates the missing geometric statement without supplying it as
an input to the proved well-definedness or surjectivity theorems. -/
theorem psi_injective_iff_symmetric_endpoint (C : Cover)
    (hL : UnbranchedHomotopyLifting) (hBH : BirmanHilden)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement) :
    Function.Injective (psi C hL hJ hA) ↔
      ∀ (a b : MarkedSphere.Arc) (_ha : ¬ a.Loop) (_hb : ¬ b.Loop),
        Isotopic (C.p ⁻¹' a.1) (C.p ⁻¹' b.1) →
          ∃ f : GenusTwo.Space ≃ₜ GenusTwo.Space,
            FiberPreserving C f ∧ IsotopicToIdentity f ∧
              f '' (C.p ⁻¹' a.1) = C.p ⁻¹' b.1 := by
  constructor
  · intro hinj a b ha hb hi
    apply (relative_isotopy_iff_symmetric_transport C hL hBH a.1 b.1).mp
    apply (arcVertex_eq_iff hA a b ha hb).mp
    apply hinj
    exact (psi_eq_iff_lifts_isotopic C hL hJ hA a b ha hb).mpr hi
  · intro he a b hab
    let ar := a.1.rep.1
    let br := b.1.rep.1
    have har := representative_nonloop a
    have hbr := representative_nonloop b
    have hi : Isotopic (C.p ⁻¹' ar.1) (C.p ⁻¹' br.1) := by
      apply (classOf_eq_iff (arcPreimageCurve C hL hJ hA ar har)
        (arcPreimageCurve C hL hJ hA br hbr)).mp
      exact congrArg Subtype.val hab
    obtain ⟨f, hf, hid, himage⟩ := he ar br har hbr hi
    have hd := isotopic_downstairs_of_BH C hBH f hf hid himage
    have hv := (arcVertex_eq_iff hA ar br har hbr).mpr hd
    exact (arcVertex_representative hA a).symm.trans
      (hv.trans (arcVertex_representative hA b))

end Topo.GenusTwoDictionary
