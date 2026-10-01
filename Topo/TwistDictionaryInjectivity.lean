import Topo.BranchedArcDictionaryHalfTwistTransport

/-! General injectivity of Ψ under the three separately stated general
classical twist/collar inputs. The existing BH input acts on constructed
homeomorphisms; no curve descent or symmetric minimal representative is assumed. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwoCoverInputs
open GenusTwo SurfaceCurves TwistModel TwistClassical GenusTwoPreimages

theorem over_inverse (C : Cover) (f : Space ≃ₜ Space) (g : Sphere ≃ₜ Sphere)
    (hover : ∀ x, C.p (f x) = g (C.p x)) (x : Space) :
    C.p (f.symm x) = g.symm (C.p x) := by
  apply g.injective
  rw [← hover, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

theorem relativeIdentity_of_BH_over (C : Cover) (hBH : BirmanHilden)
    (f : Space ≃ₜ Space) (g : Sphere ≃ₜ Sphere)
    (hf : FiberPreserving C f) (hi : IsotopicToIdentity f)
    (hover : ∀ x, C.p (f x) = g (C.p x)) : RelativeIdentity MarkedSphere.marks g := by
  obtain ⟨H, hend, hF⟩ := hBH C f hf hi
  let D := descendMotion C H hF
  refine ⟨D, ?_⟩
  apply downstairs_unique C f
  · intro x
    rw [← hend]
    exact descendMotion_over C H hF 1 x
  · exact hover

/-- The hard reverse direction. Isotopic lifted curves give twists in
the same mapping class (up to sign); BH descends that identity, and the
general marked-sphere half-twist rigidity identifies the original arcs. -/
theorem nonloop_isotopy_descends_by_twists (C : Cover)
    (hL : UnbranchedHomotopyLifting) (hJ : GenusTwoSphereClassical.Jordan)
    (hA : GenusTwoSphereClassical.ArcComplement) (hBH : BirmanHilden)
    (hE : EquivariantCollar) (hT : TwistComparison) (hR : HalfTwistRigidity)
    (a b : MarkedSphere.Arc) (ha : ¬ a.Loop) (hb : ¬ b.Loop)
    (hi : Isotopic (C.p ⁻¹' a.1) (C.p ⁻¹' b.1)) :
    AmbientIsotopic MarkedSphere.marks a.1 b.1 := by
  have : T2Space Space := C.regular.1
  have : ConnectedSpace Space := C.regular.2.1
  let : ChartedSpace ℂ Space := Classical.choice C.regular.2.2
  obtain ⟨N, hN⟩ := symmetric_preimage_collar C hL hE a ha
  obtain ⟨M, hM⟩ := symmetric_preimage_collar C hL hE b hb
  let f := N.globalTwist
  let k := M.globalTwist
  let g := collarDownTwist C N hN
  let l := collarDownTwist C M hM
  have hf : FiberPreserving C f :=
    fiberPreserving_of_commutes C f (symmetric_twist_commutes C _ N hN)
  have hk : FiberPreserving C k :=
    fiberPreserving_of_commutes C k (symmetric_twist_commutes C _ M hM)
  have hfOver (x) : C.p (f x) = g (C.p x) := (collarDownTwist_over C N hN x).symm
  have hkOver (x) : C.p (k x) = l (C.p x) := (collarDownTwist_over C M hM x).symm
  have hnHalf : Nonempty (HalfTwist MarkedSphere.marks a.1 g) :=
    collarDownTwist_halfTwist C a.1 N hN
  have hmHalf : Nonempty (HalfTwist MarkedSphere.marks b.1 l) :=
    collarDownTwist_halfTwist C b.1 M hM
  apply hR MarkedSphere.marks MarkedSphere.marks_finite
    (by rw [MarkedSphere.marks_card]; norm_num) a.1 b.1 g l hnHalf hmHalf
  rcases hT Space (arcPreimageCurve C hL hJ hA a ha)
      (arcPreimageCurve C hL hJ hA b hb) N M hi with ht | ht
  · left
    apply relativeIdentity_of_BH_over C hBH (f.trans k.symm) (g.trans l.symm)
      (hf.trans hk.symm) ht
    intro x
    change C.p (k.symm (f x)) = l.symm (g (C.p x))
    rw [over_inverse C k l hkOver, hfOver]
  · right
    apply relativeIdentity_of_BH_over C hBH (f.trans k) (g.trans l)
      (hf.trans hk) ht
    intro x
    change C.p (k (f x)) = l (g (C.p x))
    rw [hkOver, hfOver]

/-- The exact symmetric endpoint required by the original stabilizer
reduction now exists, obtained by lifting the proved downstairs isotopy. -/
theorem symmetric_endpoint_of_lift_isotopy (C : Cover)
    (hL : UnbranchedHomotopyLifting) (hJ : GenusTwoSphereClassical.Jordan)
    (hA : GenusTwoSphereClassical.ArcComplement) (hBH : BirmanHilden)
    (hE : EquivariantCollar) (hT : TwistComparison) (hR : HalfTwistRigidity)
    (a b : MarkedSphere.Arc) (ha : ¬ a.Loop) (hb : ¬ b.Loop)
    (hi : Isotopic (C.p ⁻¹' a.1) (C.p ⁻¹' b.1)) :
    ∃ f : Space ≃ₜ Space, FiberPreserving C f ∧ IsotopicToIdentity f ∧
      f '' (C.p ⁻¹' a.1) = C.p ⁻¹' b.1 :=
  (relative_isotopy_iff_symmetric_transport C hL hBH a.1 b.1).mp
    (nonloop_isotopy_descends_by_twists C hL hJ hA hBH hE hT hR a b ha hb hi)

/-- The full endpoint-adjusted fiber-preserving motion promised by the
original BranchedArcDictionary reduction, now derived rather than assumed. -/
theorem fiber_motion_of_lift_isotopy (C : Cover)
    (hL : UnbranchedHomotopyLifting) (hJ : GenusTwoSphereClassical.Jordan)
    (hA : GenusTwoSphereClassical.ArcComplement) (hBH : BirmanHilden)
    (hE : EquivariantCollar) (hT : TwistComparison) (hR : HalfTwistRigidity)
    (a b : MarkedSphere.Arc) (ha : ¬ a.Loop) (hb : ¬ b.Loop)
    (hi : Isotopic (C.p ⁻¹' a.1) (C.p ⁻¹' b.1)) :
    ∃ H : Motion Space, H.slice 1 '' (C.p ⁻¹' a.1) = C.p ⁻¹' b.1 ∧
      ∀ t, FiberPreserving C (H.slice t) := by
  obtain ⟨f, hf, hid, himage⟩ :=
    symmetric_endpoint_of_lift_isotopy C hL hJ hA hBH hE hT hR a b ha hb hi
  obtain ⟨H, hend, hF⟩ := hBH C f hf hid
  refine ⟨H, ?_, hF⟩
  rw [hend]
  exact himage

theorem weierstrass_upgrade_by_twists (C : Cover)
    (hL : UnbranchedHomotopyLifting) (hJ : GenusTwoSphereClassical.Jordan)
    (hA : GenusTwoSphereClassical.ArcComplement) (hBH : BirmanHilden)
    (hE : EquivariantCollar) (hT : TwistComparison) (hR : HalfTwistRigidity)
    (a b : MarkedSphere.Arc) (ha : ¬ a.Loop) (hb : ¬ b.Loop)
    (hi : Isotopic (C.p ⁻¹' a.1) (C.p ⁻¹' b.1)) :
    AmbientIsotopic C.weierstrass (C.p ⁻¹' a.1) (C.p ⁻¹' b.1) := by
  obtain ⟨H, himage, hF⟩ :=
    fiber_motion_of_lift_isotopy C hL hJ hA hBH hE hT hR a b ha hb hi
  exact ⟨fiberMotionRelative C H hF, himage⟩

end Topo.GenusTwoCoverInputs

namespace Topo.GenusTwoDictionary
open GenusTwoCoverInputs TwistClassical

theorem psi_injective (C : Cover) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (hBH : BirmanHilden) (hE : EquivariantCollar) (hT : TwistComparison)
    (hR : HalfTwistRigidity) : Function.Injective (psi C hL hJ hA) :=
  (psi_injective_iff_symmetric_endpoint C hL hBH hJ hA).mpr
    (symmetric_endpoint_of_lift_isotopy C hL hJ hA hBH hE hT hR)

theorem psiArcClass_injective (C : Cover) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (hBH : BirmanHilden) (hE : EquivariantCollar) (hT : TwistComparison)
    (hR : HalfTwistRigidity) : Function.Injective (psiArcClass C hL hJ hA) :=
  (psiArcClass_injective_iff C hL hJ hA).mpr (psi_injective C hL hJ hA hBH hE hT hR)

theorem psiArcClass_bijective (C : Cover) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (hBH : BirmanHilden) (hE : EquivariantCollar) (hT : TwistComparison)
    (hR : HalfTwistRigidity) (hCC : ChangeCoordinates) (hMC : SymmetricMappingClasses) :
    Function.Bijective (psiArcClass C hL hJ hA) :=
  ⟨psiArcClass_injective C hL hJ hA hBH hE hT hR, psiArcClass_surjective C hL hJ hA hCC hMC⟩

def nonloopDictionaryEquiv (C : Cover) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (hBH : BirmanHilden) (hE : EquivariantCollar) (hT : TwistComparison)
    (hR : HalfTwistRigidity) (hCC : ChangeCoordinates) (hMC : SymmetricMappingClasses) :
    NonloopArcClass ≃ NonseparatingClass :=
  Equiv.ofBijective (psiArcClass C hL hJ hA)
    (psiArcClass_bijective C hL hJ hA hBH hE hT hR hCC hMC)

@[simp] theorem nonloopDictionaryEquiv_apply (C : Cover) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (hBH : BirmanHilden) (hE : EquivariantCollar) (hT : TwistComparison)
    (hR : HalfTwistRigidity) (hCC : ChangeCoordinates) (hMC : SymmetricMappingClasses)
    (a : NonloopArcClass) :
    nonloopDictionaryEquiv C hL hJ hA hBH hE hT hR hCC hMC a = psiArcClass C hL hJ hA a := rfl

end Topo.GenusTwoDictionary
