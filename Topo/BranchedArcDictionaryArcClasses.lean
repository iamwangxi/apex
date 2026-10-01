import Topo.BranchedArcDictionaryRelative

/-! The same dictionary on ALL non-loop arc classes. Downstairs
essentiality is proved from the existing arc-complement input, so the
essential-vertex subtype in X imposes no additional restriction. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwoDictionary
open GenusTwoCoverInputs

abbrev NonloopArcClass := {a : MarkedSphere.ArcClass // ¬ a.Loop}

theorem nonloop_class_essential (hA : GenusTwoSphereClassical.ArcComplement)
    (a : MarkedSphere.ArcClass) (ha : ¬ a.Loop) : a.Essential := by
  obtain ⟨r, rfl⟩ := Quotient.mk_surjective a
  exact MarkedSphere.nonloop_essential_of_arcComplement hA r ha

def nonloopClassEquiv (hA : GenusTwoSphereClassical.ArcComplement) :
    NonloopArcClass ≃ GenusTwoSphere.Vertex where
  toFun a := ⟨⟨a.1, nonloop_class_essential hA a.1 a.2⟩, a.2⟩
  invFun v := ⟨v.1.1, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Ψ on the literal non-loop quotient, equivalent to the X-vertex version. -/
def psiArcClass (C : Cover) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement) :
    NonloopArcClass → NonseparatingClass := psi C hL hJ hA ∘ nonloopClassEquiv hA

theorem psiArcClass_mk (C : Cover) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (a : MarkedSphere.Arc) (ha : ¬ a.Loop) :
    psiArcClass C hL hJ hA ⟨MarkedSphere.ArcClass.mk a, ha⟩ =
      liftedClass C hL hJ hA a ha := psi_arcVertex C hL hJ hA a ha

theorem psiArcClass_surjective (C : Cover) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (hCC : ChangeCoordinates) (hMC : SymmetricMappingClasses) :
    Function.Surjective (psiArcClass C hL hJ hA) :=
  (psi_surjective C hL hJ hA hCC hMC).comp (nonloopClassEquiv hA).surjective

theorem psiArcClass_injective_iff (C : Cover) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement) :
    Function.Injective (psiArcClass C hL hJ hA) ↔ Function.Injective (psi C hL hJ hA) := by
  constructor
  · intro hi a b he
    have hpre := hi (show psiArcClass C hL hJ hA ((nonloopClassEquiv hA).symm a) =
        psiArcClass C hL hJ hA ((nonloopClassEquiv hA).symm b) from by
      simpa only [psiArcClass, Function.comp_apply, Equiv.apply_symm_apply] using he)
    exact (nonloopClassEquiv hA).symm.injective hpre
  · intro hi
    exact hi.comp (nonloopClassEquiv hA).injective

/-- H supplies a cover value; all other parameters remain independently
named, rather than an undifferentiated classical-input package. -/
theorem dictionary_surjection_from_H (hH : CoverExists) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (hCC : ChangeCoordinates) (hMC : SymmetricMappingClasses) :
    ∃ C : Cover, Function.Surjective (psiArcClass C hL hJ hA) := by
  obtain ⟨C⟩ := hH
  exact ⟨C, psiArcClass_surjective C hL hJ hA hCC hMC⟩

end Topo.GenusTwoDictionary
