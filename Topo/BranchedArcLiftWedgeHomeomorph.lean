import Topo.BranchedArcLiftWedge

/-! The concrete wedge witness has the topology of the standard quotient
of two circles with their basepoints identified. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwoPreimages

/-- The two basepoints of a coproduct of circles. -/
def AtJoint : Circle ⊕ Circle → Prop
  | Sum.inl z => z = 1
  | Sum.inr z => z = 1

def wedgeSetoid : Setoid (Circle ⊕ Circle) where
  r x y := x = y ∨ (AtJoint x ∧ AtJoint y)
  iseqv := ⟨fun _ ↦ Or.inl rfl, by
    intro x y h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm,
    by
      intro x y z hxy hyz
      rcases hxy with rfl | hxy
      · exact hyz
      rcases hyz with rfl | hyz
      · exact Or.inr hxy
      · exact Or.inr ⟨hxy.1, hyz.2⟩⟩

abbrev CircleWedge := Quotient wedgeSetoid
instance : CompactSpace CircleWedge := Quotient.compactSpace

namespace WedgeWitness
variable {Z : Set GenusTwo.Space} (a : WedgeWitness Z)

def sumParam : Circle ⊕ Circle → GenusTwo.Space := Sum.elim a.first a.second

theorem sumParam_continuous : Continuous a.sumParam :=
  a.first.continuous.sumElim a.second.continuous

private theorem sumParam_joint {x : Circle ⊕ Circle} (hx : AtJoint x) :
    a.sumParam x = a.joint := by
  cases x with
  | inl z => change z = 1 at hx; subst z; exact a.based_first
  | inr z => change z = 1 at hx; subst z; exact a.based_second

theorem sumParam_eq_iff (x y : Circle ⊕ Circle) :
    a.sumParam x = a.sumParam y ↔ wedgeSetoid.r x y := by
  constructor
  · intro he
    cases x with
    | inl z =>
      cases y with
      | inl w => exact Or.inl (congrArg Sum.inl (a.embedding_first.injective he))
      | inr w =>
        have hi : a.first z ∈ Set.range a.first ∩ Set.range a.second :=
          ⟨⟨z, rfl⟩, ⟨w, he.symm⟩⟩
        have hj : a.first z = a.joint := mem_singleton_iff.mp (a.intersection.le hi)
        exact Or.inr ⟨a.embedding_first.injective (hj.trans a.based_first.symm),
          a.embedding_second.injective (he.symm.trans (hj.trans a.based_second.symm))⟩
    | inr z =>
      cases y with
      | inl w =>
        have hi : a.second z ∈ Set.range a.first ∩ Set.range a.second :=
          ⟨⟨w, he.symm⟩, ⟨z, rfl⟩⟩
        have hj : a.second z = a.joint := mem_singleton_iff.mp (a.intersection.le hi)
        exact Or.inr ⟨a.embedding_second.injective (hj.trans a.based_second.symm),
          a.embedding_first.injective (he.symm.trans (hj.trans a.based_first.symm))⟩
      | inr w => exact Or.inl (congrArg Sum.inr (a.embedding_second.injective he))
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · exact (a.sumParam_joint hx).trans (a.sumParam_joint hy).symm

def quotientParam : CircleWedge → Z :=
  Quotient.lift (fun x ↦ ⟨a.sumParam x, by
    cases x with
    | inl z => exact a.cover.le (Or.inl ⟨z, rfl⟩)
    | inr z => exact a.cover.le (Or.inr ⟨z, rfl⟩)⟩)
    (fun x y h ↦ Subtype.ext ((a.sumParam_eq_iff x y).mpr h))

theorem quotientParam_continuous : Continuous a.quotientParam :=
  (a.sumParam_continuous.subtype_mk _).quotient_lift _

theorem quotientParam_bijective : Function.Bijective a.quotientParam := by
  constructor
  · intro x y he
    induction x, y using Quotient.inductionOn₂ with
    | h x y =>
      apply Quotient.sound
      exact (a.sumParam_eq_iff x y).mp (congrArg Subtype.val he)
  · intro z
    rcases a.cover.ge z.2 with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact ⟨⟦Sum.inl x⟧, Subtype.ext hx⟩
    · exact ⟨⟦Sum.inr x⟧, Subtype.ext hx⟩

/-- A literal homeomorphism to the full subset with its subspace topology. -/
def homeomorph [T2Space GenusTwo.Space] : CircleWedge ≃ₜ Z :=
  a.quotientParam_continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective a.quotientParam a.quotientParam_bijective)

end WedgeWitness

/-- The full loop lift is homeomorphic to the usual circle wedge. -/
theorem loop_preimage_homeomorphic_wedge (C : GenusTwoCoverInputs.Cover)
    (hL : GenusTwoCoverInputs.UnbranchedHomotopyLifting)
    {Z : Set MarkedSphere.Space} (a : MarkedSphere.CircleWitness Z) :
    Nonempty (CircleWedge ≃ₜ (C.p ⁻¹' Z)) := by
  have : T2Space GenusTwo.Space := C.regular.1
  obtain ⟨w⟩ := loop_preimage_wedge C hL a
  exact ⟨w.homeomorph⟩

end Topo.GenusTwoPreimages
