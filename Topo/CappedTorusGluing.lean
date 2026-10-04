import Topo.CappedTorusCapping

/-! Gluing the specified one-holed model to a disk along the literal circle
produces the specified capped polygon.  This is an actual homeomorphism,
not a new model-identification input. -/
noncomputable section
open Set Topology

namespace Topo.CappedTorusModel.CappedPolygon

abbrev Pieces := OneHoledTorus.Space ⊕ Disk

def attachingRelation (x y : Pieces) : Prop :=
  ∃ z : Circle,
    x = Sum.inl (OneHoledTorus.projection (OneHoledTorus.innerPoint z)) ∧
    y = Sum.inr (GenusTwo.boundaryPoint z)

def gluingSetoid : Setoid Pieces := Relation.EqvGen.setoid attachingRelation
abbrev Glued := Quotient gluingSetoid

def glueMap : Pieces → Space := Sum.elim capInclude filling

theorem glueMap_continuous : Continuous glueMap :=
  continuous_sum_dom.mpr ⟨capInclude_continuous, filling_continuous⟩

theorem glueMap_attaching {x y : Pieces} (h : attachingRelation x y) :
    glueMap x = glueMap y := by
  obtain ⟨z, rfl, rfl⟩ := h
  exact (filling_boundaryPoint z).symm

theorem glueMap_related {x y : Pieces} (h : Relation.EqvGen attachingRelation x y) :
    glueMap x = glueMap y := by
  induction h with
  | rel x y h => exact glueMap_attaching h
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem cross_related {a : OneHoledTorus.Space} {y : Disk}
    (h : capInclude a = filling y) :
    Relation.EqvGen attachingRelation (Sum.inl a) (Sum.inr y) := by
  induction a using Quotient.inductionOn with | _ x =>
  have hylt : ‖(fillingPoint y).1‖ < 1 := by
    rw [fillingPoint_norm]
    have hy : ‖y.1‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using y.2
    linarith
  have he : fillingPoint y = annulusInclusion x := (interior_fiber hylt).mp h.symm
  have hn : ‖y.1‖ = 1 := by
    have hnorm := congrArg (fun z : Disk ↦ ‖z.1‖) he
    rw [fillingPoint_norm] at hnorm
    have hyl : ‖y.1‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using y.2
    change ‖y.1‖ / 2 = ‖x.1‖ at hnorm
    linarith [x.2.1]
  let z : Circle := ⟨y.1, by
    change y.1 ∈ Metric.sphere (0 : ℂ) 1
    simpa only [Metric.mem_sphere, dist_zero_right] using hn⟩
  have hx : x = OneHoledTorus.innerPoint z :=
    Subtype.ext (congrArg (fun w : Disk ↦ w.1) he).symm
  have hy : y = GenusTwo.boundaryPoint z := Subtype.ext rfl
  exact Relation.EqvGen.rel _ _ ⟨z, congrArg Sum.inl (congrArg OneHoledTorus.projection hx),
    congrArg Sum.inr hy⟩

theorem glueMap_eq_iff (x y : Pieces) :
    glueMap x = glueMap y ↔ Relation.EqvGen attachingRelation x y := by
  constructor
  · intro h
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        have he : a = b := capInclude_injective h
        subst b
        exact Relation.EqvGen.refl _
      | inr b => exact cross_related h
    | inr a =>
      cases y with
      | inl b => exact Relation.EqvGen.symm _ _ (cross_related h.symm)
      | inr b =>
        have he : a = b := filling_injective h
        subst b
        exact Relation.EqvGen.refl _
  · exact glueMap_related

def fromGlued : Glued → Space := Quotient.lift glueMap (fun _ _ h ↦ glueMap_related h)

theorem fromGlued_continuous : Continuous fromGlued :=
  continuous_quot_lift _ glueMap_continuous

theorem fromGlued_injective : Function.Injective fromGlued := by
  intro a b
  induction a using Quotient.inductionOn with | _ x =>
  induction b using Quotient.inductionOn with | _ y =>
  intro h
  exact Quotient.sound ((glueMap_eq_iff x y).mp h)

theorem fromGlued_surjective : Function.Surjective fromGlued := by
  intro y
  have hy : y ∈ Set.range capInclude ∪ Set.range filling := by
    rw [capped_cover]
    trivial
  rcases hy with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact ⟨Quotient.mk gluingSetoid (Sum.inl a), rfl⟩
  · exact ⟨Quotient.mk gluingSetoid (Sum.inr b), rfl⟩

instance : CompactSpace Glued := Quotient.compactSpace

def gluingHomeomorph : Glued ≃ₜ Space :=
  (Equiv.ofBijective fromGlued ⟨fromGlued_injective, fromGlued_surjective⟩).toHomeomorphOfContinuousClosed
     fromGlued_continuous (fromGlued_continuous.isClosedMap)

@[simp] theorem gluingHomeomorph_inl (a : OneHoledTorus.Space) :
    gluingHomeomorph (Quotient.mk gluingSetoid (Sum.inl a)) = capInclude a := rfl

@[simp] theorem gluingHomeomorph_inr (x : Disk) :
    gluingHomeomorph (Quotient.mk gluingSetoid (Sum.inr x)) = filling x := rfl

end Topo.CappedTorusModel.CappedPolygon
