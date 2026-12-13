import Topo.SeparatingCurveGeometry
import Mathlib.Topology.Separation.Regular

/-! The literal four-edge capped polygon.  This file proves facts about the
specified quotient; it does not assume a slope classification or a capping
theorem for curve classes. -/
noncomputable section
open Set Topology

namespace Topo.CappedTorusModel.CappedPolygon

abbrev Disk := GenusTwo.Disk

def edge (k : Fin 4) (t : unitInterval) : Disk :=
  GenusTwo.boundaryPoint (Circle.exp (2 * Real.pi * ((k : ℝ) + (t : ℝ)) / 4))

def edgeRelation (x y : Disk) : Prop :=
  ∃ j : Fin 2, ∃ t : unitInterval,
    x = edge ⟨j.val, by omega⟩ t ∧
    y = edge ⟨j.val + 2, by omega⟩ (unitInterval.symm t)

def polygonSetoid : Setoid Disk := Relation.EqvGen.setoid edgeRelation
abbrev Space := Quotient polygonSetoid
def projection : Disk → Space := Quotient.mk polygonSetoid

instance : CompactSpace Space := Quotient.compactSpace
instance : ConnectedSpace Space :=
  Quotient.mk_surjective.connectedSpace continuous_quotient_mk'

theorem projection_continuous : Continuous projection := continuous_quotient_mk'
theorem projection_surjective : Function.Surjective projection := Quotient.mk_surjective

theorem projection_eq_iff (x y : Disk) :
    projection x = projection y ↔ Relation.EqvGen edgeRelation x y := Quotient.eq

theorem edge_norm (k : Fin 4) (t : unitInterval) : ‖(edge k t).1‖ = 1 :=
  Circle.norm_coe _

theorem edge_continuous (k : Fin 4) : Continuous (edge k) := by
  unfold edge GenusTwo.boundaryPoint
  fun_prop

theorem paired_edges (j : Fin 2) (t : unitInterval) :
    projection (edge ⟨j.val, by omega⟩ t) =
      projection (edge ⟨j.val + 2, by omega⟩ (unitInterval.symm t)) :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨j, t, rfl, rfl⟩)

theorem related_eq_or_outer {x y : Disk} (h : Relation.EqvGen edgeRelation x y) :
    x = y ∨ (‖x.1‖ = 1 ∧ ‖y.1‖ = 1) := by
  induction h with
  | rel x y h =>
    obtain ⟨j, t, rfl, rfl⟩ := h
    exact Or.inr ⟨edge_norm _ _, edge_norm _ _⟩
  | refl x => exact Or.inl rfl
  | symm x y _ ih =>
    rcases ih with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  | trans x y z _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | h₁
    · exact ih₂
    rcases ih₂ with rfl | h₂
    · exact Or.inr h₁
    · exact Or.inr ⟨h₁.1, h₂.2⟩

theorem interior_fiber {x y : Disk} (hx : ‖x.1‖ < 1) :
    projection x = projection y ↔ x = y := by
  constructor
  · intro h
    rcases related_eq_or_outer ((projection_eq_iff x y).mp h) with h | h
    · exact h
    · exact False.elim ((ne_of_lt hx) h.1)
  · rintro rfl
    rfl

theorem projection_norm_eq {x y : Disk} (h : projection x = projection y) :
    ‖x.1‖ = ‖y.1‖ := by
  rcases related_eq_or_outer ((projection_eq_iff x y).mp h) with rfl | h
  · rfl
  · exact h.1.trans h.2.symm

def radius : Space → ℝ := Quotient.lift (fun x : Disk ↦ ‖x.1‖) (by
  intro x y h
  exact projection_norm_eq (Quotient.sound h))

@[simp] theorem radius_projection (x : Disk) : radius (projection x) = ‖x.1‖ := rfl

theorem radius_continuous : Continuous radius :=
  continuous_quot_lift _ continuous_subtype_val.norm

/-- The inclusion is the identity on complex coordinates, before quotienting. -/
def annulusInclusion (x : OneHoledTorus.Annulus) : Disk :=
  ⟨x.1, by simpa only [Metric.mem_closedBall, dist_zero_right] using x.2.2⟩

theorem annulusInclusion_continuous : Continuous annulusInclusion :=
  continuous_subtype_val.subtype_mk _

@[simp] theorem annulusInclusion_edge (k : Fin 4) (t : unitInterval) :
    annulusInclusion (OneHoledTorus.edge k t) = edge k t := rfl

theorem annulusInclusion_rel {x y : OneHoledTorus.Annulus}
    (h : OneHoledTorus.edgeRelation x y) :
    edgeRelation (annulusInclusion x) (annulusInclusion y) := by
  obtain ⟨j, t, rfl, rfl⟩ := h
  exact ⟨j, t, rfl, rfl⟩

def capInclude : OneHoledTorus.Space → Space := Quotient.map annulusInclusion (by
  intro x y h
  induction h with
  | rel x y h => exact Relation.EqvGen.rel _ _ (annulusInclusion_rel h)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂)

@[simp] theorem capInclude_projection (x : OneHoledTorus.Annulus) :
    capInclude (OneHoledTorus.projection x) = projection (annulusInclusion x) := rfl

theorem capInclude_continuous : Continuous capInclude := by
  apply (isQuotientMap_quotient_mk' (s := OneHoledTorus.polygonSetoid)).continuous_iff.mpr
  exact projection_continuous.comp annulusInclusion_continuous

/-- A set-theoretic retraction, used only for the equivalence relation.
It is deliberately not asserted to be continuous at the inner circle. -/
def annulusRetract (x : Disk) : OneHoledTorus.Annulus :=
  if h : 1 / 2 ≤ ‖x.1‖ then
    ⟨x.1, h, by simpa only [Metric.mem_closedBall, dist_zero_right] using x.2⟩
  else OneHoledTorus.innerPoint 1

@[simp] theorem annulusRetract_inclusion (x : OneHoledTorus.Annulus) :
    annulusRetract (annulusInclusion x) = x := by
  unfold annulusRetract
  split_ifs with h
  · exact Subtype.ext rfl
  · exact False.elim (h x.2.1)

@[simp] theorem annulusRetract_edge (k : Fin 4) (t : unitInterval) :
    annulusRetract (edge k t) = OneHoledTorus.edge k t := by
  rw [← annulusInclusion_edge, annulusRetract_inclusion]

theorem annulusRetract_rel {x y : Disk} (h : edgeRelation x y) :
    OneHoledTorus.edgeRelation (annulusRetract x) (annulusRetract y) := by
  obtain ⟨j, t, rfl, rfl⟩ := h
  rw [annulusRetract_edge, annulusRetract_edge]
  exact ⟨j, t, rfl, rfl⟩

theorem annulusRetract_related {x y : Disk} (h : Relation.EqvGen edgeRelation x y) :
    Relation.EqvGen OneHoledTorus.edgeRelation (annulusRetract x) (annulusRetract y) := by
  induction h with
  | rel x y h => exact Relation.EqvGen.rel _ _ (annulusRetract_rel h)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem capInclude_injective : Function.Injective capInclude := by
  intro a b
  induction a using Quotient.inductionOn with | _ x =>
  induction b using Quotient.inductionOn with | _ y =>
  intro h
  have hr := annulusRetract_related ((projection_eq_iff _ _).mp h)
  rw [annulusRetract_inclusion, annulusRetract_inclusion] at hr
  exact Quotient.sound hr

/-- The disk filling the inner circle has radius one half in the polygon. -/
def fillingPoint (x : Disk) : Disk := ⟨(1 / 2 : ℝ) • x.1, by
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul]
  have hx : ‖x.1‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using x.2
  norm_num
  linarith⟩

theorem fillingPoint_norm (x : Disk) : ‖(fillingPoint x).1‖ = ‖x.1‖ / 2 := by
  change ‖(1 / 2 : ℝ) • x.1‖ = _
  rw [norm_smul]
  norm_num
  ring

theorem fillingPoint_continuous : Continuous fillingPoint := by
  unfold fillingPoint
  fun_prop

def filling : Disk → Space := projection ∘ fillingPoint

theorem filling_continuous : Continuous filling :=
  projection_continuous.comp fillingPoint_continuous

theorem filling_injective : Function.Injective filling := by
  intro x y h
  have hx : ‖(fillingPoint x).1‖ < 1 := by
    rw [fillingPoint_norm]
    have hx : ‖x.1‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using x.2
    linarith
  have he := (interior_fiber hx).mp h
  apply Subtype.ext
  have h' := congrArg (fun z : Disk ↦ z.1) he
  exact smul_right_injective ℂ (by norm_num : (1 / 2 : ℝ) ≠ 0) h'

theorem filling_boundaryPoint (z : Circle) :
    filling (GenusTwo.boundaryPoint z) =
      capInclude (OneHoledTorus.projection (OneHoledTorus.innerPoint z)) := rfl

end Topo.CappedTorusModel.CappedPolygon
