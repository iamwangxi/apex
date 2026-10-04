import Topo.CappedTorusInterior

/-! A literal retraction of the capped polygon minus its center onto the
complement of the open filling disk.  It fixes that complement pointwise.
It is a continuous retraction, not an ambient motion. -/
noncomputable section
open Set Topology

namespace Topo.CappedTorusBridge.Radial
open CappedTorusModel.CappedPolygon

def centerDisk : Disk := ⟨0, by simp⟩
def center : Space := projection centerDisk

theorem radius_pos_iff (y : Space) : 0 < radius y ↔ y ≠ center := by
  obtain ⟨x, rfl⟩ := projection_surjective y
  constructor
  · intro hx he
    have hn := congrArg radius he
    change ‖x.1‖ = ‖(0 : ℂ)‖ at hn
    simpa [hn] using hx
  · intro hx
    apply norm_pos_iff.mpr
    intro he
    apply hx
    exact congrArg projection (Subtype.ext he)

def positive : Set Space := {y | 0 < radius y}
abbrev Punctured := positive

theorem positive_isOpen : IsOpen positive :=
  isOpen_lt continuous_const radius_continuous

def stretch (x : Disk) : OneHoledTorus.Annulus :=
  if h : 0 < ‖x.1‖ then
    ⟨(max (1 / 2) ‖x.1‖ / ‖x.1‖ : ℝ) • x.1, by
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (le_max_of_le_right (norm_nonneg _)) h.le),
        div_mul_cancel₀ _ h.ne']
      refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
      simpa only [Metric.mem_closedBall, dist_zero_right] using x.2⟩
  else OneHoledTorus.innerPoint 1

theorem stretch_inclusion (x : OneHoledTorus.Annulus) :
    stretch (annulusInclusion x) = x := by
  have hp : 0 < ‖x.1‖ := lt_of_lt_of_le (by norm_num) x.2.1
  simp only [stretch, annulusInclusion, hp, dif_pos, max_eq_right x.2.1,
    div_self hp.ne', one_smul]

theorem stretch_edge (k : Fin 4) (t : unitInterval) :
    stretch (edge k t) = OneHoledTorus.edge k t := by
  rw [← annulusInclusion_edge, stretch_inclusion]

def retract : Space → OneHoledTorus.Space := Quotient.lift
  (fun x ↦ OneHoledTorus.projection (stretch x)) (by
    intro x y h
    induction h with
    | rel x y h =>
      obtain ⟨j, t, rfl, rfl⟩ := h
      rw [stretch_edge, stretch_edge]
      exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨j, t, rfl, rfl⟩)
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂)

@[simp] theorem retract_projection (x : Disk) :
    retract (projection x) = OneHoledTorus.projection (stretch x) := rfl

@[simp] theorem retract_capInclude (x : OneHoledTorus.Space) :
    retract (capInclude x) = x := by
  induction x using Quotient.inductionOn with | _ a =>
  change OneHoledTorus.projection (stretch (annulusInclusion a)) = _
  rw [stretch_inclusion]
  rfl

def puncturedRetract : Punctured → OneHoledTorus.Space := fun y ↦ retract y.1

theorem puncturedRetract_continuous : Continuous puncturedRetract := by
  have hq := (isQuotientMap_quotient_mk' (s := polygonSetoid)).restrictPreimage_isOpen
    positive_isOpen
  apply hq.continuous_iff.mpr
  let D := projection ⁻¹' positive
  have hn (x : D) : 0 < ‖x.1.1‖ := x.2
  have hc : Continuous (fun x : D ↦
      (max (1 / 2) ‖x.1.1‖ / ‖x.1.1‖ : ℝ) • x.1.1) := by
    have hv : Continuous (fun x : D ↦ x.1.1) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact ((continuous_const.max hv.norm).div hv.norm (fun x ↦ (hn x).ne')).smul hv
  have hs : Continuous (fun x : D ↦ stretch x.1) := by
    apply continuous_induced_rng.mpr
    change Continuous (fun x : D ↦ (stretch x.1).1)
    apply hc.congr
    intro x
    simp only [stretch, hn x, dite_eq_left]
  exact continuous_quotient_mk'.comp hs

def includePunctured (x : OneHoledTorus.Space) : Punctured :=
  ⟨capInclude x, by
    have h : capInclude x ∈ outside := capInclude_range.le ⟨x, rfl⟩
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) h⟩

theorem includePunctured_continuous : Continuous includePunctured :=
  capInclude_continuous.subtype_mk _

@[simp] theorem puncturedRetract_include (x : OneHoledTorus.Space) :
    puncturedRetract (includePunctured x) = x := retract_capInclude x

end Topo.CappedTorusBridge.Radial
