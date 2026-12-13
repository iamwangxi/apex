import Topo.CappedTorusPointCorrection

/-! Restriction to the punctured space, without asserting that this motion
extends to the compact surface with a boundary circle. -/
noncomputable section
open Set Topology
namespace Topo.CappedTorusModel.PointCorrection
universe u
variable {X : Type u} [TopologicalSpace X]

abbrev Punctured (p : X) := {x : X // x ≠ p}

theorem avoids_fixed_point (H : SurfaceCurves.Motion X) (p : X)
    (hp : ∀ t, H.slice t p = p) (t : unitInterval) (x : X) :
    x ≠ p ↔ H.slice t x ≠ p := by
  constructor
  · intro hx he
    apply hx
    exact (H.slice t).injective (he.trans (hp t).symm)
  · intro hx he
    apply hx
    rw [he, hp]

def restrictFixedPoint (H : SurfaceCurves.Motion X) (p : X)
    (hp : ∀ t, H.slice t p = p) : SurfaceCurves.Motion (Punctured p) where
  slice t := (H.slice t).subtype (avoids_fixed_point H p hp t)
  continuous := (H.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
  inverse_continuous := (H.inverse_continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
  at_zero x := Subtype.ext (H.at_zero x.1)

@[simp] theorem restrictFixedPoint_apply (H : SurfaceCurves.Motion X) (p : X)
    (hp : ∀ t, H.slice t p = p) (t : unitInterval) (x : Punctured p) :
    ((restrictFixedPoint H p hp).slice t x).1 = H.slice t x.1 := rfl

variable [AddCommGroup X] [IsTopologicalAddGroup X]

def correctedPunctured (H : SurfaceCurves.Motion X) (p : X) :
    SurfaceCurves.Motion (Punctured p) :=
  restrictFixedPoint (corrected H p) p (corrected_fixes H p)

theorem correctedPunctured_endpoint (H : SurfaceCurves.Motion X) (p : X)
    (hp : H.slice 1 p = p) (x : Punctured p) :
    ((correctedPunctured H p).slice 1 x).1 = H.slice 1 x.1 := by
  change (corrected H p).slice 1 x.1 = H.slice 1 x.1
  rw [corrected_endpoint H p hp]

end Topo.CappedTorusModel.PointCorrection
