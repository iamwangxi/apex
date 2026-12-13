import Topo.CappedTorusBridgeRadial
import Topo.CappedTorusBridgePointHomotopy

/-! Transport the literal radial retraction to the standard torus. -/
noncomputable section
open Set Topology

namespace Topo.CappedTorusBridge
open CappedTorusModel.CappedPolygon CappedTorusModel.PointCorrection

def standardCenter : CappedTorusModel.StandardTorus := standardHomeomorph Radial.center

def puncturedStandardHomeomorph : Radial.Punctured ≃ₜ Punctured standardCenter :=
  standardHomeomorph.subtype (fun y ↦ by
    change 0 < radius y ↔ standardHomeomorph y ≠ standardHomeomorph Radial.center
    rw [Radial.radius_pos_iff]
    exact standardHomeomorph.injective.ne_iff.symm)

def standardRetract : C(Punctured standardCenter, OneHoledTorus.Space) :=
  ⟨Radial.puncturedRetract ∘ puncturedStandardHomeomorph.symm,
    Radial.puncturedRetract_continuous.comp puncturedStandardHomeomorph.symm.continuous⟩

def standardPuncturedInclude (x : OneHoledTorus.Space) : Punctured standardCenter :=
  puncturedStandardHomeomorph (Radial.includePunctured x)

theorem standardPuncturedInclude_continuous : Continuous standardPuncturedInclude :=
  puncturedStandardHomeomorph.continuous.comp Radial.includePunctured_continuous

@[simp] theorem standardPuncturedInclude_val (x : OneHoledTorus.Space) :
    (standardPuncturedInclude x).1 = standardInclude x := rfl

theorem standardInclude_ne_center (x : OneHoledTorus.Space) :
    standardInclude x ≠ standardCenter := (standardPuncturedInclude x).2

@[simp] theorem standardRetract_include (x : OneHoledTorus.Space) :
    standardRetract (standardPuncturedInclude x) = x := by
  change Radial.puncturedRetract (puncturedStandardHomeomorph.symm
    (puncturedStandardHomeomorph (Radial.includePunctured x))) = x
  rw [Homeomorph.symm_apply_apply, Radial.puncturedRetract_include]

theorem standardRetract_eq (x : OneHoledTorus.Space)
    (hx : standardInclude x ≠ standardCenter) :
    standardRetract ⟨standardInclude x, hx⟩ = x := standardRetract_include x

end Topo.CappedTorusBridge
