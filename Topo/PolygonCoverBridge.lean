import Topo.PolygonVertexChart
import Topo.GenusTwoCoverInputs

/-! Additive GenusTwoCurveGeometry interfaces: the polygon-regularity field needs no caller-supplied proof. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwoCoverInputs
open GenusTwo SurfaceCurves

/-- The geometric fields of the old `Cover`, with its now-certified `regular` field omitted. -/
structure CoverGeometry where
  p : C(Space, Sphere)
  deck : Space ≃ₜ Space
  deck_square : ∀ x, deck (deck x) = x
  surjective : Function.Surjective p
  fibers : ∀ x y, p x = p y ↔ y = x ∨ y = deck x
  fixed_iff : ∀ x, deck x = x ↔ p x ∈ MarkedSphere.marks
  unbranched : ∀ x, x ∉ MarkedSphere.marks → Nonempty (TwoSheetChart p x)
  ramified : ∀ j : MarkedSphere.Mark,
    ∃ w, p w = MarkedSphere.mark j ∧ Nonempty (BranchChart p w (MarkedSphere.mark j))

def CoverGeometry.toCover (D : CoverGeometry) : Cover where
  p := D.p
  deck := D.deck
  deck_square := D.deck_square
  surjective := D.surjective
  fibers := D.fibers
  fixed_iff := D.fixed_iff
  regular := GenusTwoInputs.polygonRegularity
  unbranched := D.unbranched
  ramified := D.ramified

def Cover.geometry (C : Cover) : CoverGeometry where
  p := C.p
  deck := C.deck
  deck_square := C.deck_square
  surjective := C.surjective
  fibers := C.fibers
  fixed_iff := C.fixed_iff
  unbranched := C.unbranched
  ramified := C.ramified

theorem coverExists_iff_geometry : CoverExists ↔ Nonempty CoverGeometry :=
  ⟨fun ⟨C⟩ ↦ ⟨C.geometry⟩, fun ⟨D⟩ ↦ ⟨D.toCover⟩⟩

theorem coverExists_from_geometry (D : CoverGeometry) : CoverExists := ⟨D.toCover⟩

@[simp] theorem CoverGeometry.toCover_p (D : CoverGeometry) : D.toCover.p = D.p := rfl
@[simp] theorem CoverGeometry.toCover_deck (D : CoverGeometry) : D.toCover.deck = D.deck := rfl

end Topo.GenusTwoCoverInputs
