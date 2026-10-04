import Topo.BranchedArcLiftDiskSeparation
import Topo.BranchedArcLiftConnectedCircle
import Topo.BranchedArcLiftExamples

/-! Continuation entry points. Non-loop essentiality is complete.
The three-meridian relation for 3|3 connectedness is still not assumed. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwoPreimages
open GenusTwoCoverInputs

/-- All required literal non-loop preimage properties, including essentiality. -/
theorem nonloop_arc_preimage_complete (C : Cover) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (a : MarkedSphere.Arc) (hn : ¬ a.Loop) :
    Nonempty (SurfaceCurves.CircleWitness (C.p ⁻¹' a.1)) ∧
      ¬ SurfaceCurves.BoundsDisk (C.p ⁻¹' a.1) ∧
      ¬ SurfaceCurves.Separates (C.p ⁻¹' a.1) := by
  obtain ⟨w⟩ := a.nonloop_iff_segment.mp hn
  exact ⟨nonloop_preimage_circle C hL w, nonloop_preimage_essential C hJ hA w,
    nonloop_preimage_nonseparating C hA w⟩

def arcPreimageCurve (C : Cover) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (a : MarkedSphere.Arc) (hn : ¬ a.Loop) : GenusTwo.Curve :=
  ⟨C.p ⁻¹' a.1, (nonloop_arc_preimage_complete C hL hJ hA a hn).1,
    (nonloop_arc_preimage_complete C hL hJ hA a hn).2.1⟩

@[simp] theorem arcPreimageCurve_carrier (C : Cover) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (a : MarkedSphere.Arc) (hn : ¬ a.Loop) :
    (arcPreimageCurve C hL hJ hA a hn).1 = C.p ⁻¹' a.1 := rfl

/-- A 3|3 connectedness proof now suffices for its circle and separation.
Connectedness is displayed as the outstanding hypothesis, not frozen input. -/
theorem threeThree_circle_of_connected (C : Cover) (hL : UnbranchedHomotopyLifting)
    {Z : Set Sphere} (c : ThreeThreeCircle Z) (hc : IsConnected (C.p ⁻¹' Z)) :
    Nonempty (SurfaceCurves.CircleWitness (C.p ⁻¹' Z)) ∧
      SurfaceCurves.Separates (C.p ⁻¹' Z) :=
  ⟨connected_preimage_circle C hL c.circle c.avoids hc, threeThree_preimage_separates C c⟩

/-- Actual ClassicalSurfaceInputs quarter arc: its full lift is now certified essential. -/
theorem actual_quarter_essential (C : Cover) (hJ : GenusTwoSphereClassical.Jordan)
    (hA : GenusTwoSphereClassical.ArcComplement) :
    ¬ SurfaceCurves.BoundsDisk (C.p ⁻¹' Set.range ClassicalInputs.quarterParam) :=
  nonloop_preimage_essential C hJ hA ClassicalInputs.quarterWitness

end Topo.GenusTwoPreimages
