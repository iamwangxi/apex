import Topo.BranchedArcLiftWedgeHomeomorph
import Topo.BranchedArcLiftCircleMonodromy

/-! Entry points for SixMarkedSphereArcs's actual Arc / Loop predicates. The assertions
stop short of essentiality and the unresolved 3|3 boundary classification. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwoPreimages
open GenusTwoCoverInputs

/-- Exact actual-arc statement: a circle with a connected complement.
There is deliberately no unproved `¬ BoundsDisk` conjunct. -/
theorem nonloop_arc_preimage (C : Cover) (hL : UnbranchedHomotopyLifting)
    (hA : GenusTwoSphereClassical.ArcComplement) (a : MarkedSphere.Arc) (hn : ¬ a.Loop) :
    Nonempty (SurfaceCurves.CircleWitness (C.p ⁻¹' a.1)) ∧
      IsConnected (C.p ⁻¹' a.1) ∧ IsConnected (C.p ⁻¹' a.1)ᶜ ∧
      ¬ SurfaceCurves.Separates (C.p ⁻¹' a.1) := by
  obtain ⟨w⟩ := a.nonloop_iff_segment.mp hn
  exact ⟨nonloop_preimage_circle C hL w, nonloop_preimage_connected C w,
    nonloop_complement_connected C hA w, nonloop_preimage_nonseparating C hA w⟩

/-- A loop has an actual standard wedge topology and no embedded-circle
witness, including loops that are inessential downstairs. -/
theorem loop_arc_preimage (C : Cover) (hL : UnbranchedHomotopyLifting)
    (a : MarkedSphere.Arc) (hl : a.Loop) :
    Nonempty (WedgeWitness (C.p ⁻¹' a.1)) ∧
      Nonempty (CircleWedge ≃ₜ (C.p ⁻¹' a.1)) ∧
      ¬ Nonempty (SurfaceCurves.CircleWitness (C.p ⁻¹' a.1)) := by
  obtain ⟨w⟩ := a.loop_iff_circle.mp hl
  exact ⟨loop_preimage_wedge C hL w, loop_preimage_homeomorphic_wedge C hL w,
    loop_preimage_not_circle C hL w⟩

/-- What is already proved for 3|3: separation and connected complementary
regions with exactly the full preimage as their frontier. -/
theorem threeThree_complementary_regions (C : Cover) {Z : Set MarkedSphere.Space}
    (c : ThreeThreeCircle Z) :
    SurfaceCurves.Separates (C.p ⁻¹' Z) ∧
      (∀ b, IsConnected (C.p ⁻¹' c.sides.side b)) ∧
      (∀ b, frontier (C.p ⁻¹' c.sides.side b) = C.p ⁻¹' Z) :=
  ⟨threeThree_preimage_separates C c, threeThree_sides_connected C c,
    threeThree_side_frontier C c⟩

end Topo.GenusTwoPreimages
