import Topo.RealRibbonObjects
import Topo.RealRibbonLegality
import Topo.RealArcFlagness
import Topo.JordanDiskCharts

/-! Real finite face data and the Budget theorem. The only unfinished
geometric obligation is RealRibbonLegality's same-basepoint mixed-loop rectangle. -/

noncomputable section
open Set Topology Classical
namespace Topo.ConditionalCurveContractibility
open MarkedSphere ClassicalInputs RealRibbon
attribute [local instance] Classical.propDecidable
local instance (priority := 2000) budgetEdgeDecidableEq (s : Finset Vertex) :
    DecidableEq (Budget.LocalEdge s) := fun a b ↦ Classical.propDecidable (a = b)

/-- This is a remaining construction obligation, not a classical result.
It asks only for the rectangles in RealRibbonLegality's empty mixed two-loop regions. -/
def SameBaseLoopFillings : Prop :=
  ∀ (s : Finset Vertex) (G : ArcSystem (Budget.LocalEdge s)) (C : Certificate G),
    (∀ e, ArcClass.mk (G.arc e) = e.1.1) → C.LoopFillings

structure FaceData (s : Finset Vertex) where
  system : ArcSystem (Budget.LocalEdge s)
  certificate : Certificate system
  classes : ∀ e, ArcClass.mk (system.arc e) = e.1.1
  essential : ∀ e, Essential (system.arc e).1
  flat : certificate.tamedSystem.OpenEdgeLocalFlatness

theorem faceData_exists (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (s : Finset Vertex) (hs : IsFace s) : Nonempty (FaceData s) := by
  obtain ⟨G, hc, he⟩ := face_arcSystem s hs
  obtain ⟨C, hPL⟩ := certificate_with_PL_exists c1 c1r c3 G
  exact ⟨⟨G, C, hc, he, c1e _ C.tamedSystem hPL⟩⟩

def faceData (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (s : Finset Vertex) (hs : IsFace s) : FaceData s :=
  Classical.choice (faceData_exists c1 c1r c3 c1e s hs)

namespace FaceData
variable {s : Finset Vertex} (D : FaceData s)

theorem ends (e : Budget.LocalEdge s) : D.certificate.model.ends e = e.1.ends := by
  change _ = e.1.1.ends
  rw [← D.classes e, ArcClass.mk_ends, D.certificate.model_ends]

theorem loop (e : Budget.LocalEdge s) : D.certificate.model.Loop e ↔ e.1.Loop := by
  rw [D.certificate.model_loop_iff]
  change _ ↔ e.1.1.Loop
  rw [← D.classes e]
  rfl

theorem legal (c2a : JordanSchoenflies) (c4i : InteriorEndpointIsotopy)
    (c4l : BasedLoopIsotopy) (fill : SameBaseLoopFillings) : D.certificate.model.Legal :=
  D.certificate.model_legal_of_loopFillings c2a c4i c4l D.flat D.essential
    (face_arcSystem_injective D.classes) (fill s D.system D.certificate D.classes)

theorem pureBad (hb : badFiltration.bv s = s) : D.certificate.model.PureBad := by
  intro e
  have h := (bad_vertices s e.1).mp (hb.symm ▸ e.2)
  rcases h.2 with hl | ⟨hl, w, hw, hn, hwl, he⟩
  · exact Or.inl ((D.loop e).mpr hl)
  · exact Or.inr ⟨⟨w, hw⟩, fun h ↦ hn (congrArg Subtype.val h),
      (D.loop e).not.mpr hl, (D.loop ⟨w, hw⟩).not.mpr hwl,
      by rw [D.ends, D.ends]; exact he⟩

/-- Real Budget for every nonempty pure-bad face; no Budget provider is an input. -/
theorem budget (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c4i : InteriorEndpointIsotopy)
    (c4l : BasedLoopIsotopy) (fill : SameBaseLoopFillings)
    (hn : s.Nonempty) (hb : badFiltration.bv s = s) :
    ∃ r, D.certificate.model.GoodFace r := by
  letI : Nonempty (Budget.LocalEdge s) := ⟨⟨hn.choose, hn.choose_spec⟩⟩
  exact D.certificate.model.budget
    (D.certificate.object_planarity c1 c1r c3 c1e c2a D.flat)
    (D.legal c2a c4i c4l fill) (D.pureBad hb)

end FaceData

/-- The requested positive-layer Budget statement, on the real A. -/
theorem real_budget_for_layer
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c4i : InteriorEndpointIsotopy)
    (c4l : BasedLoopIsotopy) (fill : SameBaseLoopFillings)
    (p : ℕ) (S : badFiltration.LayerFace p) :
    ∃ D : FaceData S.1.1, D.certificate.model.ObjectPlanarity ∧
      D.certificate.model.Legal ∧ D.certificate.model.PureBad ∧
      ∃ r, D.certificate.model.GoodFace r := by
  let D := faceData c1 c1r c3 c1e S.1.1 S.1.2.1
  have hn : S.1.1.Nonempty := Finset.card_pos.mp (by have h := S.2; omega)
  exact ⟨D, D.certificate.object_planarity c1 c1r c3 c1e c2a D.flat,
    D.legal c2a c4i c4l fill, D.pureBad S.1.2.2,
    D.budget c1 c1r c3 c1e c2a c4i c4l fill hn S.1.2.2⟩

end Topo.ConditionalCurveContractibility
