import Topo.TamedOpenEdgeTransport
import Topo.RealArcCone

/-! Real Budget on RealRibbonLegality's Legal face certificate. All classical assumptions
are exposed; no loop-filling provider is needed. -/

noncomputable section
open Set Topology

namespace Topo.CurveComplexContractibility
open MarkedSphere ClassicalInputs RealRibbon
attribute [local instance] Classical.propDecidable
local instance (priority := 2000) legalBudgetEdgeDecidableEq (s : Finset Vertex) :
    DecidableEq (Budget.LocalEdge s) := fun a b ↦ Classical.propDecidable (a = b)

/-- Keep the same representative system, certificate and Legal proof selected
by `realFaceLegal`, with local sides transported onto that certificate. -/
structure LegalFaceData (s : Finset Vertex) extends ConditionalCurveContractibility.FaceData s where
  legal : certificate.model.Legal
  dictionary : ∀ Q : Finset (Budget.LocalEdge s),
    ∃ D : certificate.complement.Regions Q ≃ Components (retainedGraph system Q)ᶜ,
      ∀ r, (D r).1 = certificate.realize r.1

theorem legalFaceData_exists
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c4i : InteriorEndpointIsotopy)
    (c4ls : BasedLoopIsotopySplit)
    (s : Finset Vertex) (hs : IsFace s) : Nonempty (LegalFaceData s) := by
  obtain ⟨G, C, hc, hl, hd⟩ := realFaceLegal c1 c1r c3 c1e c2a c4i c4ls s hs
  have he : ∀ e, Essential (G.arc e).1 := by
    intro e
    change (ArcClass.mk (G.arc e)).Essential
    rw [hc e]
    exact e.1.2
  refine ⟨⟨⟨G, C, hc, he, flat_of_tameness_and_local_flatness c1 c1e C.tamedSystem⟩, ?_, ?_⟩⟩
  · convert hl using 1
  · convert hd using 1

def legalFaceData
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c4i : InteriorEndpointIsotopy)
    (c4ls : BasedLoopIsotopySplit)
    (s : Finset Vertex) (hs : IsFace s) : LegalFaceData s :=
  Classical.choice (legalFaceData_exists c1 c1r c3 c1e c2a c4i c4ls s hs)

namespace LegalFaceData
variable {s : Finset Vertex} (D : LegalFaceData s)

theorem budget (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (hn : s.Nonempty) (hb : badFiltration.bv s = s) :
    ∃ r, D.certificate.model.GoodFace r := by
  let : Nonempty (Budget.LocalEdge s) := ⟨⟨hn.choose, hn.choose_spec⟩⟩
  exact D.certificate.model.budget
    (D.certificate.object_planarity c1 c1r c3 c1e c2a D.flat)
    D.legal (D.toFaceData.pureBad hb)

end LegalFaceData

/-- Positive-layer Budget on the real A, selected using the completed RealRibbonLegality. -/
theorem real_budget_for_layer
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c4i : InteriorEndpointIsotopy)
    (c4ls : BasedLoopIsotopySplit)
    (p : ℕ) (S : badFiltration.LayerFace p) :
    ∃ D : ConditionalCurveContractibility.FaceData S.1.1, D.certificate.model.ObjectPlanarity ∧
      D.certificate.model.Legal ∧ D.certificate.model.PureBad ∧
      ∃ r, D.certificate.model.GoodFace r := by
  let D := legalFaceData c1 c1r c3 c1e c2a c4i c4ls S.1.1 S.1.2.1
  have hn : S.1.1.Nonempty := Finset.card_pos.mp (by have h := S.2; omega)
  exact ⟨D.toFaceData, D.certificate.object_planarity c1 c1r c3 c1e c2a D.flat,
    D.legal, D.toFaceData.pureBad S.1.2.2,
    D.budget c1 c1r c3 c1e c2a hn S.1.2.2⟩

end Topo.CurveComplexContractibility
