import Topo.LegalArcBudget
import Topo.ArcComplexUniformBound

/-! The same Euler bound, now with Legal from RealRibbonLegality and no filling assumption. -/
noncomputable section
open Set Topology
namespace Topo.CurveComplexContractibility
open MarkedSphere ClassicalInputs RealRibbon
attribute [local instance] Classical.propDecidable
local instance (priority := 2000) legalBoundEdgeDecidableEq (s : Finset Vertex) :
    DecidableEq (Budget.LocalEdge s) := fun a b ↦ Classical.propDecidable (a = b)

theorem homogeneous_face_bound (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c4i : InteriorEndpointIsotopy)
    (c4ls : BasedLoopIsotopySplit)
    (s : Finset Vertex) (hs : IsFace s)
    (hall : ∀ v ∈ s, ∀ w ∈ s, v.ends = w.ends) : s.card ≤ 30 := by
  by_cases hn : s.Nonempty
  · let : Nonempty (Budget.LocalEdge s) := ⟨⟨hn.choose, hn.choose_spec⟩⟩
    let D0 := legalFaceData c1 c1r c3 c1e c2a c4i c4ls s hs
    let D := D0.toFaceData
    have h := ConditionalCurveContractibility.Homogeneous.card_le_thirty D.certificate (fun e f ↦ by
      rw [← D.certificate.model_ends, ← D.certificate.model_ends, D.ends, D.ends]
      exact hall e.1 e.2 f.1 f.2) D0.legal
    simpa only [Fintype.card_coe] using h
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
    omega

/-- Uniformly covers all faces of A, including arbitrary mixtures of loops
and parallel arcs. The bound is coarse: 64 possible endpoint sets times 30. -/
theorem face_card_le_1920 (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c4i : InteriorEndpointIsotopy)
    (c4ls : BasedLoopIsotopySplit)
    (s : Finset Vertex) (hs : s ∈ A.faces) : s.card ≤ 1920 := by
  have hf (r : Finset Mark) : (s.filter (fun v ↦ v.ends = r)).card ≤ 30 := by
    apply homogeneous_face_bound c1 c1r c3 c1e c2a c4i c4ls
      _ (A.downward (Finset.filter_subset _ _) hs)
    intro v hv w hw
    exact (Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hw).2.symm
  have he := Finset.card_eq_sum_card_fiberwise (s := s)
    (t := (Finset.univ : Finset (Finset Mark))) (f := Vertex.ends)
    (by intro v hv; exact Finset.mem_univ _)
  rw [he]
  calc
    _ ≤ ∑ _r : Finset Mark, 30 := Finset.sum_le_sum (fun r _ ↦ hf r)
    _ = 1920 := by simp [Fintype.card_finset]

theorem bad_card_le_1920 (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c4i : InteriorEndpointIsotopy)
    (c4ls : BasedLoopIsotopySplit)
    (s : Finset Vertex) (hs : s ∈ A.faces) : (badFiltration.bv s).card ≤ 1920 :=
  (Finset.card_le_card (badFiltration.bv_subset s)).trans
    (face_card_le_1920 c1 c1r c3 c1e c2a c4i c4ls s hs)

end Topo.CurveComplexContractibility
