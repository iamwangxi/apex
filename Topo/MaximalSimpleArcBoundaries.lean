import Topo.MaximalArcRegionSaturation
import Topo.CompleteFourArcRegions

/-! Maximal X faces have all six vertices and at most three distinct
marked boundary vertices in each complementary region. -/

noncomputable section
open Set Topology

namespace Topo.MaximalSimpleArcBoundaries
open MarkedSphere ClassicalInputs RealRibbon SimpleSphereTriangulationFaces
open MaximalArcRegionSaturation SimpleGraphRegionDegree
attribute [local instance] Classical.propDecidable

theorem maximal_frontier_card_le_three
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood) (c3 : PlanarComplementTheorem)
    (c2b : ArcNonseparation) {s : Finset MarkedSphere.Vertex} (D : TamedFaceData s)
    (hs : MaximalFace s) (f : Fin D.certificate.faceCount) :
    (frontierMarks D.certificate.complement f).card ≤ 3 := by
  by_contra hn
  obtain ⟨T, hTsub, hT⟩ := Finset.exists_subset_card_eq
    (show 4 ≤ (frontierMarks D.certificate.complement f).card by omega)
  let G := D.certificate.tamedSystem
  have he (e : Budget.LocalEdge s) : (G.arc e).ends = e.1.ends :=
    congrArg MarkedSphere.Vertex.ends (D.tamedRepresentative_class e)
  have hloops (e : Budget.LocalEdge s) : ¬ (G.arc e).Loop := by
    have h := hs.1.1 e.1 e.2
    change ¬ e.1.ends.card = 1 at h
    change ¬ (G.arc e).ends.card = 1
    simpa only [he] using h
  have hinj : Function.Injective (fun e ↦ (G.arc e).ends) := by
    intro e g heg
    apply Subtype.ext
    by_contra hne
    exact (hs.1.2 e.1 e.2 g.1 g.2 hne).2 (by simpa only [he] using heg)
  have hclosure (p : Mark) (hp : p ∈ T) : mark p ∈ closure (D.certificate.complement.face f) :=
    frontier_subset_closure (Finset.mem_filter.mp (hTsub hp)).2
  have hpair : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → ∃ e, (G.arc e).ends = {p, q} := by
    intro p hp q hq hpq
    obtain ⟨v, hv, hve⟩ := D.maximal_cofacial_pair_present c2b hs f p q hpq
      (hclosure p hp) (hclosure q hq)
    exact ⟨⟨v, hv⟩, (he ⟨v, hv⟩).trans hve⟩
  exact CompleteFourArcRegions.no_four_cofacial G T c1 c1r c3 hT hloops hinj hpair
    (D.certificate.complement.connected_face f) (D.certificate.complement.face_subset f) hclosure

/-- Both structural restrictions are consequences of maximality, with
all geometric inputs taken from the existing CurveComplexClassical parameter list. -/
theorem maximal_has_at_most_three_boundary_labels
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood) (c3 : PlanarComplementTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c5g : GraphGeneralPosition) (c5c : ClassicalInputs.BigonCriterion)
    (properArc : PLBigonSurgery.ProperDiskArcSchoenflies) (alexander : PLBigonSurgery.DiskAlexander)
    (s : Finset MarkedSphere.Vertex) (hs : MaximalFace s) :
    ∃ D : TamedFaceData s,
      D.certificate.tamedSystem.vertices = (Finset.univ : Finset Mark) ∧
        ∀ f : Fin D.certificate.faceCount, (frontierMarks D.certificate.complement f).card ≤ 3 := by
  obtain ⟨D, _⟩ := maximal_has_saturated_regions c1 c1r c3 c2a c2b c5g c5c properArc alexander s hs
  exact ⟨D, D.maximal_uses_all_marks c2b hs,
    maximal_frontier_card_le_three c1 c1r c3 c2b D hs⟩

end Topo.MaximalSimpleArcBoundaries
