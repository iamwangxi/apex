import Topo.TriangularRegionOrbits

/-! Proposition 6.2: maximal X faces are precisely simple triangulations
of the marked sphere, and every maximal face has twelve arc classes. -/

noncomputable section
open Set Topology

namespace Topo.ArcComplexFacetClassification
open MarkedSphere ClassicalInputs RealRibbon SimpleSphereTriangulationFaces
open MaximalArcRegionSaturation MaximalSimpleArcBoundaries
open SaturatedRegionRotation TriangularRegionOrbits ArcFaceSmallRegions
attribute [local instance] Classical.propDecidable

/-- Every maximal face has a simultaneous representative system whose
complementary regions have one boundary and three darts. -/
theorem maximal_is_triangulation
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood) (c3 : PlanarComplementTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c5g : GraphGeneralPosition) (c5c : ClassicalInputs.BigonCriterion)
    (properArc : PLBigonSurgery.ProperDiskArcSchoenflies) (alexander : PLBigonSurgery.DiskAlexander)
    (s : Finset MarkedSphere.Vertex) (hs : MaximalFace s) : TriangulationFace s := by
  obtain ⟨D, hV, hfront⟩ := maximal_has_at_most_three_boundary_labels
    c1 c1r c3 c2a c2b c5g c5c properArc alexander s hs
  have he (e : Budget.LocalEdge s) : (D.certificate.tamedSystem.arc e).ends = e.1.ends :=
    congrArg MarkedSphere.Vertex.ends (D.tamedRepresentative_class e)
  have hEnds (e : Budget.LocalEdge s) : D.certificate.complement.ribbon.ends e = e.1.ends :=
    (D.certificate.complement.ribbon_ends e).trans (he e)
  have hloop (e : Budget.LocalEdge s) : ¬ D.certificate.complement.ribbon.Loop e := by
    intro hl
    have hc : (D.certificate.complement.ribbon.ends e).card = 1 := by
      rw [Budget.Map.ends, hl]
      simp
    rw [hEnds] at hc
    exact hs.1.1 e.1 e.2 hc
  have hinj : Function.Injective D.certificate.complement.ribbon.ends := by
    intro e f hef
    apply Subtype.ext
    by_contra hne
    exact (hs.1.2 e.1 e.2 f.1 f.2 hne).2 (by simpa only [hEnds] using hef)
  have hUsed : D.certificate.complement.ribbon.used Finset.univ = (Finset.univ : Finset Mark) := by
    rw [D.certificate.complement.ribbon_used, ← D.certificate.tamed_tight]
    exact hV
  have hshape (f : Fin D.certificate.faceCount) :
      D.certificate.complement.boundaryCount f = 1 ∧
        (faceDarts D.certificate.complement f).card = 3 := by
    have hOrigins := face_origins_eq_frontier D.certificate.complement D.certificate.tamed_tight D.flat f
    have hcard : (faceOrigins D.certificate.complement f).card ≤ 3 := by rw [hOrigins]; exact hfront f
    have hsat : ∀ p ∈ faceOrigins D.certificate.complement f,
        ∀ q ∈ faceOrigins D.certificate.complement f, p ≠ q →
          ∃ e, D.certificate.complement.ribbon.ends e = {p, q} := by
      intro p hp q hq hpq
      rw [hOrigins] at hp hq
      have hpc := frontier_subset_closure (Finset.mem_filter.mp hp).2
      have hqc := frontier_subset_closure (Finset.mem_filter.mp hq).2
      obtain ⟨v, hv, hve⟩ := D.maximal_cofacial_pair_present c2b hs f p q hpq hpc hqc
      exact ⟨⟨v, hv⟩, (hEnds ⟨v, hv⟩).trans hve⟩
    exact triangle_region_shape D.certificate.complement D.certificate.tamed_tight
      hUsed hloop hinj f hcard hsat
  exact ⟨hs.1, D.toFaceData, hV, hshape⟩

/-- Every inclusion-maximal face of X has exactly twelve vertices. -/
theorem maximal_face_card_eq_twelve
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood) (c3 : PlanarComplementTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c5g : GraphGeneralPosition) (c5c : ClassicalInputs.BigonCriterion)
    (properArc : PLBigonSurgery.ProperDiskArcSchoenflies) (alexander : PLBigonSurgery.DiskAlexander)
    (s : Finset MarkedSphere.Vertex) (hs : MaximalFace s) : s.card = 12 :=
  triangulation_card (maximal_is_triangulation c1 c1r c3 c2a c2b c5g c5c properArc alexander s hs)

/-- The exact facet classification, on the actual ambient-isotopy quotient.
No maximal-triangulation or graph-augmentation premise is supplied. -/
theorem maximal_iff_triangulation
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood) (c3 : PlanarComplementTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (c5g : GraphGeneralPosition) (c5c : ClassicalInputs.BigonCriterion)
    (properArc : PLBigonSurgery.ProperDiskArcSchoenflies) (alexander : PLBigonSurgery.DiskAlexander)
    (s : Finset MarkedSphere.Vertex) : MaximalFace s ↔ TriangulationFace s := by
  constructor
  · exact maximal_is_triangulation c1 c1r c3 c2a c2b c5g c5c properArc alexander s
  · exact triangulation_is_maximal c1 c1r c3 c2a c4i c4ls c5g c5c properArc alexander s

/-- Equivalently, the facets are precisely the twelve-vertex faces of X. -/
theorem maximal_iff_twelve
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood) (c3 : PlanarComplementTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (c5g : GraphGeneralPosition) (c5c : ClassicalInputs.BigonCriterion)
    (properArc : PLBigonSurgery.ProperDiskArcSchoenflies) (alexander : PLBigonSurgery.DiskAlexander)
    (s : Finset MarkedSphere.Vertex) : MaximalFace s ↔ s ∈ X.faces ∧ s.card = 12 :=
  (maximal_iff_triangulation c1 c1r c3 c2a c2b c4i c4ls c5g c5c properArc alexander s).trans
    (triangulation_iff_twelve c1 c1r c3 c2a c4i c4ls c5g c5c properArc alexander s)

end Topo.ArcComplexFacetClassification
