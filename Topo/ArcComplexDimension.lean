import Topo.ArcComplexFacetClassification
import Topo.OctahedralTwelveArcFace
import Topo.DiskAlexanderScaling

/-! Dimension and facets of the non-loop arc complex `X` (Proposition 6.2),
with Alexander's disk trick proved rather than assumed. The statement for
the full arc complex `A` is `OctahedralTwelveArcFace.arcComplex_maximum_face_size`. -/

noncomputable section

namespace Topo.ArcComplexDimension
open MarkedSphere ClassicalInputs

/-- Every face of `X` has at most twelve vertices and some face has exactly
twelve, so `dim X = 11`. -/
theorem X_maximum_face_size (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (c5g : GraphGeneralPosition) (c5c : ClassicalInputs.BigonCriterion)
    (properArc : PLBigonSurgery.ProperDiskArcSchoenflies) :
    (∀ s ∈ X.faces, s.card ≤ 12) ∧ ∃ s ∈ X.faces, s.card = 12 :=
  OctahedralTwelveArcFace.X_maximum_face_size c1 c1r c3 c2a c2b c4i c4ls c5g c5c properArc
    DiskAlexanderScaling.diskAlexander

/-- The facets of `X` are exactly the simple triangulations with vertex set
the six marks. -/
theorem maximal_iff_triangulation (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (c5g : GraphGeneralPosition) (c5c : ClassicalInputs.BigonCriterion)
    (properArc : PLBigonSurgery.ProperDiskArcSchoenflies) (s : Finset Vertex) :
    SimpleSphereTriangulationFaces.MaximalFace s ↔
      SimpleSphereTriangulationFaces.TriangulationFace s :=
  ArcComplexFacetClassification.maximal_iff_triangulation c1 c1r c3 c2a c2b c4i c4ls c5g c5c
    properArc DiskAlexanderScaling.diskAlexander s

/-- Every facet of `X` has exactly twelve vertices. -/
theorem maximal_face_card_eq_twelve (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c5g : GraphGeneralPosition) (c5c : ClassicalInputs.BigonCriterion)
    (properArc : PLBigonSurgery.ProperDiskArcSchoenflies) (s : Finset Vertex)
    (hs : SimpleSphereTriangulationFaces.MaximalFace s) : s.card = 12 :=
  ArcComplexFacetClassification.maximal_face_card_eq_twelve c1 c1r c3 c2a c2b c5g c5c properArc
    DiskAlexanderScaling.diskAlexander s hs

end Topo.ArcComplexDimension
