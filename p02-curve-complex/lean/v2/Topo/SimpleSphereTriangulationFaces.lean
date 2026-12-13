import Topo.OctahedralTwelveArcFace

/-! Triangular representative certificates and maximal faces of X.
Boundary walks count darts, and the certificate uses all six marked vertices. -/

noncomputable section
open Set Topology

namespace Topo.SimpleSphereTriangulationFaces
open MarkedSphere ClassicalInputs RealRibbon ArcFaceSmallRegions
attribute [local instance] Classical.propDecidable

/-- Maximality means inclusion maximality among the actual faces of X. -/
def MaximalFace (s : Finset MarkedSphere.Vertex) : Prop :=
  s ∈ X.faces ∧ ∀ t ∈ X.faces, s ⊆ t → t = s

/-- A representative certificate for a triangulation with vertex set B.
Membership in X supplies the no-loop and no-repeated-endpoint conditions;
FaceData supplies simultaneous representatives of precisely these classes. -/
def TriangulationFace (s : Finset MarkedSphere.Vertex) : Prop :=
  s ∈ X.faces ∧ ∃ D : ConditionalCurveContractibility.FaceData s,
    D.certificate.tamedSystem.vertices = (Finset.univ : Finset Mark) ∧
      ∀ f : Fin D.certificate.faceCount, D.certificate.complement.boundaryCount f = 1 ∧
        (faceDarts D.certificate.complement f).card = 3

/-- The underlying representative graph is simple, rather than merely a
graph with three darts per face. -/
theorem triangulation_simple {s : Finset MarkedSphere.Vertex}
    (hs : TriangulationFace s) (D : ConditionalCurveContractibility.FaceData s) :
    (∀ e, ¬ (D.system.arc e).Loop) ∧
      (∀ e f, (D.system.arc e).ends = (D.system.arc f).ends → e = f) := by
  have hX := hs.1
  have he (e : Budget.LocalEdge s) : (D.system.arc e).ends = e.1.ends :=
    (D.certificate.model_ends e).symm.trans (D.ends e)
  refine ⟨?_, ?_⟩
  · intro e
    have hl := hX.1 e.1 e.2
    change ¬ e.1.ends.card = 1 at hl
    change ¬ (D.system.arc e).ends.card = 1
    simpa only [he] using hl
  · intro e f hef
    apply Subtype.ext
    by_contra hne
    exact (hX.2 e.1 e.2 f.1 f.2 hne).2 (by simpa only [he] using hef)

/-- Triangular pieces and all six vertices force twelve edges by Euler. -/
theorem triangulation_card {s : Finset MarkedSphere.Vertex}
    (hs : TriangulationFace s) : s.card = 12 := by
  obtain ⟨D, hv, hf⟩ := hs.2
  have he := D.certificate.complement.euler
  have hlen := ArcFaceSharpBound.total_face_darts D.certificate.complement
  simp_rw [fun f ↦ (hf f).1] at he
  simp_rw [fun f ↦ (hf f).2] at hlen
  simp only [hv, Finset.card_univ, Fintype.card_fin, Finset.sum_const,
    nsmul_eq_mul, Fintype.card_coe] at he hlen
  norm_num at he
  have hlen' : (D.certificate.faceCount : ℤ) * 3 = 2 * (s.card : ℤ) := by
    exact_mod_cast hlen
  have hc : (s.card : ℤ) = 12 := by linarith
  exact_mod_cast hc

theorem twelve_face_is_maximal
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c2a : JordanSchoenflies)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (c5g : GraphGeneralPosition) (c5c : ClassicalInputs.BigonCriterion)
    (properArc : PLBigonSurgery.ProperDiskArcSchoenflies) (alexander : PLBigonSurgery.DiskAlexander)
    (s : Finset MarkedSphere.Vertex) (hs : s ∈ X.faces) (hc : s.card = 12) :
    MaximalFace s := by
  refine ⟨hs, ?_⟩
  intro t ht hst
  have hb := OctahedralTwelveArcFace.X_face_card_le_twelve
    c1 c1r c3 c2a c4i c4ls c5g c5c properArc alexander t ht
  exact (Finset.eq_of_subset_of_card_le hst (by omega)).symm

theorem triangulation_is_maximal
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c2a : JordanSchoenflies)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (c5g : GraphGeneralPosition) (c5c : ClassicalInputs.BigonCriterion)
    (properArc : PLBigonSurgery.ProperDiskArcSchoenflies) (alexander : PLBigonSurgery.DiskAlexander)
    (s : Finset MarkedSphere.Vertex) (hs : TriangulationFace s) : MaximalFace s :=
  twelve_face_is_maximal c1 c1r c3 c2a c4i c4ls c5g c5c properArc alexander
    s hs.1 (triangulation_card hs)

theorem triangulation_iff_twelve
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c2a : JordanSchoenflies)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (c5g : GraphGeneralPosition) (c5c : ClassicalInputs.BigonCriterion)
    (properArc : PLBigonSurgery.ProperDiskArcSchoenflies) (alexander : PLBigonSurgery.DiskAlexander)
    (s : Finset MarkedSphere.Vertex) :
    TriangulationFace s ↔ s ∈ X.faces ∧ s.card = 12 := by
  constructor
  · intro hs
    exact ⟨hs.1, triangulation_card hs⟩
  · rintro ⟨hs, hc⟩
    have ha : s ∈ A.faces := by
      rw [← stage_zero_eq_X c1 c5g c5c
        (PLBigonSurgery.bigonSurgeryWithSpectators_of_classical ⟨c2a, properArc, alexander⟩)] at hs
      exact hs.1
    let D := CurveComplexContractibility.legalFaceData c1 c1r c3 Topo.OpenEdgeFlatness.openEdgeLocalFlatness c2a c4i c4ls s ha
    have h12 : Fintype.card (Budget.LocalEdge s) = 12 := by simpa only [Fintype.card_coe] using hc
    have htri := ArcFaceSharpBound.twelve_edges_triangle_regions
      D.certificate.complement D.certificate.tamed_tight
      (by convert D.legal using 1; rfl) h12
    refine ⟨hs, D.toFaceData, ?_, fun f ↦ ⟨(htri.2.2 f).1, (htri.2.2 f).2.1⟩⟩
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp only [Finset.card_univ, Fintype.card_fin, htri.1]
    exact le_refl _

end Topo.SimpleSphereTriangulationFaces
