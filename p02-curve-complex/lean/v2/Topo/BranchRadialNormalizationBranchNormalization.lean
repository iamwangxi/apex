import Topo.BranchRadialNormalizationSquare
import Topo.BranchRadialNormalizationIsolation
import Topo.BranchRadialNormalizationTangentPolar

/-! Assembly for the actual GenusTwoCurveGeometry sphere and cover.  The local polar data is
kept visible in the statement; this file does not postulate its existence for
arbitrary topological SegmentWitness values. -/
noncomputable section
open Set Topology
namespace Topo.GenusTwoCoverInputs.BranchChart
open GenusTwo BranchRadialNormalization

/-- Two local radial graphs are normalized by explicit sphere ambient
isotopies fixing ALL six points. Full intersections are unchanged, each arc
retains its class, and the branch contribution is one transverse point. -/
theorem normalization_of_polar_data {C : Cover} {w : Space}
    {k : MarkedSphere.Mark} (Q : BranchChart C.p w (MarkedSphere.mark k))
    (hw : C.p w = MarkedSphere.mark k) {R : ℝ} (hR : 0 < R)
    (a b : MarkedSphere.Arc) (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hmarks : ∀ z, ‖z‖ ≤ R → Q.downMap z ∈ MarkedSphere.marks → z = 0)
    (ha : a.1 ∩ carrier Q.downMap R = Q.downMap '' graph f R)
    (hb : b.1 ∩ carrier Q.downMap R = Q.downMap '' graph g R)
    (hgap : ∀ r, 0 < r → r ≤ R → 0 < f r - g r ∧ f r - g r < 2 * Real.pi) :
    ∃ H K : AmbientIsotopy MarkedSphere.marks,
      (∀ t x, x ∉ carrier Q.downMap R → H.slice t x = x ∧ K.slice t x = x) ∧
      (∀ t, H.slice t '' a.1 ∩ K.slice t '' b.1 = a.1 ∩ b.1) ∧
      (H.slice 1 '' a.1) ∩ carrier Q.downMap (R / 3) =
        Q.downMap '' graph (fun _ ↦ Real.pi) (R / 3) ∧
      (K.slice 1 '' b.1) ∩ carrier Q.downMap (R / 3) =
        Q.downMap '' graph (fun _ ↦ 0) (R / 3) ∧
      AmbientIsotopic MarkedSphere.marks a.1 (H.slice 1 '' a.1) ∧
      AmbientIsotopic MarkedSphere.marks b.1 (K.slice 1 '' b.1) ∧
      SurfaceCurves.CrossesAt (C.p ⁻¹' (H.slice 1 '' a.1))
        (C.p ⁻¹' (K.slice 1 '' b.1)) w ∧
      (C.p ⁻¹' (H.slice 1 '' a.1) ∩ C.p ⁻¹' (K.slice 1 '' b.1)) ∩
        C.p ⁻¹' carrier Q.downMap (R / 3) = {w} ∧
      ((C.p ⁻¹' (H.slice 1 '' a.1) ∩ C.p ⁻¹' (K.slice 1 '' b.1)) ∩
        C.p ⁻¹' carrier Q.downMap (R / 3)).ncard = 1 := by
  obtain ⟨H, K, hs, hi, hna, hnb, hca, hcb⟩ :=
    normalize_in_chart Q.downMap_openEmbedding hR MarkedSphere.marks a.1 b.1
      hmarks f g hf hg ha hb hgap
  have hS : 0 < R / 3 := by linarith
  have hcross := Q.opposite_rays_cross hS hna hnb
  have hlocal : ((H.slice 1 '' a.1) ∩ (K.slice 1 '' b.1)) ∩
      carrier Q.downMap (R / 3) = {C.p w} := by
    calc
      _ = ((H.slice 1 '' a.1) ∩ carrier Q.downMap (R / 3)) ∩
          ((K.slice 1 '' b.1) ∩ carrier Q.downMap (R / 3)) := by
        ext x; simp only [mem_inter_iff]; tauto
      _ = Q.downMap '' (graph (fun _ ↦ Real.pi) (R / 3) ∩
          graph (fun _ ↦ 0) (R / 3)) := by
        rw [hna, hnb, Set.image_inter Q.downMap_openEmbedding.injective]
      _ = {C.p w} := by
        rw [graph_inter_eq_center hS.le (fun r _ _ ↦ by
          constructor <;> linarith [Real.pi_pos])]
        simp only [Set.image_singleton, Q.downMap_center, hw]
  have hwm : C.p w ∈ MarkedSphere.marks := ⟨k, hw.symm⟩
  obtain ⟨hcount, _, hn⟩ := C.shared_endpoint_contribution hwm hlocal
  exact ⟨H, K, hs, hi, hna, hnb, hca, hcb, hcross, hcount, hn⟩

/-- The explicit sphere motions also preserve the lifted ambient classes,
using precisely the already proved BranchedIsotopyLifting lifting result and its ordinary HL input. -/
theorem lifted_classes_preserved (C : Cover) (hl : UnbranchedHomotopyLifting)
    (H K : AmbientIsotopy MarkedSphere.marks) (a b : MarkedSphere.Arc) :
    SurfaceCurves.Isotopic (C.p ⁻¹' a.1) (C.p ⁻¹' (H.slice 1 '' a.1)) ∧
      SurfaceCurves.Isotopic (C.p ⁻¹' b.1) (C.p ⁻¹' (K.slice 1 '' b.1)) :=
  ⟨C.isotopic_preimages hl ⟨H, rfl⟩, C.isotopic_preimages hl ⟨K, rfl⟩⟩

/-- In the tangent case the angular sign, angular bounds, exclusion of other
marks, and isolation radius are all derived. The input is the unnormalized
polar representation of the original finite-intersection pair. -/
theorem normalization_of_tangent_polar_data {C : Cover} {w : Space}
    {k : MarkedSphere.Mark} (Q : BranchChart C.p w (MarkedSphere.mark k))
    (hw : C.p w = MarkedSphere.mark k) {R : ℝ} (hR : 0 < R)
    (a b : MarkedSphere.Arc) (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (heq : f 0 = g 0)
    (ha : a.1 ∩ carrier Q.downMap R = Q.downMap '' graph f R)
    (hb : b.1 ∩ carrier Q.downMap R = Q.downMap '' graph g R)
    (hfinite : (a.1 ∩ b.1).Finite) (h0 : MarkedSphere.mark k ∈ a.1 ∩ b.1) :
    ∃ S : ℝ, 0 < S ∧ S ≤ R ∧ ∃ H K : AmbientIsotopy MarkedSphere.marks,
      (∀ t x, x ∉ carrier Q.downMap S → H.slice t x = x ∧ K.slice t x = x) ∧
      (∀ t, H.slice t '' a.1 ∩ K.slice t '' b.1 = a.1 ∩ b.1) ∧
      AmbientIsotopic MarkedSphere.marks a.1 (H.slice 1 '' a.1) ∧
      AmbientIsotopic MarkedSphere.marks b.1 (K.slice 1 '' b.1) ∧
      SurfaceCurves.CrossesAt (C.p ⁻¹' (H.slice 1 '' a.1))
        (C.p ⁻¹' (K.slice 1 '' b.1)) w ∧
      (C.p ⁻¹' (H.slice 1 '' a.1) ∩ C.p ⁻¹' (K.slice 1 '' b.1)) ∩
        C.p ⁻¹' carrier Q.downMap (S / 3) = {w} ∧
      ((C.p ⁻¹' (H.slice 1 '' a.1) ∩ C.p ⁻¹' (K.slice 1 '' b.1)) ∩
        C.p ⁻¹' carrier Q.downMap (S / 3)).ncard = 1 := by
  have hc : Q.downMap 0 ∈ a.1 ∩ b.1 := by rw [Q.downMap_center]; exact h0
  obtain ⟨S, hS, hSR, H, K, hs, hi, hca, hcb, hn⟩ :=
    normalize_tangent_polar_pair Q.downMap_openEmbedding hR a.1 b.1 f g hf hg
      heq ha hb hfinite hc
  have hS3 : 0 < S / 3 := by linarith
  have hcross : SurfaceCurves.CrossesAt (C.p ⁻¹' (H.slice 1 '' a.1))
      (C.p ⁻¹' (K.slice 1 '' b.1)) w := by
    rcases hn with hn | hn
    · exact Q.opposite_rays_cross hS3 hn.1 hn.2
    · exact (Q.opposite_rays_cross hS3 hn.2 hn.1).symm
  have hlocal : ((H.slice 1 '' a.1) ∩ (K.slice 1 '' b.1)) ∩
      carrier Q.downMap (S / 3) = {C.p w} := by
    rw [hw]
    rcases hn with hn | hn
    · exact Q.opposite_rays_intersection hS3 hn.1 hn.2
    · simpa only [Set.inter_comm] using Q.opposite_rays_intersection hS3 hn.2 hn.1
  obtain ⟨he, _, hcard⟩ := C.shared_endpoint_contribution
    (show C.p w ∈ MarkedSphere.marks from ⟨k, hw.symm⟩) hlocal
  exact ⟨S, hS, hSR, H, K, hs, hi, hca, hcb, hcross, he, hcard⟩

end Topo.GenusTwoCoverInputs.BranchChart
