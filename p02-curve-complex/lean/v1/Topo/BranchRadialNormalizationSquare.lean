import Topo.BranchRadialNormalizationNormalization

/-! The two opposite downstairs rays lift to the two coordinate axes under
z ↦ z².  A complete branch fiber has one point, rather than two sheets. -/
noncomputable section
open Set Topology
namespace Topo.BranchRadialNormalization

theorem norm_sq_coordinates (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, pow_two]

theorem square_positive_ray (z : ℂ) (S : ℝ) :
    z ^ 2 ∈ graph (fun _ ↦ 0) S ↔ z.im = 0 ∧ ‖z‖ ^ 2 ≤ S := by
  constructor
  · rintro ⟨r, hr, he⟩
    have hre := congrArg Complex.re he
    have him := congrArg Complex.im he
    simp [polar, pow_two, Complex.mul_re, Complex.mul_im] at hre him
    have hmul : z.re * z.im = 0 := by nlinarith
    have hzi : z.im = 0 := by
      rcases mul_eq_zero.mp hmul with h | h
      · nlinarith [sq_nonneg z.im, hr.1]
      · exact h
    refine ⟨hzi, ?_⟩
    rw [norm_sq_coordinates, hzi]
    nlinarith [hr.2]
  · rintro ⟨hi, hn⟩
    refine ⟨z.re ^ 2, ⟨sq_nonneg _, ?_⟩, ?_⟩
    · rw [norm_sq_coordinates, hi] at hn; nlinarith
    · apply Complex.ext <;> simp [polar, pow_two, hi, Complex.mul_re, Complex.mul_im]

theorem square_negative_ray (z : ℂ) (S : ℝ) :
    z ^ 2 ∈ graph (fun _ ↦ Real.pi) S ↔ z.re = 0 ∧ ‖z‖ ^ 2 ≤ S := by
  constructor
  · rintro ⟨r, hr, he⟩
    have hre := congrArg Complex.re he
    have him := congrArg Complex.im he
    simp [polar, pow_two, Complex.mul_re, Complex.mul_im] at hre him
    have hmul : z.re * z.im = 0 := by nlinarith
    have hzr : z.re = 0 := by
      rcases mul_eq_zero.mp hmul with h | h
      · linarith
      · nlinarith [sq_nonneg z.re, hr.1]
    refine ⟨hzr, ?_⟩
    rw [norm_sq_coordinates, hzr]
    nlinarith [hr.2]
  · rintro ⟨hr, hn⟩
    refine ⟨z.im ^ 2, ⟨sq_nonneg _, ?_⟩, ?_⟩
    · rw [norm_sq_coordinates, hr] at hn; nlinarith
    · apply Complex.ext <;> simp [polar, pow_two, hr, Complex.mul_re, Complex.mul_im]

theorem square_ray_intersection {S : ℝ} (hS : 0 ≤ S) :
    (fun z : ℂ ↦ z ^ 2) ⁻¹' graph (fun _ ↦ Real.pi) S ∩
      (fun z : ℂ ↦ z ^ 2) ⁻¹' graph (fun _ ↦ 0) S = {0} := by
  ext z
  simp only [mem_inter_iff, mem_preimage, square_negative_ray, square_positive_ray,
    mem_singleton_iff]
  constructor
  · rintro ⟨⟨hr, _⟩, ⟨hi, _⟩⟩; exact Complex.ext hr hi
  · rintro rfl; simp [hS]

def ballHomeomorph (r : ℝ) (hr : 0 < r) : ℂ ≃ₜ Metric.ball (0 : ℂ) r := by
  let q := OpenPartialHomeomorph.univBall (0 : ℂ) r
  exact (Homeomorph.Set.univ ℂ).symm.trans
    ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source (0 : ℂ) r).symm).trans
      (q.toHomeomorphSourceTarget.trans
        (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target (0 : ℂ) hr))))

theorem ballHomeomorph_formula (r : ℝ) (hr : 0 < r) (z : ℂ) :
    (ballHomeomorph r hr z).1 = r • ((Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ • z) := by
  change OpenPartialHomeomorph.univBall (0 : ℂ) r z = _
  rw [OpenPartialHomeomorph.univBall, dif_pos hr]
  change r • ((Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ • z) + 0 = _
  simp

theorem ballHomeomorph_re (r : ℝ) (hr : 0 < r) (z : ℂ) :
    (ballHomeomorph r hr z).1.re = 0 ↔ z.re = 0 := by
  rw [ballHomeomorph_formula]
  have hs : (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ ≠ 0 := by positivity
  simp [hr.ne', hs]
theorem ballHomeomorph_im (r : ℝ) (hr : 0 < r) (z : ℂ) :
    (ballHomeomorph r hr z).1.im = 0 ↔ z.im = 0 := by
  rw [ballHomeomorph_formula]
  have hs : (Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ ≠ 0 := by positivity
  simp [hr.ne', hs]

theorem ballHomeomorph_center (r : ℝ) (hr : 0 < r) :
    (ballHomeomorph r hr 0).1 = 0 := by rw [ballHomeomorph_formula]; simp

end Topo.BranchRadialNormalization

namespace Topo.GenusTwoCoverInputs.Cover
open GenusTwo BranchRadialNormalization

theorem branch_preimage_singleton (C : Cover) {w : Space}
    (hw : C.p w ∈ MarkedSphere.marks) : C.p ⁻¹' {C.p w} = {w} := by
  ext x
  simp only [mem_preimage, mem_singleton_iff]
  exact ⟨C.fiber_eq_at_branch hw, fun h ↦ h ▸ rfl⟩

/-- Exact local full-preimage intersection and its finite cardinality.
No transversality or minimality is needed for this cardinality statement. -/
theorem shared_endpoint_contribution (C : Cover) {w : Space}
    (hw : C.p w ∈ MarkedSphere.marks) {a b U : Set MarkedSphere.Space}
    (hlocal : (a ∩ b) ∩ U = {C.p w}) :
    (C.p ⁻¹' a ∩ C.p ⁻¹' b) ∩ C.p ⁻¹' U = {w} ∧
      ((C.p ⁻¹' a ∩ C.p ⁻¹' b) ∩ C.p ⁻¹' U).Finite ∧
      ((C.p ⁻¹' a ∩ C.p ⁻¹' b) ∩ C.p ⁻¹' U).ncard = 1 := by
  have he : (C.p ⁻¹' a ∩ C.p ⁻¹' b) ∩ C.p ⁻¹' U = {w} := by
    rw [← Set.preimage_inter, ← Set.preimage_inter, hlocal, C.branch_preimage_singleton hw]
  exact ⟨he, he ▸ Set.finite_singleton w, by rw [he]; exact Set.ncard_singleton w⟩

end Topo.GenusTwoCoverInputs.Cover

namespace Topo.GenusTwoCoverInputs.BranchChart
open GenusTwo BranchRadialNormalization

def downMap {C : Cover} {w : Space} {b : MarkedSphere.Space}
    (Q : BranchChart C.p w b) (z : ℂ) : MarkedSphere.Space := (Q.target.symm z).1
theorem downMap_openEmbedding {C : Cover} {w : Space}
    {b : MarkedSphere.Space} (Q : BranchChart C.p w b) : IsOpenEmbedding Q.downMap :=
  Q.open_downstairs.isOpenEmbedding_subtypeVal.comp Q.target.symm.isOpenEmbedding
theorem downMap_center {C : Cover} {w : Space}
    {b : MarkedSphere.Space} (Q : BranchChart C.p w b) : Q.downMap 0 = b := by
  have h := congrArg (fun z ↦ (Q.target.symm z).1) Q.center_target
  simpa [downMap] using h.symm

def upMap {C : Cover} {w : Space} {b : MarkedSphere.Space}
    (Q : BranchChart C.p w b) (z : ℂ) : Space := (Q.source.symm z).1
theorem upMap_openEmbedding {C : Cover} {w : Space}
    {b : MarkedSphere.Space} (Q : BranchChart C.p w b) : IsOpenEmbedding Q.upMap :=
  Q.open_upstairs.isOpenEmbedding_subtypeVal.comp Q.source.symm.isOpenEmbedding
theorem upMap_center {C : Cover} {w : Space}
    {b : MarkedSphere.Space} (Q : BranchChart C.p w b) : Q.upMap 0 = w := by
  have h := congrArg (fun z ↦ (Q.source.symm z).1) Q.center_source
  simpa [upMap] using h.symm
theorem square_upMap {C : Cover} {w : Space} {b : MarkedSphere.Space}
    (Q : BranchChart C.p w b) (z : ℂ) : C.p (Q.upMap z) = Q.downMap (z ^ 2) := by
  have h := Q.square (Q.source.symm z)
  have ht := congrArg (fun z ↦ (Q.target.symm z).1) h
  simpa [upMap, downMap] using ht

theorem opposite_rays_intersection {C : Cover} {w : Space}
    {b : MarkedSphere.Space} (Q : BranchChart C.p w b) {S : ℝ} (hS : 0 < S)
    {a d : Set MarkedSphere.Space}
    (ha : a ∩ carrier Q.downMap S = Q.downMap '' graph (fun _ ↦ Real.pi) S)
    (hd : d ∩ carrier Q.downMap S = Q.downMap '' graph (fun _ ↦ 0) S) :
    (a ∩ d) ∩ carrier Q.downMap S = {b} := by
  calc
    _ = (a ∩ carrier Q.downMap S) ∩ (d ∩ carrier Q.downMap S) := by
      ext x; simp only [mem_inter_iff]; tauto
    _ = Q.downMap '' (graph (fun _ ↦ Real.pi) S ∩ graph (fun _ ↦ 0) S) := by
      rw [ha, hd, Set.image_inter Q.downMap_openEmbedding.injective]
    _ = {b} := by
      rw [graph_inter_eq_center hS.le (fun r _ _ ↦ by
        constructor <;> linarith [Real.pi_pos])]
      simp only [Set.image_singleton, Q.downMap_center]

/-- The normal form gives the existing GenusTwoCurveGeometry topological crossing predicate.
This is stronger than simply counting the singleton branch fiber. -/
theorem opposite_rays_cross {C : Cover} {w : Space}
    {b : MarkedSphere.Space} (Q : BranchChart C.p w b) {S : ℝ} (hS : 0 < S)
    {a d : Set MarkedSphere.Space}
    (ha : a ∩ carrier Q.downMap S = Q.downMap '' graph (fun _ ↦ Real.pi) S)
    (hd : d ∩ carrier Q.downMap S = Q.downMap '' graph (fun _ ↦ 0) S) :
    SurfaceCurves.CrossesAt (C.p ⁻¹' a) (C.p ⁻¹' d) w := by
  let r := Real.sqrt S
  have hr : 0 < r := Real.sqrt_pos.mpr hS
  let v : ℂ → Space := fun z ↦ Q.upMap ((ballHomeomorph r hr) z).1
  have hv : IsOpenEmbedding v := Q.upMap_openEmbedding.comp
    (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp
      (ballHomeomorph r hr).isOpenEmbedding)
  have hv0 : v 0 = w := by
    simp only [v, ballHomeomorph_center, Q.upMap_center]
  let U := Set.range v
  let e : U ≃ₜ (ℝ × ℝ) := hv.isEmbedding.toHomeomorph.symm.trans
    ((Complex.equivRealProdCLM.toHomeomorph).trans (Homeomorph.prodComm ℝ ℝ))
  have hmem (z : ℂ) : ‖((ballHomeomorph r hr) z).1 ^ 2‖ ≤ S := by
    have hh : ‖((ballHomeomorph r hr) z).1‖ < r := by
      simpa only [Metric.mem_ball, dist_zero_right] using ((ballHomeomorph r hr) z).2
    rw [norm_pow]
    have hs : r ^ 2 = S := Real.sq_sqrt hS.le
    nlinarith [norm_nonneg ((ballHomeomorph r hr) z).1]
  have hrep (Z : Set MarkedSphere.Space) (f : ℝ → ℝ)
      (hZ : Z ∩ carrier Q.downMap S = Q.downMap '' graph f S) (z : ℂ) :
      C.p (v z) ∈ Z ↔ ((ballHomeomorph r hr) z).1 ^ 2 ∈ graph f S := by
    have hi : Q.downMap (((ballHomeomorph r hr) z).1 ^ 2) ∈ carrier Q.downMap S := by
      rw [carrier_eq]
      exact ⟨_, by simpa only [Metric.mem_closedBall, dist_zero_right] using hmem z, rfl⟩
    rw [show C.p (v z) = Q.downMap (((ballHomeomorph r hr) z).1 ^ 2) from
      Q.square_upMap _]
    have hi' : Q.downMap (((ballHomeomorph r hr) z).1 ^ 2) ∈ Z ↔
        Q.downMap (((ballHomeomorph r hr) z).1 ^ 2) ∈ Z ∩ carrier Q.downMap S := by
      simp only [mem_inter_iff, hi, and_true]
    rw [hi', hZ]
    constructor
    · rintro ⟨y, hy, he⟩
      exact Q.downMap_openEmbedding.injective he ▸ hy
    · intro hz; exact ⟨_, hz, rfl⟩
  refine ⟨U, hv.isOpen_range, ⟨0, hv0⟩, e, ?_, ?_, ?_⟩
  · have hw0 : (⟨w, ⟨0, hv0⟩⟩ : U) = hv.isEmbedding.toHomeomorph 0 := by
      apply Subtype.ext; exact hv0.symm
    rw [hw0]
    simp [e]
  · intro y
    obtain ⟨z, hz⟩ := y.2
    have hy : y = hv.isEmbedding.toHomeomorph z := Subtype.ext hz.symm
    rw [hy]
    simp only [e, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    change C.p (v z) ∈ a ↔ z.re = 0
    rw [hrep a (fun _ ↦ Real.pi) ha, square_negative_ray]
    have hn : ‖((ballHomeomorph r hr) z).1‖ ^ 2 ≤ S := by simpa only [norm_pow] using hmem z
    simp only [hn, and_true, ballHomeomorph_re]
  · intro y
    obtain ⟨z, hz⟩ := y.2
    have hy : y = hv.isEmbedding.toHomeomorph z := Subtype.ext hz.symm
    rw [hy]
    simp only [e, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    change C.p (v z) ∈ d ↔ z.im = 0
    rw [hrep d (fun _ ↦ 0) hd, square_positive_ray]
    have hn : ‖((ballHomeomorph r hr) z).1‖ ^ 2 ≤ S := by simpa only [norm_pow] using hmem z
    simp only [hn, and_true, ballHomeomorph_im]

end Topo.GenusTwoCoverInputs.BranchChart
