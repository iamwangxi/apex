import Topo.BranchRadialNormalizationPLDirections
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Concrete finite-support localization and central coordinates for OpenEdgeFlatness. -/
noncomputable section
open Set Topology
namespace Topo.OpenEdgeFlatness
open MarkedSphere ClassicalInputs BranchRadialNormalizationPLRoute

theorem arc_isClosed (a : Arc) : IsClosed a.1 := by
  rcases a.2 with hs | hc
  · obtain ⟨w⟩ := hs
    rw [← w.image]
    exact w.isClosedEmbedding.isClosed_range
  · obtain ⟨w⟩ := hc
    rw [← w.image]
    exact w.isClosedEmbedding.isClosed_range

/-- All other edges and all marked vertices can be excluded at once. -/
theorem isolate_open_edge {E : Type} [Fintype E] (G : ArcSystem E)
    (e : E) {x : Space} (hx : x ∈ (G.arc e).interior) :
    ∃ U : Set Space, IsOpen U ∧ x ∈ U ∧ U ∩ marks = ∅ ∧
      G.graph ∩ U = (G.arc e).1 ∩ U := by
  let B := marks ∪ ⋃ f : {f : E // f ≠ e}, (G.arc f.1).1
  have hB : IsClosed B := marks_finite.isClosed.union
    (isClosed_iUnion_of_finite fun f ↦ arc_isClosed (G.arc f.1))
  have hxB : x ∉ B := by
    rintro (hm | he)
    · exact hx.2 hm
    · obtain ⟨f, hf⟩ := mem_iUnion.mp he
      exact Set.disjoint_left.mp (G.disjoint e f.1 (Ne.symm f.2)) hx ⟨hf, hx.2⟩
  refine ⟨Bᶜ, hB.isOpen_compl, hxB, ?_, ?_⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro y ⟨hy, hm⟩
    exact hy (Or.inl hm)
  · ext y
    constructor
    · rintro ⟨hg, hy⟩
      refine ⟨?_, hy⟩
      rcases hg with hg | hg
      · obtain ⟨f, hf⟩ := mem_iUnion.mp hg
        by_cases hfe : f = e
        · simpa [hfe] using hf
        · exact False.elim (hy (Or.inr (mem_iUnion.mpr ⟨⟨f, hfe⟩, hf⟩)))
      · obtain ⟨v, _, hv⟩ := hg
        exact False.elim (hy (Or.inl ⟨v, hv⟩))
    · rintro ⟨he, hy⟩
      exact ⟨Or.inl (mem_iUnion.mpr ⟨e, he⟩), hy⟩

/-- Discard every PL segment which does not contain the base point. -/
theorem incident_neighborhood_at (n : ℕ) (p q : Fin n → Three)
    (hpq : ∀ i, OctahedralFacePair (p i) (q i)) (x : Space) :
    ∃ U : Set Space, IsOpen U ∧ x ∈ U ∧
      (⋃ i, radialSegment (p i) (q i)) ∩ U =
        (⋃ i : {i : Fin n // x ∈ radialSegment (p i) (q i)},
          radialSegment (p i.1) (q i.1)) ∩ U := by
  let B := ⋃ i : {i : Fin n // x ∉ radialSegment (p i) (q i)},
    radialSegment (p i.1) (q i.1)
  have hB : IsClosed B := isClosed_iUnion_of_finite
    (fun i ↦ (radialSegment_compact (hpq i.1)).isClosed)
  refine ⟨Bᶜ, hB.isOpen_compl, ?_, ?_⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact i.2 hi
  · ext y
    constructor
    · rintro ⟨hy, hyU⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      have hxi : x ∈ radialSegment (p i) (q i) := by
        by_contra hn
        exact hyU (mem_iUnion.mpr ⟨⟨i, hn⟩, hi⟩)
      exact ⟨mem_iUnion.mpr ⟨⟨i, hxi⟩, hi⟩, hyU⟩
    · rintro ⟨hy, hyU⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      exact ⟨mem_iUnion.mpr ⟨i.1, hi⟩, hyU⟩

def sphereLinear (A : Three ≃ₗᵢ[ℝ] Three) : Space ≃ₜ Space where
  toFun x := ⟨A x.1, by simpa only [Metric.mem_sphere, dist_zero_right, A.norm_map] using x.2⟩
  invFun x := ⟨A.symm x.1, by
    simpa only [Metric.mem_sphere, dist_zero_right, A.symm.norm_map] using x.2⟩
  left_inv x := Subtype.ext (A.symm_apply_apply x.1)
  right_inv x := Subtype.ext (A.apply_symm_apply x.1)
  continuous_toFun := (A.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (A.symm.continuous.comp continuous_subtype_val).subtype_mk _

def pointRotation (x : Space) : Three ≃ₗᵢ[ℝ] Three :=
  Submodule.reflection (ℝ ∙ (x.1 - vertex0))ᗮ

theorem pointRotation_center (x : Space) : pointRotation x x.1 = vertex0 := by
  apply Submodule.reflection_sub
  have hx : ‖x.1‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using x.2
  simpa [vertex0, markVector] using hx

def centralChart (x : Space) (z : ℂ) : Space :=
  (sphereLinear (pointRotation x)).symm (conePoint z)

def centralCoord (x y : Space) : ℂ := coneCoord (sphereLinear (pointRotation x) y)

theorem centralChart_openEmbedding (x : Space) : IsOpenEmbedding (centralChart x) :=
  (sphereLinear (pointRotation x)).symm.isOpenEmbedding.comp conePoint_openEmbedding

theorem centralChart_zero (x : Space) : centralChart x 0 = x := by
  apply (sphereLinear (pointRotation x)).injective
  change (sphereLinear (pointRotation x))
    ((sphereLinear (pointRotation x)).symm (conePoint 0)) =
    (sphereLinear (pointRotation x)) x
  rw [Homeomorph.apply_symm_apply, conePoint_center]
  exact Subtype.ext (pointRotation_center x).symm

theorem centralCoord_chart (x : Space) (z : ℂ) : centralCoord x (centralChart x z) = z := by
  unfold centralCoord centralChart
  rw [Homeomorph.apply_symm_apply, coneCoord_point]

theorem centralChart_rotated (x : Space) (z : ℂ) :
    pointRotation x (centralChart x z).1 = (conePoint z).1 :=
  congrArg Subtype.val ((sphereLinear (pointRotation x)).apply_symm_apply (conePoint z))

/-- A segment through the base point has only its two line directions in
the central coordinates, including when the base point is a subdivision point. -/
theorem incident_line_direction {p q : Three} {x : Space}
    (hpq : OctahedralFacePair p q) (hx : x ∈ radialSegment p q) {z : ℂ} (hz : z ≠ 0)
    (hseg : centralChart x z ∈ radialSegment p q) :
    direction z = direction (transverseVector (pointRotation x (q - p))) ∨
    direction z = direction (-transverseVector (pointRotation x (q - p))) := by
  obtain ⟨s, hs⟩ := hx
  obtain ⟨t, ht⟩ := hseg
  let A := pointRotation x
  let d := transverseVector (A (q - p))
  have hsA : A (mix p q s) = ‖mix p q s‖ • vertex0 := by
    have h := congrArg A hs.symm
    simpa only [mix, map_smul, A, pointRotation_center] using h
  have htA : A (mix p q t) = ‖mix p q t‖ • (conePoint z).1 := by
    have h := congrArg A ht.symm
    simpa only [mix, map_smul, A, centralChart_rotated] using h
  have hm : A (mix p q t) = A (mix p q s) + ((t : ℝ) - (s : ℝ)) • A (q - p) := by
    rw [← map_smul, ← map_add]
    congr 1
    unfold mix
    module
  have hs1 : A (mix p q s) 1 = 0 := by
    rw [hsA]
    simp [vertex0, markVector, PiLp.smul_apply]
  have hs2 : A (mix p q s) 2 = 0 := by
    rw [hsA]
    simp [vertex0, markVector, PiLp.smul_apply]
  have ht1 : A (mix p q t) 1 = ‖mix p q t‖ * ‖poleVector z‖⁻¹ * z.re := by
    rw [htA]
    simp [PiLp.smul_apply, conePoint_coord1, mul_assoc]
  have ht2 : A (mix p q t) 2 = ‖mix p q t‖ * ‖poleVector z‖⁻¹ * z.im := by
    rw [htA]
    simp [PiLp.smul_apply, conePoint_coord2, mul_assoc]
  have hm1 : A (mix p q t) 1 = ((t : ℝ) - (s : ℝ)) * d.re := by
    rw [hm]
    simp [PiLp.add_apply, PiLp.smul_apply, hs1, d, transverseVector]
  have hm2 : A (mix p q t) 2 = ((t : ℝ) - (s : ℝ)) * d.im := by
    rw [hm]
    simp [PiLp.add_apply, PiLp.smul_apply, hs2, d, transverseVector]
  have hnt : 0 < ‖mix p q t‖ := norm_pos_iff.mpr (face_mix_nonzero hpq t)
  let c : ℝ := ((t : ℝ) - (s : ℝ)) / (‖mix p q t‖ * ‖poleVector z‖⁻¹)
  have hden : 0 < ‖mix p q t‖ * ‖poleVector z‖⁻¹ :=
    mul_pos hnt (inv_pos.mpr (norm_pos_iff.mpr (poleVector_nonzero z)))
  have hzc : z = c • d := by
    apply Complex.ext
    · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      dsimp [c]
      rw [div_mul_eq_mul_div]
      exact (eq_div_iff hden.ne').mpr (by nlinarith [ht1.symm.trans hm1])
    · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      dsimp [c]
      rw [div_mul_eq_mul_div]
      exact (eq_div_iff hden.ne').mpr (by nlinarith [ht2.symm.trans hm2])
  have hc : c ≠ 0 := by
    intro he
    exact hz (by rw [hzc, he, zero_smul])
  rcases lt_or_gt_of_ne hc with hc | hc
  · right
    have he : z = (-c) • (-d) := by rw [hzc]; simp
    rw [he]
    exact direction_pos_smul (neg_pos.mpr hc) _
  · left
    rw [hzc]
    exact direction_pos_smul hc _

/-- A finite PL support has finitely many local line directions at EVERY point. -/
theorem pl_directions_near (Z : Set Space) (hPL : OctahedralPL Z) (x : Space) :
    ∃ U : Set Space, IsOpen U ∧ x ∈ U ∧ ∃ F : Set ℂ, F.Finite ∧
      ∀ z, z ≠ 0 → centralChart x z ∈ Z ∩ U → direction z ∈ F := by
  obtain ⟨n, p, q, hpq, hZ⟩ := hPL
  obtain ⟨U, hU, hxU, hinc⟩ := incident_neighborhood_at n p q hpq x
  let F := Set.range (fun i : Fin n × Bool ↦
    direction (if i.2 then -transverseVector (pointRotation x (q i.1 - p i.1))
      else transverseVector (pointRotation x (q i.1 - p i.1))))
  refine ⟨U, hU, hxU, F, Set.finite_range _, ?_⟩
  intro z hz hx
  rw [hZ, hinc] at hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx.1
  rcases incident_line_direction (hpq i.1) i.2 hz hi with h | h
  · exact ⟨(i.1, false), h.symm⟩
  · exact ⟨(i.1, true), h.symm⟩

end Topo.OpenEdgeFlatness
