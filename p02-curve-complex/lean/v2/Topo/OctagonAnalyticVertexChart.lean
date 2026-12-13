import Topo.OctagonVertexRootCoordinates

/-! An explicit open neighborhood in the image of the fourth-root vertex embedding. -/
noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace Topo.GenusTwo.HolomorphicCoordinates

theorem fourth_power_orbit {z c : ℂ} (h : z ^ (4 : ℕ) = c ^ (4 : ℕ)) :
    ∃ n : Fin 4, z = Complex.I ^ n.val * c := by
  have h2 : (z ^ 2) ^ 2 = (c ^ 2) ^ 2 := by simpa [← pow_mul] using h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h2 | h2
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with he | he
    · exact ⟨0, by simpa using he⟩
    · exact ⟨2, by simpa [Complex.I_sq] using he⟩
  · have hi : z ^ 2 = (Complex.I * c) ^ 2 := by simpa [mul_pow, Complex.I_sq] using h2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hi with he | he
    · exact ⟨1, by simpa using he⟩
    · exact ⟨3, by simpa [pow_succ, Complex.I_sq] using he⟩

/-- Inverse of the negative local logarithm on a small right half-disk. -/
theorem exists_cornerParameter {q : ℂ} (hr : 0 ≤ q.re) (hn : ‖q‖ < 1 / 16) :
    ∃ p : halfDiamond, cornerLogParameter p = q := by
  let u : ℝ := -8 * q.im / (2 * Real.pi)
  let v : ℝ := 1 - Real.exp (-q.re)
  have hu : |u| ≤ 2 * ‖q‖ := by
    dsimp [u]
    rw [abs_div, abs_mul, abs_of_neg (by norm_num : (-8 : ℝ) < 0),
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
    have hp : 2 ≤ Real.pi := Real.two_le_pi
    nlinarith [Complex.abs_im_le_norm q, norm_nonneg q]
  have hv0 : 0 ≤ v := by
    dsimp [v]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr))
  have hv : v ≤ ‖q‖ := by
    dsimp [v]
    linarith [Real.one_sub_le_exp_neg q.re, Complex.re_le_norm q]
  have huv : |u| + v ≤ 1 / 4 := by linarith
  have hub : u ∈ Icc (-1 / 4 : ℝ) (1 / 4) := by
    exact ⟨by linarith [(abs_le.mp hu).1, hv0], by linarith [(abs_le.mp hu).2, hv0]⟩
  have hvb : v ∈ Icc (0 : ℝ) (1 / 4) := ⟨hv0, by linarith⟩
  let p : halfDiamond := ⟨(⟨u, hub⟩, ⟨v, hvb⟩), huv⟩
  refine ⟨p, ?_⟩
  apply Complex.ext
  · rw [cornerLogParameter_re]
    change -Real.log (1 - v) = q.re
    dsimp [v]
    rw [sub_sub_cancel, Real.log_exp, neg_neg]
  · rw [cornerLogParameter_im]
    change -(2 * Real.pi * u / 8) = q.im
    dsimp [u]
    field_simp

def phaseOrbitIndex (b : Bool) (n : Fin 4) : Fin 8 :=
  ⟨2 * n.val + if b then 1 else 0, by cases b <;> simp <;> omega⟩

theorem cornerPhase_orbit (b : Bool) (n : Fin 4) :
    cornerPhase (phaseOrbitIndex b n) =
      cornerPhase (if b then 1 else 0) * Complex.I ^ n.val := by
  unfold cornerPhase phaseOrbitIndex
  have he : ((Real.pi * ((2 * n.val + if b then 1 else 0 : ℕ) : ℝ) / 4 +
      Real.pi / 8 : ℝ) : ℂ) * Complex.I =
      ((Real.pi * ((if b then 1 else 0 : Fin 8) : ℝ) / 4 + Real.pi / 8 : ℝ) : ℂ) * Complex.I +
      (n.val : ℂ) * ((Real.pi / 2 : ℝ) * Complex.I) := by
    cases b <;> norm_num <;> push_cast <;> ring
  rw [he, Complex.exp_add, Complex.exp_nat_mul]
  rw [show Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I by
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using Complex.exp_pi_div_two_mul_I]

theorem cornerRoot_mem_vertexRootRange (i : Fin 8) (p : halfDiamond) :
    cornerRoot i p ∈ Set.range vertexRootMap := by
  refine ⟨triangleSquareMap (i, diamondToTriangle p), ?_⟩
  rw [vertexRootMap_squareMap]
  change cornerRoot i (diamondTriangleHomeomorph.symm (diamondTriangleHomeomorph p)) = cornerRoot i p
  rw [Homeomorph.symm_apply_apply]

theorem rootRange_of_base {z : ℂ} (hz : ‖z‖ < 1 / 2) (b : Bool)
    (hr : 0 ≤ (z ^ (4 : ℕ) / cornerPhase (if b then 1 else 0) ^ (4 : ℕ)).re) :
    z ∈ Set.range vertexRootMap := by
  let i : Fin 8 := if b then 1 else 0
  let q : ℂ := z ^ (4 : ℕ) / cornerPhase i ^ (4 : ℕ)
  have hphase : ‖cornerPhase i‖ = 1 := by simp [cornerPhase, Complex.norm_exp]
  have hqn : ‖q‖ < 1 / 16 := by
    dsimp [q]
    rw [norm_div, norm_pow, norm_pow, hphase]
    norm_num only [one_pow, div_one]
    have hs : ‖z‖ ^ 2 < 1 / 4 := by nlinarith [norm_nonneg z]
    nlinarith [sq_nonneg (‖z‖ ^ 2)]
  obtain ⟨p, hp⟩ := exists_cornerParameter hr hqn
  let c : ℂ := cornerRoot i p
  have hc : c ^ (4 : ℕ) = z ^ (4 : ℕ) := by
    dsimp [c]
    rw [cornerRoot, mul_pow, fourthRoot_fourth, hp]
    exact mul_div_cancel₀ _ (pow_ne_zero 4 (cornerPhase_ne_zero i))
  obtain ⟨n, hn⟩ := fourth_power_orbit hc.symm
  have he : cornerRoot (phaseOrbitIndex b n) p = z := by
    rw [cornerRoot, cornerPhase_orbit, hn]
    dsimp [c, cornerRoot, i]
    ring
  exact he ▸ cornerRoot_mem_vertexRootRange (phaseOrbitIndex b n) p

/-- A whole Euclidean disk lies in the image, proved without invariance of domain. -/
theorem vertexRootRange_contains_ball :
    Metric.ball (0 : ℂ) (1 / 2) ⊆ Set.range vertexRootMap := by
  intro z hz
  have hzn : ‖z‖ < 1 / 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  by_cases hr : 0 ≤ (z ^ (4 : ℕ) / Complex.I).re
  · apply rootRange_of_base hzn false
    simpa [cornerPhase_fourth] using hr
  · apply rootRange_of_base hzn true
    simpa [cornerPhase_fourth, div_neg, Complex.neg_re] using (neg_nonneg.mpr (le_of_not_ge hr))

theorem embedding_image_open_in_open_range {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] {f : A → B} (hf : IsEmbedding f)
    {D : Set A} (hD : IsOpen D) {U : Set B} (hU : IsOpen U)
    (hUr : U ⊆ Set.range f) (hDU : f '' D ⊆ U) : IsOpen (f '' D) := by
  obtain ⟨V, hV, he⟩ := hf.isInducing.image_eq_isOpen_inter_range hD
  have hEq : f '' D = V ∩ U := by
    apply Set.Subset.antisymm
    · intro x hx
      exact ⟨(he ▸ hx).1, hDU hx⟩
    · intro x hx
      rw [he]
      exact ⟨hx.1, hUr hx.2⟩
  rw [hEq]
  exact hV.inter hU

def rootChartDomain : Set VertexSquare :=
  vertexSquareMap ⁻¹' vertexNeighborhood ∩
    vertexRootMap ⁻¹' Metric.ball (0 : ℂ) (1 / 2)

theorem rootChartDomain_isOpen : IsOpen rootChartDomain :=
  (vertexNeighborhood_isOpen.preimage vertexSquareMap_continuous).inter
    (Metric.isOpen_ball.preimage vertexRootMap_continuous)

def rootSquareOrigin : VertexSquare := triangleSquareMap (0, diamondToTriangle cornerOrigin)

theorem rootSquareOrigin_projection : vertexSquareMap rootSquareOrigin = singularVertex := by
  rw [rootSquareOrigin, vertexSquareMap_squareMap]
  change cornerMap (cornerOrder 0)
    (diamondTriangleHomeomorph.symm (diamondTriangleHomeomorph cornerOrigin)) = singularVertex
  rw [Homeomorph.symm_apply_apply, cornerOrigin_projection]

theorem rootSquareOrigin_coordinate : vertexRootMap rootSquareOrigin = 0 := by
  rw [rootSquareOrigin, vertexRootMap_squareMap]
  change cornerRoot 0
    (diamondTriangleHomeomorph.symm (diamondTriangleHomeomorph cornerOrigin)) = 0
  rw [Homeomorph.symm_apply_apply]
  exact (cornerRoot_zero_iff _ _).mpr cornerOrigin_parameter

theorem rootSquareOrigin_mem : rootSquareOrigin ∈ rootChartDomain := by
  constructor
  · change vertexSquareMap rootSquareOrigin ∈ vertexNeighborhood
    rw [rootSquareOrigin_projection]
    exact singularVertex_mem_neighborhood
  · change vertexRootMap rootSquareOrigin ∈ Metric.ball (0 : ℂ) (1 / 2)
    rw [rootSquareOrigin_coordinate]
    simp

instance rootChartDomain_nonempty : Nonempty rootChartDomain :=
  ⟨⟨rootSquareOrigin, rootSquareOrigin_mem⟩⟩

def rootChartSourceMap : rootChartDomain → Space := vertexSquareMap ∘ Subtype.val
def rootChartTargetMap : rootChartDomain → ℂ := vertexRootMap ∘ Subtype.val

theorem rootChartSourceMap_isOpenEmbedding : IsOpenEmbedding rootChartSourceMap := by
  refine ⟨vertexSquareMap_isClosedEmbedding.isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
  rw [rootChartSourceMap, Set.range_comp, Subtype.range_coe_subtype]
  apply embedding_image_open_in_open_range vertexSquareMap_isClosedEmbedding.isEmbedding
    rootChartDomain_isOpen vertexNeighborhood_isOpen
  · intro x hx
    obtain ⟨p, hp⟩ := vertexNeighborhood_subset_range hx
    exact ⟨p.1, hp⟩
  · rintro x ⟨p, hp, rfl⟩
    exact hp.1

theorem rootChartTargetMap_isOpenEmbedding : IsOpenEmbedding rootChartTargetMap := by
  refine ⟨vertexRootMap_isClosedEmbedding.isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
  rw [rootChartTargetMap, Set.range_comp, Subtype.range_coe_subtype]
  apply embedding_image_open_in_open_range vertexRootMap_isClosedEmbedding.isEmbedding
    rootChartDomain_isOpen Metric.isOpen_ball vertexRootRange_contains_ball
  rintro x ⟨p, hp, rfl⟩
  exact hp.2

/-- A genuine local homeomorphism at the unique vertex with fourth-root coordinates. -/
def rootVertexChart : OpenPartialHomeomorph Space ℂ :=
  (rootChartSourceMap_isOpenEmbedding.toOpenPartialHomeomorph rootChartSourceMap).symm.trans
    (rootChartTargetMap_isOpenEmbedding.toOpenPartialHomeomorph rootChartTargetMap)

theorem rootVertexChart_source : rootVertexChart.source = Set.range rootChartSourceMap := by
  simp [rootVertexChart]

theorem rootVertexChart_contains : singularVertex ∈ rootVertexChart.source := by
  rw [rootVertexChart_source]
  exact ⟨⟨rootSquareOrigin, rootSquareOrigin_mem⟩, rootSquareOrigin_projection⟩

theorem rootVertexChart_apply (p : rootChartDomain) :
    rootVertexChart (rootChartSourceMap p) = rootChartTargetMap p := by
  simp [rootVertexChart, OpenPartialHomeomorph.trans_apply,
    IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

theorem rootVertexChart_sector (i : Fin 8) (p : cornerTriangle)
    (hp : triangleSquareMap (i, p) ∈ rootChartDomain) :
    rootVertexChart (triangleCornerMap i p) = triangleRoot i p := by
  let q : rootChartDomain := ⟨triangleSquareMap (i, p), hp⟩
  have hs : rootChartSourceMap q = triangleCornerMap i p := vertexSquareMap_squareMap (i, p)
  have ht : rootChartTargetMap q = triangleRoot i p := vertexRootMap_squareMap (i, p)
  rw [← hs, rootVertexChart_apply, ht]

end Topo.GenusTwo.HolomorphicCoordinates
