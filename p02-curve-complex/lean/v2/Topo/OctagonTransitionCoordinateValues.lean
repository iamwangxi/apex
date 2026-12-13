import Topo.OctagonAnalyticTransitionBranches

/-! Representative identities for the actual conformal chart transitions. -/
noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace Topo.GenusTwo.AnalyticTransitions
open HolomorphicCoordinates

theorem vertex_eighth (k : Fin 8) : (vertex k).1 ^ (8 : ℕ) = 1 := by
  rw [vertex, edge_coe]
  simp only [Set.Icc.coe_zero, add_zero]
  rw [← Complex.exp_nat_mul]
  simp only [Nat.cast_ofNat]
  rw [show (8 : ℂ) * (((2 * Real.pi * (k : ℝ) / 8 : ℝ) : ℂ) * Complex.I) =
    (k.val : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_nat_mul_two_pi_mul_I k.val

theorem seamFactor_eighth (k : Fin 8) : seamFactor k ^ (8 : ℕ) = 1 := by
  rw [seamFactor, ← Complex.exp_nat_mul]
  simp only [Nat.cast_ofNat]
  rw [show (8 : ℂ) * (((2 * Real.pi * ((k : ℝ) + (mate k : ℝ) + 1) / 8 : ℝ) : ℂ) * Complex.I) =
    ((k.val + (mate k).val + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_nat_mul_two_pi_mul_I _

def cornerInverse (i : Fin 8) (w : ℂ) : ℂ :=
  (vertex (cornerOrder i)).1 * Complex.exp (-(w / cornerPhase i) ^ (4 : ℕ))

theorem cornerInverse_root (i : Fin 8) (p : halfDiamond) :
    cornerInverse i (cornerRoot i p) = (cornerDiskMap (cornerOrder i) p).1 := by
  have he : cornerRoot i p / cornerPhase i = cornerLogParameter p ^ (1 / 4 : ℂ) := by
    simp [cornerRoot, cornerPhase_ne_zero, mul_comm]
  rw [cornerInverse, he, fourthRoot_fourth, cornerLogParameter_eq_neg_log, neg_neg,
    Complex.exp_log]
  · exact mul_div_cancel₀ _ (by
      have h := vertex_eighth (cornerOrder i)
      intro he; simp [he] at h)
  · apply div_ne_zero
    · have hn := cornerDiskMap_norm (cornerOrder i) p
      exact norm_ne_zero_iff.mp (by rw [hn]; exact ne_of_gt (cornerRadius_pos p))
    · have h := vertex_eighth (cornerOrder i)
      intro he; simp [he] at h

theorem cornerInverse_is_rootBranch (i : Fin 8) :
    ∃ (a : EighthUnit) (b : Bool), cornerInverse i = rootBranch a b := by
  let a : EighthUnit := ⟨(vertex (cornerOrder i)).1, vertex_eighth _⟩
  rcases cornerPhase_fourth_cases i with hi | hi
  · refine ⟨a, true, ?_⟩
    funext w
    change (vertex (cornerOrder i)).1 * Complex.exp (-(w / cornerPhase i) ^ (4 : ℕ)) =
      (vertex (cornerOrder i)).1 * Complex.exp (Complex.I * w ^ (4 : ℕ))
    rw [div_pow, hi]
    congr 2
    simp [div_eq_mul_inv, Complex.inv_I, mul_comm]
  · refine ⟨a, false, ?_⟩
    funext w
    change (vertex (cornerOrder i)).1 * Complex.exp (-(w / cornerPhase i) ^ (4 : ℕ)) =
      (vertex (cornerOrder i)).1 * Complex.exp (-Complex.I * w ^ (4 : ℕ))
    rw [div_pow, hi]
    congr 2
    simp [div_eq_mul_inv, Complex.inv_I, mul_comm]

theorem seamExchange_rootBranch (k : Fin 8) (a : EighthUnit) (b : Bool) :
    ∃ (c : EighthUnit) (d : Bool),
      (fun w ↦ seamExchange k (rootBranch a b w)) = rootBranch c d := by
  let c : EighthUnit := ⟨seamFactor k / a.1, by rw [div_pow, seamFactor_eighth, a.2]; simp⟩
  refine ⟨c, !b, ?_⟩
  funext w
  have hs : branchSign (!b) = -branchSign b := by cases b <;> simp [branchSign]
  simp [seamExchange, rootBranch, c, hs, div_eq_mul_inv, Complex.exp_neg,
    mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]

theorem sector_ne_vertex (k : Fin 8) (r t : unitInterval)
    (ht : (0 : ℝ) < t ∧ (t : ℝ) < 1) :
    projection (sectorPoint k r t) ≠ singularVertex := by
  intro h
  have hn := projection_norm_eq h
  have hr : r = 1 := Subtype.ext (by
    have hv : ‖(vertex 0).1‖ = 1 := edge_on_boundary 0 0
    simpa only [sectorPoint_norm, Set.Icc.coe_one] using hn.trans hv)
  rw [hr, sectorPoint_one] at h
  have hv := (vertex_fiber 0 (edge k t)).mp h.symm
  rcases (edge_mem_vertices_iff k t).mp hv with h0 | h1
  · subst t; norm_num at ht
  · subst t; norm_num at ht

theorem bandMap_ne_vertex {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1)
    (p : EdgeBand a b) : edgeBandMap k ha hb p ≠ singularVertex := by
  unfold edgeBandMap
  split_ifs
  · exact sector_ne_vertex _ _ _ (bandTime_strict ha hb p.1)
  · apply sector_ne_vertex
    rw [unitInterval.coe_symm_eq]
    have ht := bandTime_strict ha hb p.1
    constructor <;> linarith

theorem band_value_of_representative {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1)
    (p : EdgeBand a b) (y : Disk) (h : projection y = edgeBandMap k ha hb p) :
    bandComplexCoordinate k ha hb p = y.1 ∨
      bandComplexCoordinate k ha hb p = seamExchange k y.1 := by
  by_cases hp : 0 ≤ p.2.1
  · rw [edgeBandMap, ite_eq_left hp] at h
    rw [bandComplexCoordinate_primary k ha hb p hp]
    by_cases hr : heightRadius p.2 = 1
    · rw [hr, sectorPoint_one] at h ⊢
      rcases (edge_interior_fiber k (bandTime ha hb p.1)
        (bandTime_strict ha hb p.1) y).mp h.symm with hy | hy
      · left; exact congrArg Subtype.val hy.symm
      · right; rw [hy, seamExchange_mate_edge]
    · have hrlt : (heightRadius p.2 : ℝ) < 1 :=
        lt_of_le_of_ne (heightRadius p.2).2.2 (fun he ↦ hr (Subtype.ext he))
      have hy := (interior_fiber (by simpa only [sectorPoint_norm] using hrlt)).mp h.symm
      exact Or.inl (congrArg Subtype.val hy)
  · have hpneg := lt_of_not_ge hp
    rw [edgeBandMap, ite_eq_right hp] at h
    have hr : heightRadius p.2 ≠ 1 := by
      intro he
      have hz := (heightRadius_one_iff p.2).mp he
      linarith
    have hrlt : (heightRadius p.2 : ℝ) < 1 :=
      lt_of_le_of_ne (heightRadius p.2).2.2 (fun he ↦ hr (Subtype.ext he))
    have hy := (interior_fiber (by simpa only [sectorPoint_norm] using hrlt)).mp h.symm
    right
    rw [bandComplexCoordinate_mate k ha hb p hpneg, ← hy]

theorem rootVertexChart_zero : rootVertexChart singularVertex = 0 := by
  have h := rootVertexChart_apply ⟨rootSquareOrigin, rootSquareOrigin_mem⟩
  simpa only [rootChartSourceMap, rootChartTargetMap, Function.comp_apply,
    rootSquareOrigin_projection, rootSquareOrigin_coordinate] using h

theorem rootVertexChart_symm_zero : rootVertexChart.symm 0 = singularVertex := by
  rw [← rootVertexChart_zero]
  exact rootVertexChart.left_inv rootVertexChart_contains

theorem root_target_representation (w : ℂ) (hw : w ∈ rootVertexChart.target) :
    ∃ (i : Fin 8) (p : halfDiamond),
      rootVertexChart.symm w = projection (cornerDiskMap (cornerOrder i) p) ∧
      w = cornerRoot i p ∧ ‖w‖ < 1 / 2 := by
  have hx := rootVertexChart.map_target hw
  rw [rootVertexChart_source] at hx
  obtain ⟨q, hq⟩ := hx
  have hwq : w = rootChartTargetMap q := by
    rw [← rootVertexChart_apply, hq, rootVertexChart.right_inv hw]
  obtain ⟨⟨i, t⟩, ht⟩ := triangleSquareMap_surjective q.1
  refine ⟨i, triangleToDiamond t, ?_, ?_, ?_⟩
  · rw [← hq]
    change vertexSquareMap q.1 = _
    rw [← ht, vertexSquareMap_squareMap]
    rfl
  · rw [hwq]
    change vertexRootMap q.1 = _
    rw [← ht, vertexRootMap_squareMap]
    rfl
  · rw [hwq]
    change ‖vertexRootMap q.1‖ < 1 / 2
    have hn : vertexRootMap q.1 ∈ Metric.ball (0 : ℂ) (1 / 2) := q.2.2
    simpa only [Metric.mem_ball, dist_zero_right] using hn

end Topo.GenusTwo.AnalyticTransitions
