import Topo.CappedTorusRelations
import Mathlib.Algebra.Order.Floor.Ring

/-! Four radial sectors of the actual disk; these are coordinate constructions,
not surface or curve-classification premises. -/
noncomputable section
open Set Topology
namespace Topo.CappedTorusModel.CappedPolygon

theorem circle_quadrilateral_surjective (z : Circle) :
    ∃ k : Fin 4, ∃ t : unitInterval,
      Circle.exp (2 * Real.pi * ((k : ℝ) + t) / 4) = z := by
  have hsur : Circle.exp '' Icc (0 : ℝ) (2 * Real.pi) = Set.univ := by
    simpa [Circle.exp_surjective.range_eq] using
      Circle.periodic_exp.image_Icc (by positivity : 0 < 2 * Real.pi) (0 : ℝ)
  obtain ⟨a, ha, haz⟩ := (Set.ext_iff.mp hsur z).mpr (Set.mem_univ z)
  let q : ℝ := 4 * a / (2 * Real.pi)
  have hq : 0 ≤ q ∧ q ≤ 4 := by
    dsimp [q]
    constructor
    · exact div_nonneg (mul_nonneg (by norm_num) ha.1) (by positivity)
    · apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
      nlinarith [ha.2]
  by_cases hq8 : q = 4
  · refine ⟨3, 1, ?_⟩
    have ha8 : a = 2 * Real.pi := by
      change 4 * a / (2 * Real.pi) = 4 at hq8
      have := (div_eq_iff (by positivity : 2 * Real.pi ≠ 0)).mp hq8
      linarith
    change Circle.exp (2 * Real.pi * (3 + 1) / 4) = z
    rw [show 2 * Real.pi * (3 + 1) / 4 = 2 * Real.pi by ring]
    exact ha8 ▸ haz
  · have hq8' : q < 4 := lt_of_le_of_ne hq.2 hq8
    have hfloor0 : 0 ≤ ⌊q⌋ := Int.floor_nonneg.mpr hq.1
    have hfloor8 : ⌊q⌋ < 4 := Int.floor_lt.mpr (by exact_mod_cast hq8')
    let k : Fin 4 := ⟨⌊q⌋.toNat, by omega⟩
    have hk : (k : ℝ) = (⌊q⌋ : ℝ) := by
      dsimp [k]
      exact_mod_cast (Int.toNat_of_nonneg hfloor0)
    let t : unitInterval := ⟨q - k, by
      rw [hk]
      exact ⟨sub_nonneg.mpr (Int.floor_le q), by linarith [Int.lt_floor_add_one q]⟩⟩
    refine ⟨k, t, ?_⟩
    have he : 2 * Real.pi * ((k : ℝ) + t) / 4 = a := by
      dsimp [t, q]
      field_simp
      ring
    rw [he]
    exact haz

def sectorPoint (k : Fin 4) (r t : unitInterval) : Disk :=
  ⟨(r : ℂ) * (edge k t).1, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul]
    have he : ‖(edge k t).1‖ = 1 := edge_norm k t
    simpa [he, Complex.norm_real, abs_of_nonneg r.2.1] using r.2.2⟩

theorem sectorPoint_norm (k : Fin 4) (r t : unitInterval) :
    ‖(sectorPoint k r t).1‖ = r := by
  change ‖(r : ℂ) * (edge k t).1‖ = r
  rw [norm_mul, show ‖(edge k t).1‖ = 1 from edge_norm k t]
  simp [Complex.norm_real, abs_of_nonneg r.2.1]

theorem sectorPoint_continuous (k : Fin 4) :
    Continuous (fun p : unitInterval × unitInterval ↦ sectorPoint k p.1 p.2) := by
  unfold sectorPoint
  exact ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_subtype_val.comp ((edge_continuous k).comp continuous_snd))).subtype_mk _

@[simp] theorem sectorPoint_zero (k : Fin 4) (t : unitInterval) :
    (sectorPoint k 0 t).1 = 0 := by simp [sectorPoint]

@[simp] theorem sectorPoint_one (k : Fin 4) (t : unitInterval) :
    sectorPoint k 1 t = edge k t := by
  apply Subtype.ext
  simp [sectorPoint]

theorem sectorPoint_eq {k l : Fin 4} {r s t u : unitInterval}
    (hr : (0 : ℝ) < r) (h : sectorPoint k r t = sectorPoint l s u) :
    r = s ∧ edge k t = edge l u := by
  have hrs : r = s := Subtype.ext (by
    have hn := congrArg (fun z : Disk ↦ ‖z.1‖) h
    simpa only [sectorPoint_norm] using hn)
  subst s
  refine ⟨rfl, Subtype.ext ?_⟩
  have he := congrArg (fun z : Disk ↦ z.1) h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hr)) he

theorem edge_injective (k : Fin 4) : Function.Injective (edge k) := by
  intro t s h
  rcases edge_eq_coordinates h with he | he | he
  · exact Subtype.ext (by linarith)
  · exfalso
    linarith [he.1, he.2, t.2.1, t.2.2, s.2.1, s.2.2]
  · exfalso
    linarith [he.1, he.2, t.2.1, t.2.2, s.2.1, s.2.2]

theorem disk_eq_sectors : (Set.univ : Set Disk) =
    ⋃ k : Fin 4, Set.range (fun p : unitInterval × unitInterval ↦ sectorPoint k p.1 p.2) := by
  apply Set.Subset.antisymm
  · intro x _
    by_cases hx : x.1 = 0
    · exact Set.mem_iUnion.mpr ⟨0, (0, 0), Subtype.ext (by simpa using hx.symm)⟩
    · have hn : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      let r : unitInterval := ⟨‖x.1‖, norm_nonneg _, by
        simpa only [Metric.mem_closedBall, dist_zero_right] using x.2⟩
      let z : Circle := ⟨x.1 / (‖x.1‖ : ℂ), by
        change x.1 / (‖x.1‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
        rw [Metric.mem_sphere, dist_zero_right, norm_div]
        simp [Complex.norm_real, hn]⟩
      obtain ⟨k, t, ht⟩ := circle_quadrilateral_surjective z
      refine Set.mem_iUnion.mpr ⟨k, (r, t), Subtype.ext ?_⟩
      change (‖x.1‖ : ℂ) * (Circle.exp _ : ℂ) = x.1
      rw [ht]
      change (‖x.1‖ : ℂ) * (x.1 / (‖x.1‖ : ℂ)) = x.1
      field_simp [Complex.ofReal_ne_zero.mpr hn]
  · exact Set.subset_univ _


end Topo.CappedTorusModel.CappedPolygon
