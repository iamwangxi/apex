import Topo.PolygonInteriorChart
import Mathlib.Algebra.Order.Floor.Ring

/-! The eight closed arcs cover exactly the disk boundary. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwo

theorem circle_octagon_surjective (z : Circle) :
    ∃ k : Fin 8, ∃ t : unitInterval,
      Circle.exp (2 * Real.pi * ((k : ℝ) + t) / 8) = z := by
  have hsur : Circle.exp '' Icc (0 : ℝ) (2 * Real.pi) = Set.univ := by
    simpa [Circle.exp_surjective.range_eq] using
      Circle.periodic_exp.image_Icc (by positivity : 0 < 2 * Real.pi) (0 : ℝ)
  obtain ⟨a, ha, haz⟩ := (Set.ext_iff.mp hsur z).mpr (Set.mem_univ z)
  let q : ℝ := 8 * a / (2 * Real.pi)
  have hq : 0 ≤ q ∧ q ≤ 8 := by
    dsimp [q]
    constructor
    · exact div_nonneg (mul_nonneg (by norm_num) ha.1) (by positivity)
    · apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
      nlinarith [ha.2]
  by_cases hq8 : q = 8
  · refine ⟨7, 1, ?_⟩
    have ha8 : a = 2 * Real.pi := by
      change 8 * a / (2 * Real.pi) = 8 at hq8
      have := (div_eq_iff (by positivity : 2 * Real.pi ≠ 0)).mp hq8
      linarith
    change Circle.exp (2 * Real.pi * (7 + 1) / 8) = z
    rw [show 2 * Real.pi * (7 + 1) / 8 = 2 * Real.pi by ring]
    exact ha8 ▸ haz
  · have hq8' : q < 8 := lt_of_le_of_ne hq.2 hq8
    have hfloor0 : 0 ≤ ⌊q⌋ := Int.floor_nonneg.mpr hq.1
    have hfloor8 : ⌊q⌋ < 8 := Int.floor_lt.mpr (by exact_mod_cast hq8')
    let k : Fin 8 := ⟨⌊q⌋.toNat, by omega⟩
    have hk : (k : ℝ) = (⌊q⌋ : ℝ) := by
      dsimp [k]
      exact_mod_cast (Int.toNat_of_nonneg hfloor0)
    let t : unitInterval := ⟨q - k, by
      rw [hk]
      exact ⟨sub_nonneg.mpr (Int.floor_le q), by linarith [Int.lt_floor_add_one q]⟩⟩
    refine ⟨k, t, ?_⟩
    have he : 2 * Real.pi * ((k : ℝ) + t) / 8 = a := by
      dsimp [t, q]
      field_simp
      ring
    rw [he]
    exact haz

theorem boundary_eq_edges : diskBoundary = ⋃ k : Fin 8, Set.range (edge k) := by
  ext x
  constructor
  · intro hx
    change ‖x.1‖ = 1 at hx
    let z : Circle := ⟨x.1, by
      change x.1 ∈ Metric.sphere (0 : ℂ) 1
      simpa only [Metric.mem_sphere, dist_zero_right] using hx⟩
    obtain ⟨k, t, ht⟩ := circle_octagon_surjective z
    exact Set.mem_iUnion.mpr ⟨k, t, Subtype.ext (congrArg (fun z : Circle ↦ (z : ℂ)) ht)⟩
  · intro hx
    obtain ⟨k, t, rfl⟩ := Set.mem_iUnion.mp hx
    exact edge_on_boundary k t

theorem vertex_injective : Function.Injective vertex := by
  intro k l h
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hk7 : (k : ℝ) ≤ 7 := by exact_mod_cast (show k.val ≤ 7 by omega)
  have hl7 : (l : ℝ) ≤ 7 := by exact_mod_cast (show l.val ≤ 7 by omega)
  rcases edge_eq_coordinates h with he | he | he
  · apply Fin.ext
    exact_mod_cast (show (k : ℝ) = (l : ℝ) by simpa using he)
  · exfalso
    norm_num at he
    linarith [he.2]
  · exfalso
    norm_num at he
    linarith [he.1]

end Topo.GenusTwo
