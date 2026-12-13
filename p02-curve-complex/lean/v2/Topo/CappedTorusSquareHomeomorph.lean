import Topo.CappedTorusSquareFibers

/-! The explicit circular disk / square homeomorphism. -/
noncomputable section
open Set Topology
namespace Topo.CappedTorusModel.CappedPolygon

theorem sectorSquare_surjective : Function.Surjective sectorSquare := by
  rintro ⟨x, y⟩
  have hx0 := x.2.1
  have hx1 := x.2.2
  have hy0 := y.2.1
  have hy1 := y.2.2
  by_cases hxy : x.1 ≤ y.1 <;> by_cases hsum : x.1 + y.1 ≤ 1
  · let r : unitInterval := ⟨1 - 2 * x.1, by constructor <;> linarith⟩
    by_cases hr : (r : ℝ) = 0
    · have hx : x.1 = 1 / 2 := by change 1 - 2 * x.1 = 0 at hr; linarith
      have hy : y.1 = 1 / 2 := by linarith
      refine ⟨(0, 0, 0), ?_⟩
      apply Prod.ext <;> apply Subtype.ext <;> simp [sectorSquare, squarePlot, hx, hy]
    · have hrp : 0 < (r : ℝ) := lt_of_le_of_ne r.2.1 (Ne.symm hr)
      let t : unitInterval := ⟨(1 - x.1 - y.1) / r, by
        constructor
        · exact div_nonneg (by linarith) hrp.le
        · apply (div_le_iff₀ hrp).mpr
          change 1 - x.1 - y.1 ≤ 1 * (1 - 2 * x.1)
          linarith⟩
      refine ⟨(1, r, t), ?_⟩
      apply Prod.ext <;> apply Subtype.ext <;>
        norm_num [sectorSquare, squarePlot, squareEdge, r, t]
      · ring
      · field_simp [show 1 - 2 * x.1 ≠ 0 from hr]
        ring
  · have hsum' : 1 ≤ x.1 + y.1 := le_of_lt (lt_of_not_ge hsum)
    let r : unitInterval := ⟨2 * y.1 - 1, by constructor <;> linarith⟩
    by_cases hr : (r : ℝ) = 0
    · have hy : y.1 = 1 / 2 := by change 2 * y.1 - 1 = 0 at hr; linarith
      have hx : x.1 = 1 / 2 := by linarith
      refine ⟨(0, 0, 0), ?_⟩
      apply Prod.ext <;> apply Subtype.ext <;> simp [sectorSquare, squarePlot, hx, hy]
    · have hrp : 0 < (r : ℝ) := lt_of_le_of_ne r.2.1 (Ne.symm hr)
      let t : unitInterval := ⟨(y.1 - x.1) / r, by
        constructor
        · exact div_nonneg (by linarith) hrp.le
        · apply (div_le_iff₀ hrp).mpr
          change y.1 - x.1 ≤ 1 * (2 * y.1 - 1)
          linarith⟩
      refine ⟨(0, r, t), ?_⟩
      apply Prod.ext <;> apply Subtype.ext <;>
        norm_num [sectorSquare, squarePlot, squareEdge, r, t]
      · field_simp [show 2 * y.1 - 1 ≠ 0 from hr]
        ring
      · ring
  · have hxy' : y.1 ≤ x.1 := le_of_lt (lt_of_not_ge hxy)
    let r : unitInterval := ⟨1 - 2 * y.1, by constructor <;> linarith⟩
    by_cases hr : (r : ℝ) = 0
    · have hy : y.1 = 1 / 2 := by change 1 - 2 * y.1 = 0 at hr; linarith
      have hx : x.1 = 1 / 2 := by linarith
      refine ⟨(0, 0, 0), ?_⟩
      apply Prod.ext <;> apply Subtype.ext <;> simp [sectorSquare, squarePlot, hx, hy]
    · have hrp : 0 < (r : ℝ) := lt_of_le_of_ne r.2.1 (Ne.symm hr)
      let t : unitInterval := ⟨(x.1 - y.1) / r, by
        constructor
        · exact div_nonneg (by linarith) hrp.le
        · apply (div_le_iff₀ hrp).mpr
          change x.1 - y.1 ≤ 1 * (1 - 2 * y.1)
          linarith⟩
      refine ⟨(2, r, t), ?_⟩
      apply Prod.ext <;> apply Subtype.ext <;>
        norm_num [sectorSquare, squarePlot, squareEdge, r, t]
      · field_simp [show 1 - 2 * y.1 ≠ 0 from hr]
        ring
      · ring
  · have hxy' : y.1 ≤ x.1 := le_of_lt (lt_of_not_ge hxy)
    have hsum' : 1 ≤ x.1 + y.1 := le_of_lt (lt_of_not_ge hsum)
    let r : unitInterval := ⟨2 * x.1 - 1, by constructor <;> linarith⟩
    by_cases hr : (r : ℝ) = 0
    · have hx : x.1 = 1 / 2 := by change 2 * x.1 - 1 = 0 at hr; linarith
      have hy : y.1 = 1 / 2 := by linarith
      refine ⟨(0, 0, 0), ?_⟩
      apply Prod.ext <;> apply Subtype.ext <;> simp [sectorSquare, squarePlot, hx, hy]
    · have hrp : 0 < (r : ℝ) := lt_of_le_of_ne r.2.1 (Ne.symm hr)
      let t : unitInterval := ⟨(x.1 + y.1 - 1) / r, by
        constructor
        · exact div_nonneg (by linarith) hrp.le
        · apply (div_le_iff₀ hrp).mpr
          change x.1 + y.1 - 1 ≤ 1 * (2 * x.1 - 1)
          linarith⟩
      refine ⟨(3, r, t), ?_⟩
      apply Prod.ext <;> apply Subtype.ext <;>
        norm_num [sectorSquare, squarePlot, squareEdge, r, t]
      · ring
      · field_simp [show 2 * x.1 - 1 ≠ 0 from hr]
        ring

theorem diskToSquare_surjective : Function.Surjective diskToSquare := by
  intro y
  obtain ⟨p, rfl⟩ := sectorSquare_surjective y
  exact ⟨sectorDisk p, diskToSquare_sectorDisk p⟩

def diskSquareHomeomorph : Disk ≃ₜ Square :=
  (Equiv.ofBijective diskToSquare ⟨diskToSquare_injective, diskToSquare_surjective⟩).toHomeomorphOfContinuousClosed
     diskToSquare_continuous diskToSquare_continuous.isClosedMap

end Topo.CappedTorusModel.CappedPolygon
