import Topo.PolygonHausdorff
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! An actual complex chart on the image of the open disk. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwo

abbrev InteriorDisk := Metric.ball (0 : ℂ) 1

instance interiorDiskNonempty : Nonempty InteriorDisk := ⟨⟨0, by simp⟩⟩

theorem interior_norm (x : InteriorDisk) : ‖x.1‖ < 1 := by
  simpa only [Metric.mem_ball, dist_zero_right] using x.2

def interiorInclusion (x : InteriorDisk) : Disk := ⟨x.1, by
  simpa only [Metric.mem_closedBall, dist_zero_right] using (interior_norm x).le⟩

def interiorMap : InteriorDisk → Space := projection ∘ interiorInclusion

theorem interiorMap_continuous : Continuous interiorMap := by
  exact projection_continuous.comp (continuous_subtype_val.subtype_mk _)

theorem interiorMap_injective : Function.Injective interiorMap := by
  intro x y h
  have he := (interior_fiber (interior_norm x)).mp h
  exact Subtype.ext (congrArg (fun z : Disk ↦ z.1) he)

theorem interiorMap_isOpenMap : IsOpenMap interiorMap := by
  intro A hA
  apply isQuotientMap_quotient_mk'.isCoinducing.isOpen_preimage.mp
  change IsOpen (projection ⁻¹' (interiorMap '' A))
  have he : projection ⁻¹' (interiorMap '' A) =
      (Subtype.val : Disk → ℂ) ⁻¹' ((Subtype.val : InteriorDisk → ℂ) '' A) := by
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      have he := (interior_fiber (interior_norm x)).mp hxy
      exact ⟨x, hx, congrArg (fun z : Disk ↦ z.1) he⟩
    · rintro ⟨x, hx, hxy⟩
      refine ⟨x, hx, ?_⟩
      have he : interiorInclusion x = y := Subtype.ext hxy
      exact congrArg projection he
  rw [he]
  exact (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap A hA).preimage
    continuous_subtype_val

theorem interiorMap_isOpenEmbedding : IsOpenEmbedding interiorMap :=
  isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨interiorMap_continuous, interiorMap_injective, interiorMap_isOpenMap⟩

def interiorChart : OpenPartialHomeomorph Space ℂ :=
  (interiorMap_isOpenEmbedding.toOpenPartialHomeomorph interiorMap).symm.trans
    (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
      (Subtype.val : InteriorDisk → ℂ))

theorem interiorChart_source : interiorChart.source = Set.range interiorMap := by
  simp [interiorChart]

theorem interiorChart_contains (x : InteriorDisk) : interiorMap x ∈ interiorChart.source := by
  rw [interiorChart_source]
  exact ⟨x, rfl⟩

theorem interiorChart_apply (x : InteriorDisk) : interiorChart (interiorMap x) = x.1 := by
  simp [interiorChart, OpenPartialHomeomorph.trans_apply,
    IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

end Topo.GenusTwo
