import Topo.ArcSurgeryHalfWindowScale

/-! Actual sphere half-window patches, with their interior and boundary. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery.HalfWindow
open ClassicalInputs Topo.PLBigonSurgery

def halfChart (F : C(GenusTwo.Disk, Space)) (positive : Bool) :
    C(GenusTwo.Disk, Space) := F.comp (halfEmbedding positive)

def chartHalfDisk (F : C(GenusTwo.Disk, Space)) (positive : Bool) : Set Space :=
  Set.range (halfChart F positive)

theorem halfChart_injective {F : C(GenusTwo.Disk, Space)} (hFi : Function.Injective F)
    (positive : Bool) : Function.Injective (halfChart F positive) :=
  hFi.comp (halfEmbedding_injective positive)

theorem chartHalfDisk_carrier (F : C(GenusTwo.Disk, Space)) (positive : Bool) :
    chartHalfDisk F positive = F '' closedHalf positive := by
  rw [chartHalfDisk, halfChart, ContinuousMap.coe_comp, Set.range_comp, halfEmbedding_range]

theorem chartHalfDisk_closed {F : C(GenusTwo.Disk, Space)} (hFi : Function.Injective F)
    (positive : Bool) : IsClosed (chartHalfDisk F positive) :=
  ((halfChart F positive).continuous.isClosedEmbedding (halfChart_injective hFi positive)).isClosed_range

theorem chartHalfDisk_patch (hJ : JordanSchoenflies) {F : C(GenusTwo.Disk, Space)}
    (hFi : Function.Injective F) (positive : Bool) : Nonempty (DiskPatch (chartHalfDisk F positive)) :=
  (diskPatch_of_embedding hJ (halfChart F positive) (halfChart_injective hFi positive)).1

theorem chartHalfDisk_inside (hJ : JordanSchoenflies) {F : C(GenusTwo.Disk, Space)}
    (hFi : Function.Injective F) (positive : Bool) :
    interior (chartHalfDisk F positive) = F '' openHalf positive := by
  have hi := (diskPatch_of_embedding hJ (halfChart F positive)
    (halfChart_injective hFi positive)).2.1
  rw [halfChart, ContinuousMap.coe_comp, Set.image_comp, halfEmbedding_inside_image] at hi
  exact hi

def rimHalf (positive : Bool) : Set GenusTwo.Disk :=
  {z | ‖z.1‖ ≤ 1 / 2 ∧ 0 ≤ height positive z.1 ∧
    (‖z.1‖ = 1 / 2 ∨ height positive z.1 = 0)}

theorem half_sdiff_inside (positive : Bool) : closedHalf positive \ openHalf positive =
    rimHalf positive := by
  ext z
  constructor
  · rintro ⟨hz, hn⟩
    refine ⟨hz.1, hz.2, ?_⟩
    by_cases he : ‖z.1‖ = 1 / 2
    · exact Or.inl he
    · right
      have hlt : ‖z.1‖ < 1 / 2 := lt_of_le_of_ne hz.1 he
      have hle : height positive z.1 ≤ 0 := not_lt.mp (fun h ↦ hn ⟨hlt, h⟩)
      exact le_antisymm hle hz.2
  · rintro ⟨hn, hh, he⟩
    refine ⟨⟨hn, hh⟩, ?_⟩
    intro hi
    rcases he with he | he
    · exact hi.1.ne he
    · exact hi.2.ne' he

theorem chartHalfDisk_frontier (hJ : JordanSchoenflies) {F : C(GenusTwo.Disk, Space)}
    (hFi : Function.Injective F) (positive : Bool) :
    frontier (chartHalfDisk F positive) = F '' rimHalf positive := by
  rw [(chartHalfDisk_closed hFi positive).frontier_eq, chartHalfDisk_inside hJ hFi,
    chartHalfDisk_carrier, ← Set.image_sdiff hFi, half_sdiff_inside]

theorem chartHalfDisk_center_frontier (hJ : JordanSchoenflies) {F : C(GenusTwo.Disk, Space)}
    (hFi : Function.Injective F) (positive : Bool) :
    F ⟨0, by simp⟩ ∈ frontier (chartHalfDisk F positive) := by
  rw [chartHalfDisk_frontier hJ hFi]
  refine Set.mem_image_of_mem F ?_
  cases positive <;> norm_num [rimHalf, height]

theorem chartHalfDisk_no_marks {F : C(GenusTwo.Disk, Space)} (positive : Bool)
    (hFm : Disjoint (Set.range F) marks) : Disjoint (chartHalfDisk F positive) marks :=
  hFm.mono_left (by rintro x ⟨z, rfl⟩; exact Set.mem_range_self _)

theorem chartHalfDisk_subset_side {E : Set Space} (P : DiskPatch E)
    (F : C(GenusTwo.Disk, Space)) (positive : Bool)
    (hfront : ∀ z, F z ∈ frontier E ↔ z.1.im = 0)
    (hi : F '' Connection.horizontalHalf positive ⊆ interior E) :
    chartHalfDisk F positive ⊆ E := by
  rw [chartHalfDisk_carrier]
  rintro x ⟨z, hz, rfl⟩
  change ‖z.1‖ ≤ 1 / 2 ∧ 0 ≤ height positive z.1 at hz
  by_cases he : z.1.im = 0
  · exact P.closed.frontier_subset ((hfront z).mpr he)
  · apply interior_subset
    apply hi
    refine ⟨z, ⟨hz.1.trans_lt (by norm_num), ?_⟩, rfl⟩
    cases positive <;> simp only [height, Bool.false_eq_true, ite_false, ite_true] at hz ⊢
    · exact lt_of_le_of_ne (by linarith [hz.2]) he
    · exact lt_of_le_of_ne hz.2 (Ne.symm he)

theorem small_round_image_open (hJ : JordanSchoenflies) {F : C(GenusTwo.Disk, Space)}
    (hFi : Function.Injective F) : IsOpen (F '' {z : GenusTwo.Disk | ‖z.1‖ < 1 / 2}) := by
  let B := {z : GenusTwo.Disk | ‖z.1‖ < 1 / 2}
  have hB : IsOpen B := isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
  obtain ⟨V, hV, he⟩ := (F.continuous.isClosedEmbedding hFi).isInducing.image_eq_isOpen_inter_range hB
  have hI := GenusTwoPreimages.sphere_embedded_disk_interior_open hJ F hFi
  have hEq : V ∩ (F '' SurfaceCurves.diskInterior) = F '' B := by
    apply Set.Subset.antisymm
    · rintro x ⟨hxV, z, hz, hzx⟩
      rw [he]
      exact ⟨hxV, ⟨z, hzx⟩⟩
    · intro x hx
      refine ⟨(he ▸ hx).1, ?_⟩
      obtain ⟨z, hz, rfl⟩ := hx
      change ‖z.1‖ < 1 / 2 at hz
      exact ⟨z, (show ‖z.1‖ < 1 from hz.trans (by norm_num)), rfl⟩
  exact hEq ▸ hV.inter hI

theorem chartHalfDisk_relative_neighborhood (hJ : JordanSchoenflies) {E : Set Space}
    (P : DiskPatch E) {F : C(GenusTwo.Disk, Space)} (hFi : Function.Injective F)
    (hfront : ∀ z, F z ∈ frontier E ↔ z.1.im = 0) :
    ∃ positive : Bool, ∃ U : Set Space, IsOpen U ∧ F ⟨0, by simp⟩ ∈ U ∧
      U ∩ E ⊆ chartHalfDisk F positive ∧
      U ∩ interior E ⊆ interior (chartHalfDisk F positive) ∧
      chartHalfDisk F positive ⊆ E := by
  obtain ⟨positive, hs⟩ := Connection.boundary_chart_side hJ P F hFi hfront
  let U := F '' {z : GenusTwo.Disk | ‖z.1‖ < 1 / 2}
  refine ⟨positive, U, small_round_image_open hJ hFi,
    ⟨⟨0, by simp⟩, by simp, rfl⟩, ?_, ?_, ?_⟩
  · rintro x ⟨⟨z, hz, rfl⟩, hxE⟩
    rw [chartHalfDisk_carrier]
    refine ⟨z, ⟨hz.le, ?_⟩, rfl⟩
    have hh := (hs z (hz.trans (by norm_num))).2.mp hxE
    cases positive <;> simp only [height, Bool.false_eq_true, ite_false, ite_true] at hh ⊢
    · linarith
    · exact hh
  · rintro x ⟨⟨z, hz, rfl⟩, hxE⟩
    rw [chartHalfDisk_inside hJ hFi]
    refine ⟨z, ⟨hz, ?_⟩, rfl⟩
    have hh := (hs z (hz.trans (by norm_num))).1.mp hxE
    cases positive <;> simp only [height, Bool.false_eq_true, ite_false, ite_true] at hh ⊢
    · linarith
    · exact hh
  · rw [chartHalfDisk_carrier]
    rintro x ⟨z, hz, rfl⟩
    change ‖z.1‖ ≤ 1 / 2 ∧ 0 ≤ height positive z.1 at hz
    apply (hs z (hz.1.trans_lt (by norm_num))).2.mpr
    cases positive <;> simp only [height, Bool.false_eq_true, ite_false, ite_true] at hz ⊢
    · linarith [hz.2]
    · exact hz.2

end Topo.MarkedSphere.HatcherSurgery.HalfWindow
