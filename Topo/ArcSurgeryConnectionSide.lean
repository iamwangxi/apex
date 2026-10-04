import Topo.HatcherSurgery
import Topo.PLBigonSurgeryCornerSectors

/-! Recognize the actual side of a disk at a straight boundary chart.
This uses only the frozen Jordan input and an exhibited disk patch. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery.Connection
open ClassicalInputs Topo.PLBigonSurgery

def horizontalHalf (positive : Bool) : Set GenusTwo.Disk :=
  {z | ‖z.1‖ < 1 ∧ if positive then 0 < z.1.im else z.1.im < 0}

theorem horizontalHalf_preconnected (positive : Bool) :
    IsPreconnected (horizontalHalf positive) := by
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  have he : Subtype.val '' horizontalHalf positive = Metric.ball (0 : ℂ) 1 ∩
      {z : ℂ | if positive then 0 < z.im else z.im < 0} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨mem_ball_zero_iff.mpr hw.1, hw.2⟩
    · rintro ⟨hz, hs⟩
      exact ⟨⟨z, Metric.ball_subset_closedBall hz⟩,
        ⟨mem_ball_zero_iff.mp hz, hs⟩, rfl⟩
  rw [he]
  cases positive
  · exact ((convex_ball (0 : ℂ) 1).inter (convex_halfSpace_im_lt 0)).isPreconnected
  · exact ((convex_ball (0 : ℂ) 1).inter (convex_halfSpace_im_gt 0)).isPreconnected

theorem half_constant {E : Set Space} (P : DiskPatch E)
    (F : C(GenusTwo.Disk, Space))
    (hfront : ∀ z, F z ∈ frontier E ↔ z.1.im = 0) (positive : Bool) :
    F '' horizontalHalf positive ⊆ interior E ∨ F '' horizontalHalf positive ⊆ Eᶜ := by
  have hpre := (horizontalHalf_preconnected positive).image F F.continuous.continuousOn
  have hcover : F '' horizontalHalf positive ⊆ interior E ∪ Eᶜ := by
    rintro x ⟨z, hz, rfl⟩
    have him : z.1.im ≠ 0 := by
      cases positive
      · exact ne_of_lt hz.2
      · exact ne_of_gt hz.2
    have hnfr : F z ∉ frontier E := fun h ↦ him ((hfront z).mp h)
    by_cases he : F z ∈ E
    · left
      by_contra hn
      exact hnfr (P.closed.frontier_eq ▸ (show F z ∈ E \ interior E from ⟨he, hn⟩))
    · exact Or.inr he
  exact hpre.subset_or_subset isOpen_interior P.closed.isOpen_compl
    (Set.disjoint_left.mpr (fun _ hi hn ↦ hn (interior_subset hi))) hcover

theorem halves_not_both_inside (hJ : JordanSchoenflies) {E : Set Space}
    (P : DiskPatch E) (F : C(GenusTwo.Disk, Space)) (hFi : Function.Injective F)
    (hfront : ∀ z, F z ∈ frontier E ↔ z.1.im = 0)
    (hp : F '' horizontalHalf true ⊆ interior E)
    (hn : F '' horizontalHalf false ⊆ interior E) : False := by
  have hsub : F '' SurfaceCurves.diskInterior ⊆ E := by
    rintro x ⟨z, hz, rfl⟩
    rcases lt_trichotomy z.1.im 0 with hi | hi | hi
    · exact interior_subset (hn ⟨z, ⟨hz, hi⟩, rfl⟩)
    · exact P.closed.frontier_subset ((hfront z).mpr hi)
    · exact interior_subset (hp ⟨z, ⟨hz, hi⟩, rfl⟩)
  have hopen := GenusTwoPreimages.sphere_embedded_disk_interior_open hJ F hFi
  have hx : F ⟨0, by simp⟩ ∈ interior E :=
    interior_maximal hsub hopen ⟨⟨0, by simp⟩, by change ‖(0 : ℂ)‖ < 1; simp, rfl⟩
  exact ((hfront ⟨0, by simp⟩).mpr (by simp)).2 hx

theorem exists_inside_half (hJ : JordanSchoenflies) {E : Set Space}
    (P : DiskPatch E) (F : C(GenusTwo.Disk, Space)) (hFi : Function.Injective F)
    (hfront : ∀ z, F z ∈ frontier E ↔ z.1.im = 0) :
    ∃ positive : Bool, F '' horizontalHalf positive ⊆ interior E ∧
      F '' horizontalHalf (!positive) ⊆ Eᶜ := by
  have hopen := GenusTwoPreimages.sphere_embedded_disk_interior_open hJ F hFi
  have hzero : F ⟨0, by simp⟩ ∈ F '' SurfaceCurves.diskInterior :=
    ⟨⟨0, by simp⟩, by change ‖(0 : ℂ)‖ < 1; simp, rfl⟩
  have hcl : F ⟨0, by simp⟩ ∈ closure (interior E) := by
    rw [diskPatch_regular P]
    exact P.closed.frontier_subset ((hfront ⟨0, by simp⟩).mpr (by simp))
  obtain ⟨y, ⟨z, hz, rfl⟩, hy⟩ := mem_closure_iff.mp hcl _ hopen hzero
  have him : z.1.im ≠ 0 := fun h ↦ ((hfront z).mpr h).2 hy
  have hp := half_constant P F hfront true
  have hn := half_constant P F hfront false
  rcases lt_or_gt_of_ne him with hi | hi
  · have hzH : F z ∈ F '' horizontalHalf false := ⟨z, ⟨hz, hi⟩, rfl⟩
    have hnI : F '' horizontalHalf false ⊆ interior E :=
      hn.resolve_right (fun h ↦ h hzH (interior_subset hy))
    refine ⟨false, hnI, ?_⟩
    exact hp.resolve_left (fun h ↦ halves_not_both_inside hJ P F hFi hfront h hnI)
  · have hzH : F z ∈ F '' horizontalHalf true := ⟨z, ⟨hz, hi⟩, rfl⟩
    have hpI : F '' horizontalHalf true ⊆ interior E :=
      hp.resolve_right (fun h ↦ h hzH (interior_subset hy))
    refine ⟨true, hpI, ?_⟩
    exact hn.resolve_left (fun h ↦ halves_not_both_inside hJ P F hFi hfront hpI h)

theorem boundary_chart_side (hJ : JordanSchoenflies) {E : Set Space}
    (P : DiskPatch E) (F : C(GenusTwo.Disk, Space)) (hFi : Function.Injective F)
    (hfront : ∀ z, F z ∈ frontier E ↔ z.1.im = 0) :
    ∃ positive : Bool, ∀ z : GenusTwo.Disk, ‖z.1‖ < 1 →
      (F z ∈ interior E ↔ if positive then 0 < z.1.im else z.1.im < 0) ∧
      (F z ∈ E ↔ if positive then 0 ≤ z.1.im else z.1.im ≤ 0) := by
  obtain ⟨positive, hi, ho⟩ := exists_inside_half hJ P F hFi hfront
  refine ⟨positive, ?_⟩
  intro z hz
  cases positive <;> constructor
  · constructor
    · intro h
      by_contra hn
      have hge := not_lt.mp hn
      rcases hge.eq_or_lt with he | he
      · exact ((hfront z).mpr he.symm).2 h
      · exact ho ⟨z, ⟨hz, he⟩, rfl⟩ (interior_subset h)
    · intro h
      exact hi ⟨z, ⟨hz, h⟩, rfl⟩
  · constructor
    · intro h
      by_contra hn
      exact ho ⟨z, ⟨hz, not_le.mp hn⟩, rfl⟩ h
    · intro h
      rcases h.eq_or_lt with he | he
      · exact P.closed.frontier_subset ((hfront z).mpr he)
      · exact interior_subset (hi ⟨z, ⟨hz, he⟩, rfl⟩)
  · constructor
    · intro h
      by_contra hn
      have hle := not_lt.mp hn
      rcases hle.eq_or_lt with he | he
      · exact ((hfront z).mpr he).2 h
      · exact ho ⟨z, ⟨hz, he⟩, rfl⟩ (interior_subset h)
    · intro h
      exact hi ⟨z, ⟨hz, h⟩, rfl⟩
  · constructor
    · intro h
      by_contra hn
      exact ho ⟨z, ⟨hz, not_le.mp hn⟩, rfl⟩ h
    · intro h
      rcases h.eq_or_lt with he | he
      · exact P.closed.frontier_subset ((hfront z).mpr he.symm)
      · exact interior_subset (hi ⟨z, ⟨hz, he⟩, rfl⟩)

end Topo.MarkedSphere.HatcherSurgery.Connection
