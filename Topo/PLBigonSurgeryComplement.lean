import Topo.PLBigonSurgeryCornerDisc
import Topo.JordanRegionDisk

/-!
# The complement of a disk patch is a disk patch

Jordan--Schoenflies (the first frozen input) applied to the boundary circle of an
actual closed disk patch `D` shows that `(interior D)ᶜ` is again a closed disk, with the same
frontier.  This is the first step of any collar construction around the empty bigon.
-/

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

/-- The interior of a disk patch, in the standard disk coordinates, is the image of the
open unit disk. -/
theorem diskPatch_interior_eq {D : Set Space} (P : DiskPatch D) :
    (DiskArc.Patch.patchCoordinates P).map '' SurfaceCurves.diskInterior = interior D := by
  let q := DiskArc.Patch.patchCoordinates P
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (q.inside z).mpr hz
  · intro hx
    let z := q.equiv.symm ⟨x, interior_subset hx⟩
    refine ⟨z, ?_, ?_⟩
    · apply (q.inside z).mp
      simpa only [z, Homeomorph.apply_symm_apply] using hx
    · change (q.equiv (q.equiv.symm ⟨x, interior_subset hx⟩)).1 = x
      simp

theorem diskPatch_frontier_eq {D : Set Space} (P : DiskPatch D) :
    (DiskArc.Patch.patchCoordinates P).map '' GenusTwo.diskBoundary = frontier D := by
  let q := DiskArc.Patch.patchCoordinates P
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (q.boundary z).mpr hz
  · intro hx
    have hxD : x ∈ D := P.closed.frontier_subset hx
    let z := q.equiv.symm ⟨x, hxD⟩
    refine ⟨z, ?_, ?_⟩
    · apply (q.boundary z).mp
      simpa only [z, Homeomorph.apply_symm_apply] using hx
    · change (q.equiv (q.equiv.symm ⟨x, hxD⟩)).1 = x
      simp

theorem diskPatch_isConnected_interior {D : Set Space} (P : DiskPatch D) :
    IsConnected (interior D) := by
  rw [← diskPatch_interior_eq P]
  refine ⟨⟨_, Set.mem_image_of_mem _ (show (⟨0, by simp⟩ : GenusTwo.Disk) ∈
      SurfaceCurves.diskInterior from by
    change ‖(0 : ℂ)‖ < 1
    simp)⟩, ?_⟩
  exact GenusTwoPreimages.diskInterior_preconnected.image _
    (DiskArc.Patch.patchCoordinates P).map.continuous.continuousOn

theorem diskPatch_frontier_interior {D : Set Space} (P : DiskPatch D) :
    frontier (interior D) = frontier D := by
  have hr : closure (interior D) = D := by
    -- proved in PLBigonSurgeryBoundaryCrossing; recomputed here through the same coordinates
    rw [← diskPatch_interior_eq P,
      ((DiskArc.Patch.patchCoordinates P).map.continuous.isClosedEmbedding
        (DiskArc.Patch.patchCoordinates P).injective).closure_image_eq,
      GenusTwoPreimages.diskInterior_dense, Set.image_univ]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ((DiskArc.Patch.patchCoordinates P).equiv z).2
    · intro hx
      exact ⟨(DiskArc.Patch.patchCoordinates P).equiv.symm ⟨x, hx⟩, by
        simp [DiskArc.Patch.Coordinates.map]⟩
  rw [frontier, interior_interior, hr, P.closed.frontier_eq]

/-- Jordan--Schoenflies for the boundary circle of a disk patch. -/
theorem diskPatch_jordanSides (hJ : JordanSchoenflies) {D : Set Space} (P : DiskPatch D) :
    Nonempty (JordanSides (frontier D)) := by
  have hfr := diskPatch_frontier_eq P
  have h := hJ ⟨(DiskArc.Patch.patchCoordinates P).map ∘ GenusTwo.boundaryPoint,
    (DiskArc.Patch.patchCoordinates P).map.continuous.comp
      GenusTwoPreimages.disk_boundaryPoint_continuous⟩
    ((DiskArc.Patch.patchCoordinates P).injective.comp
      GenusTwoPreimages.disk_boundaryPoint_injective)
  rw [ContinuousMap.coe_mk, Set.range_comp, GenusTwoPreimages.disk_boundaryPoint_range,
    hfr] at h
  exact h

/-- The closure of the exterior of a closed disk patch is again a closed disk patch, with
the same frontier.  Uses the frozen Jordan--Schoenflies input. -/
theorem exists_complement_patch (hJ : JordanSchoenflies) {D : Set Space} (P : DiskPatch D) :
    ∃ E : Set Space, Nonempty (DiskPatch E) ∧ E = (interior D)ᶜ ∧
      interior E = Dᶜ ∧ frontier E = frontier D := by
  obtain ⟨J⟩ := diskPatch_jordanSides hJ P
  obtain ⟨b, hb⟩ := J.region_eq_side isOpen_interior (diskPatch_isConnected_interior P)
    (diskPatch_frontier_interior P)
  have hside : J.side (!b) = Dᶜ := by
    have hcover := J.cover
    have hdis := J.side_disjoint_other b
    apply Set.Subset.antisymm
    · intro x hx hxD
      have hxZ : x ∉ frontier D := fun h ↦
        J.side_subset_complement (!b) hx h
      have hxi : x ∈ interior D := by
        by_contra hni
        exact hxZ (by rw [P.closed.frontier_eq]; exact ⟨hxD, hni⟩)
      rw [hb] at hxi
      exact Set.disjoint_left.mp hdis hxi hx
    · intro x hx
      have hxZ : x ∈ (frontier D)ᶜ := fun h ↦ hx (P.closed.frontier_subset h)
      rw [← hcover] at hxZ
      have hxi : x ∉ J.side b := by
        rw [← hb]
        exact fun h ↦ hx (interior_subset h)
      cases b
      · rcases hxZ with h | h
        · exact absurd h hxi
        · exact h
      · rcases hxZ with h | h
        · exact h
        · exact absurd h hxi
  refine ⟨closure (J.side (!b)), ⟨J.diskPatch (!b)⟩, ?_, ?_, J.frontier_closure_side (!b)⟩
  · rw [closure_eq_self_union_frontier, J.boundary, hside]
    ext x
    constructor
    · rintro (hx | hx)
      · exact fun h ↦ hx (interior_subset h)
      · exact fun h ↦ (P.closed.frontier_eq ▸ hx).2 h
    · intro hx
      by_cases hxD : x ∈ D
      · right
        rw [P.closed.frontier_eq]
        exact ⟨hxD, hx⟩
      · left
        exact hxD
  · rw [J.interior_closure_side, hside]

end Topo.PLBigonSurgery
