import Topo.PLBigonSurgeryChooseCharts

/-!
# An embedded closed disk is a disk patch

An injective continuous map `f` from the closed unit disk to the sphere has a closed disk patch as
its range, with interior `f '' (open disk)` and frontier `f '' (circle)`.  Only the frozen
Jordan--Schoenflies input is used (via openness of embedded disk interiors).
-/

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

theorem diskPatch_of_embedding (hJ : JordanSchoenflies) (f : C(GenusTwo.Disk, Space))
    (hf : Function.Injective f) :
    Nonempty (DiskPatch (Set.range f)) ∧
      interior (Set.range f) = f '' SurfaceCurves.diskInterior ∧
      frontier (Set.range f) = f '' GenusTwo.diskBoundary := by
  have hc : Function.Injective (f ∘ GenusTwo.boundaryPoint) :=
    hf.comp GenusTwoPreimages.disk_boundaryPoint_injective
  have hZ : Set.range (f ∘ GenusTwo.boundaryPoint) = f '' GenusTwo.diskBoundary := by
    rw [Set.range_comp, GenusTwoPreimages.disk_boundaryPoint_range]
  have hJS := hJ ⟨f ∘ GenusTwo.boundaryPoint,
    f.continuous.comp GenusTwoPreimages.disk_boundaryPoint_continuous⟩ hc
  rw [ContinuousMap.coe_mk, hZ] at hJS
  obtain ⟨J⟩ := hJS
  have hU : IsOpen (f '' SurfaceCurves.diskInterior) :=
    GenusTwoPreimages.sphere_embedded_disk_interior_open hJ f hf
  have hconn : IsConnected (f '' SurfaceCurves.diskInterior) :=
    ⟨⟨f ⟨0, by simp⟩, ⟨0, by simp⟩, ⟨by
      change ‖(0 : ℂ)‖ < 1
      simp, rfl⟩⟩,
      GenusTwoPreimages.diskInterior_preconnected.image f f.continuous.continuousOn⟩
  have hemb := f.continuous.isClosedEmbedding hf
  have hcl : closure (f '' SurfaceCurves.diskInterior) = Set.range f := by
    rw [hemb.closure_image_eq, GenusTwoPreimages.diskInterior_dense, Set.image_univ]
  have hfr : frontier (f '' SurfaceCurves.diskInterior) = f '' GenusTwo.diskBoundary := by
    rw [frontier, hU.interior_eq, hcl, ← Set.image_univ, ← Set.image_sdiff hf]
    congr 1
    ext z
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, SurfaceCurves.diskInterior,
      Set.mem_ofPred_eq, GenusTwo.diskBoundary, not_lt]
    constructor
    · intro h
      have hz : ‖z.1‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
      exact le_antisymm hz h
    · intro h
      exact h.ge
  obtain ⟨b, hb⟩ := J.region_eq_side hU hconn hfr
  have hcl' : closure (J.side b) = Set.range f := by
    rw [← hb]
    exact hcl
  refine ⟨⟨hcl' ▸ J.diskPatch b⟩, ?_, ?_⟩
  · have h := J.interior_closure_side b
    rw [hcl'] at h
    rw [h, ← hb]
  · have h := J.frontier_closure_side b
    rw [hcl'] at h
    rw [h, ← hZ]

end Topo.PLBigonSurgery
