import Topo.BranchedArcLiftDiskSurjectivity

/-! Schoenflies plus the no-retraction obstruction identifies the interior
of an embedded disk in the sphere as one of its Jordan regions. -/
noncomputable section
open Set Topology Metric

namespace Topo.GenusTwoPreimages

/-- Isometric identification of the complex and real two-dimensional disks. -/
def diskRealHomeo : GenusTwo.Disk ≃ₜ MarkedSphere.ClosedDisc :=
  (Complex.orthonormalBasisOneI.repr.toHomeomorph.image (closedBall (0 : ℂ) 1)).trans
    (Homeomorph.setCongr (by simp))

private theorem diskReal_norm (x : GenusTwo.Disk) :
    ‖(diskRealHomeo x : ClassicalInputs.Plane)‖ = ‖(x : ℂ)‖ :=
  Complex.orthonormalBasisOneI.repr.norm_map _

private theorem diskReal_boundary : diskRealHomeo '' GenusTwo.diskBoundary = ClassicalInputs.discBoundary := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (diskReal_norm x).trans hx
  · intro hy
    refine ⟨diskRealHomeo.symm y, ?_, Homeomorph.apply_symm_apply _ _⟩
    have h := diskReal_norm (diskRealHomeo.symm y)
    rw [Homeomorph.apply_symm_apply] at h
    exact h.symm.trans hy

private theorem diskReal_inside : diskRealHomeo '' SurfaceCurves.diskInterior = ClassicalInputs.discInside := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ‖(diskRealHomeo x : ClassicalInputs.Plane)‖ < 1
    rwa [diskReal_norm]
  · intro hy
    refine ⟨diskRealHomeo.symm y, ?_, Homeomorph.apply_symm_apply _ _⟩
    have h := diskReal_norm (diskRealHomeo.symm y)
    rw [Homeomorph.apply_symm_apply] at h
    change ‖(diskRealHomeo.symm y : ℂ)‖ < 1
    rwa [← h]

def sphereSideChart {Z : Set MarkedSphere.Space} (J : ClassicalInputs.JordanSides Z) (b : Bool) :
    GenusTwo.Disk ≃ₜ closure (J.side b) := diskRealHomeo.trans (J.closedSide b)

private theorem sphereSide_boundary {Z : Set MarkedSphere.Space} (J : ClassicalInputs.JordanSides Z) (b : Bool) :
    Subtype.val '' (sphereSideChart J b '' GenusTwo.diskBoundary) = Z := by
  change Subtype.val '' ((J.closedSide b ∘ diskRealHomeo) '' GenusTwo.diskBoundary) = Z
  calc Subtype.val '' ((J.closedSide b ∘ diskRealHomeo) '' GenusTwo.diskBoundary) =
        Subtype.val '' (J.closedSide b '' (diskRealHomeo '' GenusTwo.diskBoundary)) := by
          congr 1
          exact (Set.image_image (J.closedSide b) diskRealHomeo _).symm
       _ = Z := by rw [diskReal_boundary]; exact J.circle b

private theorem sphereSide_inside {Z : Set MarkedSphere.Space} (J : ClassicalInputs.JordanSides Z) (b : Bool) :
    Subtype.val '' (sphereSideChart J b '' SurfaceCurves.diskInterior) = J.side b := by
  change Subtype.val '' ((J.closedSide b ∘ diskRealHomeo) '' SurfaceCurves.diskInterior) = J.side b
  calc Subtype.val '' ((J.closedSide b ∘ diskRealHomeo) '' SurfaceCurves.diskInterior) =
        Subtype.val '' (J.closedSide b '' (diskRealHomeo '' SurfaceCurves.diskInterior)) := by
          congr 1
          exact (Set.image_image (J.closedSide b) diskRealHomeo _).symm
       _ = J.side b := by rw [diskReal_inside]; exact J.inside b

/-- A genuine two-dimensional consequence of the frozen sphere Schoenflies
input. No disk-openness or invariance-of-domain proposition is assumed. -/
theorem sphere_embedded_disk_interior_open (hJ : GenusTwoSphereClassical.Jordan)
    (f : C(GenusTwo.Disk, MarkedSphere.Space)) (hi : Function.Injective f) :
    IsOpen (f '' SurfaceCurves.diskInterior) := by
  let Z : Set MarkedSphere.Space := f '' GenusTwo.diskBoundary
  have hJS : Nonempty (ClassicalInputs.JordanSides Z) := by
    simpa only [ContinuousMap.coe_mk, Set.range_comp, disk_boundaryPoint_range, Z] using
      hJ ⟨f ∘ GenusTwo.boundaryPoint, f.continuous.comp disk_boundaryPoint_continuous⟩
        (hi.comp disk_boundaryPoint_injective)
  obtain ⟨J⟩ := hJS
  have hav : f '' SurfaceCurves.diskInterior ⊆ Zᶜ := by
    rintro p ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have hxy := hi he
    have hxB : x ∈ GenusTwo.diskBoundary := hxy ▸ hy
    exact hx.ne hxB
  have hu : f '' SurfaceCurves.diskInterior ⊆ J.side false ∪ J.side true := by
    rw [J.cover]
    exact hav
  have hpc := diskInterior_preconnected.image f f.continuous.continuousOn
  have hex : ∃ b, f '' SurfaceCurves.diskInterior ⊆ J.side b := by
    rcases hpc.subset_or_subset (J.open_side false) (J.open_side true) J.disjoint hu with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨b, hsub⟩ := hex
  have hfull : ∀ x, f x ∈ closure (J.side b) := by
    intro x
    have hx : f x ∈ closure (f '' SurfaceCurves.diskInterior) := by
      rw [(f.continuous.isClosedEmbedding hi).closure_image_eq, diskInterior_dense]
      exact ⟨x, mem_univ _, rfl⟩
    exact closure_mono hsub hx
  let e := sphereSideChart J b
  let g : C(GenusTwo.Disk, GenusTwo.Disk) :=
    ⟨fun x ↦ e.symm ⟨f x, hfull x⟩,
      e.symm.continuous.comp (f.continuous.subtype_mk hfull)⟩
  have hgi : Function.Injective g := by
    intro x y he
    apply hi
    have he' := congrArg (fun u ↦ (e u).1) he
    simpa [g] using he'
  have hbd := sphereSide_boundary J b
  have hgb : g '' GenusTwo.diskBoundary = GenusTwo.diskBoundary := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hpZ : f x ∈ Z := ⟨x, hx, rfl⟩
      obtain ⟨y, ⟨u, hu, huy⟩, hyx⟩ := hbd.ge hpZ
      have he : g x = u := by
        apply e.injective
        apply Subtype.ext
        calc (e (g x)).1 = f x := by simp [g]
             _ = (e u).1 := ((congrArg Subtype.val huy).trans hyx).symm
      exact he ▸ hu
    · intro ht
      have hpZ : (e t).1 ∈ Z := hbd.le ⟨e t, ⟨t, ht, rfl⟩, rfl⟩
      obtain ⟨x, hx, hfx⟩ := hpZ
      refine ⟨x, hx, ?_⟩
      apply e.injective
      change e (e.symm ⟨f x, hfull x⟩) = e t
      rw [Homeomorph.apply_symm_apply]
      exact Subtype.ext hfx
  have hgs := disk_surjective_of_boundary g hgi hgb
  have him : f '' SurfaceCurves.diskInterior = J.side b := by
    apply Set.Subset.antisymm hsub
    intro p hp
    have hpcl := subset_closure hp
    obtain ⟨x, hx⟩ := hgs (e.symm ⟨p, hpcl⟩)
    have hfx : f x = p := by
      have he := congrArg (fun u ↦ (e u).1) hx
      simpa [g] using he
    have hpZ : p ∉ Z := by
      have hh : p ∈ J.side false ∪ J.side true := by cases b <;> simp_all
      exact J.cover.le hh
    have hn : ‖(x : ℂ)‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using x.2
    have hxI : x ∈ SurfaceCurves.diskInterior := by
      apply lt_of_le_of_ne hn
      intro he
      exact hpZ ⟨x, he, hfx⟩
    exact ⟨x, hxI, hfx⟩
  rw [him]
  exact J.open_side b

end Topo.GenusTwoPreimages
