import Topo.BranchedArcLiftPuncturedDisk

/-! Boundary-preserving embeddings of a disk onto itself are surjective.
The proof is the no-retraction argument, with an arbitrary interior puncture. -/
noncomputable section
open Set Topology Metric

namespace Topo.GenusTwoPreimages

theorem disk_boundaryPoint_continuous : Continuous GenusTwo.boundaryPoint :=
  continuous_subtype_val.subtype_mk _

theorem disk_boundaryPoint_injective : Function.Injective GenusTwo.boundaryPoint := by
  intro z w h
  exact Circle.coe_injective (congrArg (fun x : GenusTwo.Disk ↦ (x : ℂ)) h)

theorem disk_boundaryPoint_range : Set.range GenusTwo.boundaryPoint = GenusTwo.diskBoundary := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact Circle.norm_coe z
  · intro hx
    have hxN : ‖(x : ℂ)‖ = 1 := hx
    exact ⟨⟨x, mem_sphere_zero_iff_norm.mpr hxN⟩, Subtype.ext rfl⟩

/-- This is a general disk theorem, independent of any branched cover. -/
theorem disk_surjective_of_boundary (f : C(GenusTwo.Disk, GenusTwo.Disk))
    (hi : Function.Injective f) (hb : f '' GenusTwo.diskBoundary = GenusTwo.diskBoundary) :
    Function.Surjective f := by
  let B : C(Circle, Circle) := ⟨fun z ↦ ⟨(f (GenusTwo.boundaryPoint z) : ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    exact hb.le ⟨GenusTwo.boundaryPoint z, Circle.norm_coe z, rfl⟩⟩,
      (continuous_subtype_val.comp (f.continuous.comp disk_boundaryPoint_continuous)).subtype_mk
        (fun z ↦ mem_sphere_zero_iff_norm.mpr
          (hb.le ⟨GenusTwo.boundaryPoint z, Circle.norm_coe z, rfl⟩))⟩
  have hBi : Function.Injective B := by
    intro z w he
    apply disk_boundaryPoint_injective
    apply hi
    exact Subtype.ext (congrArg (fun u : Circle ↦ (u : ℂ)) he)
  have hBs : Function.Surjective B := by
    intro z
    obtain ⟨x, hx, he⟩ := hb.ge (show GenusTwo.boundaryPoint z ∈ GenusTwo.diskBoundary from Circle.norm_coe z)
    obtain ⟨u, hu⟩ := disk_boundaryPoint_range.ge hx
    refine ⟨u, ?_⟩
    apply Circle.coe_injective
    change (f (GenusTwo.boundaryPoint u) : ℂ) = z
    exact congrArg Subtype.val (congrArg f hu |>.trans he)
  let b : Circle ≃ₜ Circle := B.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective B ⟨hBi, hBs⟩)
  intro q
  by_contra hn
  have hqN : ‖(q : ℂ)‖ ≤ 1 := by
    simpa only [mem_closedBall, dist_zero_right] using q.2
  have hqB : ‖(q : ℂ)‖ ≠ 1 := by
    intro he
    obtain ⟨x, _, hx⟩ := hb.ge (show q ∈ GenusTwo.diskBoundary from he)
    exact hn ⟨x, hx⟩
  obtain ⟨r, hr⟩ := punctured_disk_retraction (q : ℂ) (lt_of_le_of_ne hqN hqB)
  have hfq : ∀ x : GenusTwo.Disk, (f x : ℂ) ≠ (q : ℂ) := by
    intro x he
    exact hn ⟨x, Subtype.ext he⟩
  let R : C(GenusTwo.Disk, Circle) :=
    ⟨fun x ↦ b.symm (r ⟨f x, hfq x⟩),
      b.symm.continuous.comp (r.continuous.comp
        ((continuous_subtype_val.comp f.continuous).subtype_mk _))⟩
  apply disk_has_no_circle_retraction R
  intro z
  change b.symm (r ⟨(b z : ℂ), hfq (GenusTwo.boundaryPoint z)⟩) = z
  rw [hr, Homeomorph.symm_apply_apply]

/-- The strict disk interior is dense in the closed disk subtype. -/
theorem diskInterior_dense : closure SurfaceCurves.diskInterior = (Set.univ : Set GenusTwo.Disk) := by
  have he : Subtype.val '' SurfaceCurves.diskInterior = ball (0 : ℂ) 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact mem_ball_zero_iff.mpr hy
    · intro hx
      exact ⟨⟨x, ball_subset_closedBall hx⟩, mem_ball_zero_iff.mp hx, rfl⟩
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, he, closure_ball 0 (by norm_num)]
  ext x
  exact iff_of_true x.2 (mem_univ _)

theorem diskInterior_preconnected : IsPreconnected SurfaceCurves.diskInterior := by
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  have he : Subtype.val '' SurfaceCurves.diskInterior = ball (0 : ℂ) 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact mem_ball_zero_iff.mpr hy
    · intro hx
      exact ⟨⟨x, ball_subset_closedBall hx⟩, mem_ball_zero_iff.mp hx, rfl⟩
  rw [he]
  exact (convex_ball (0 : ℂ) 1).isPreconnected

end Topo.GenusTwoPreimages
