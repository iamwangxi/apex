import Topo.BranchedArcLiftSphereDisk
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-! Two-dimensional invariance of domain, derived from the frozen sphere
Schoenflies theorem and the new no-retraction proof. -/
noncomputable section
open Set Topology Metric

namespace Topo.GenusTwoPreimages

def planeSphereHomeo : OnePoint ℂ ≃ₜ MarkedSphere.Space :=
  onePointEquivSphereOfFinrankEq (by simp)

def planeSphereMap : C(ℂ, MarkedSphere.Space) :=
  ⟨planeSphereHomeo ∘ OnePoint.some, planeSphereHomeo.continuous.comp OnePoint.continuous_coe⟩

theorem planeSphereMap_openEmbedding : IsOpenEmbedding planeSphereMap :=
  planeSphereHomeo.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe

/-- Continuous injective maps from open planar subsets to the plane are open.
This is a proved theorem, not an added invariance-of-domain input. -/
theorem plane_invariance_of_domain (hJ : GenusTwoSphereClassical.Jordan)
    {U : Set ℂ} (hU : IsOpen U) (f : C(U, ℂ)) (hi : Function.Injective f) :
    IsOpenMap f := by
  intro S hS
  apply isOpen_iff_forall_mem_open.mpr
  rintro p ⟨q, hq, rfl⟩
  have hV : IsOpen (Subtype.val '' S : Set ℂ) := hU.isOpenMap_subtype_val _ hS
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds ⟨q, hq, rfl⟩)
  let r : ℝ := ε / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrε : r < ε := by dsimp [r]; linarith
  let affine : GenusTwo.Disk → ℂ := fun z ↦ q.1 + r • (z : ℂ)
  have hin : ∀ z, affine z ∈ Subtype.val '' S := by
    intro z
    apply hball
    rw [mem_ball, dist_eq_norm]
    have hn : ‖(z : ℂ)‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using z.2
    change ‖q.1 + r • (z : ℂ) - q.1‖ < ε
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le hn).trans_lt hrε
  have hinU : ∀ z, affine z ∈ U := by
    intro z
    obtain ⟨u, _, hu⟩ := hin z
    exact hu ▸ u.2
  let small : C(GenusTwo.Disk, U) :=
    ⟨fun z ↦ ⟨affine z, hinU z⟩, by
      apply Continuous.subtype_mk
      dsimp [affine]
      fun_prop⟩
  have hsmallS : ∀ z, small z ∈ S := by
    intro z
    obtain ⟨u, hu, he⟩ := hin z
    have hs : u = small z := Subtype.ext he
    exact hs ▸ hu
  have hsmalli : Function.Injective small := by
    intro z w he
    apply Subtype.ext
    have hv := congrArg (fun u : U ↦ u.1) he
    change q.1 + r • (z : ℂ) = q.1 + r • (w : ℂ) at hv
    exact smul_right_injective ℂ hr.ne' (add_left_cancel hv)
  let F : C(GenusTwo.Disk, MarkedSphere.Space) := planeSphereMap.comp (f.comp small)
  have ho := sphere_embedded_disk_interior_open hJ F
    (planeSphereMap_openEmbedding.injective.comp (hi.comp hsmalli))
  have ho' : IsOpen ((f ∘ small) '' SurfaceCurves.diskInterior) := by
    change IsOpen ((planeSphereMap ∘ (f ∘ small)) '' SurfaceCurves.diskInterior) at ho
    rw [Set.image_comp] at ho
    have hp := ho.preimage planeSphereMap.continuous
    rwa [Set.preimage_image_eq _ planeSphereMap_openEmbedding.injective] at hp
  refine ⟨(f ∘ small) '' SurfaceCurves.diskInterior, ?_, ho', ?_⟩
  · rintro y ⟨z, _, rfl⟩
    exact ⟨small z, hsmallS z, rfl⟩
  · let z : GenusTwo.Disk := ⟨0, by simp⟩
    have hz : z ∈ SurfaceCurves.diskInterior := by change ‖(0 : ℂ)‖ < 1; simp
    have hsmall0 : small z = q := by
      apply Subtype.ext
      change q.1 + r • (0 : ℂ) = q.1
      simp
    exact ⟨z, hz, by change f (small z) = f q; rw [hsmall0]⟩

/-- A planar embedded disk has an open strict interior. -/
theorem plane_embedded_disk_interior_open (hJ : GenusTwoSphereClassical.Jordan)
    (f : C(GenusTwo.Disk, ℂ)) (hi : Function.Injective f) :
    IsOpen (f '' SurfaceCurves.diskInterior) := by
  let F := planeSphereMap.comp f
  have ho := sphere_embedded_disk_interior_open hJ F (planeSphereMap_openEmbedding.injective.comp hi)
  change IsOpen ((planeSphereMap ∘ f) '' SurfaceCurves.diskInterior) at ho
  rw [Set.image_comp] at ho
  have hp := ho.preimage planeSphereMap.continuous
  rwa [Set.preimage_image_eq _ planeSphereMap_openEmbedding.injective] at hp

end Topo.GenusTwoPreimages
