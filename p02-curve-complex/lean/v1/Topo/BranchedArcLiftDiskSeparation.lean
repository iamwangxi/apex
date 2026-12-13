import Topo.BranchedArcLiftSurfaceInvariance

/-! Embedded disks in a compact Hausdorff charted surface have separating
boundary. This closes non-loop essentiality without adding a new input. -/
noncomputable section
open Set Topology Metric

namespace Topo.GenusTwoPreimages
universe u

/-- A surface without boundary cannot be homeomorphic to a closed disk. -/
theorem surface_disk_not_surjective {X : Type u} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] (hJ : GenusTwoSphereClassical.Jordan)
    (f : C(GenusTwo.Disk, X)) (hi : Function.Injective f) : ¬ Function.Surjective f := by
  intro hs
  let e : GenusTwo.Disk ≃ₜ X :=
    f.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hi, hs⟩)
  let g : C(X, ℂ) := ⟨fun x ↦ (e.symm x : ℂ), continuous_subtype_val.comp e.symm.continuous⟩
  have hgi : Function.Injective g := by
    intro x y he
    exact e.symm.injective (Subtype.ext he)
  have ho := surface_to_plane_open_range hJ g hgi
  have he : Set.range g = closedBall (0 : ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact (e.symm x).2
    · intro hz
      exact ⟨e ⟨z, hz⟩, by simp [g]⟩
  rw [he] at ho
  have hu : closedBall (0 : ℂ) 1 = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_closedBall, ho⟩ ⟨0, by simp⟩
  have hn : (2 : ℂ) ∈ closedBall (0 : ℂ) 1 := hu.ge (mem_univ _)
  norm_num [mem_closedBall, dist_zero_right] at hn

/-- General surface disk separation, derived from the sphere Schoenflies
input, not frozen as a new hypothesis. -/
theorem bounds_disk_separates {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    (hJ : GenusTwoSphereClassical.Jordan) {Z : Set X} (hb : SurfaceCurves.BoundsDisk Z) :
    SurfaceCurves.Separates Z := by
  classical
  obtain ⟨f, hf, hfb⟩ := hb
  let fc : C(GenusTwo.Disk, X) := ⟨f, hf.continuous⟩
  have hiO : IsOpen (f '' SurfaceCurves.diskInterior) :=
    surface_embedded_disk_interior_open hJ fc hf.injective
  have heO : IsOpen (Set.range f)ᶜ := (isCompact_range hf.continuous).isClosed.isOpen_compl
  have hn : ¬ Function.Surjective f := surface_disk_not_surjective hJ fc hf.injective
  change ¬ (∀ y, ∃ x, f x = y) at hn
  push Not at hn
  obtain ⟨y, hy⟩ := hn
  have hyR : y ∉ Set.range f := by rintro ⟨x, hx⟩; exact hy x hx
  let z0 : GenusTwo.Disk := ⟨0, by simp⟩
  have hz0 : z0 ∈ SurfaceCurves.diskInterior := by change ‖(0 : ℂ)‖ < 1; simp
  have hd : Disjoint (f '' SurfaceCurves.diskInterior) (Set.range f)ᶜ := by
    apply Set.disjoint_left.mpr
    rintro p ⟨x, _, rfl⟩ h
    exact h ⟨x, rfl⟩
  have hcov : f '' SurfaceCurves.diskInterior ∪ (Set.range f)ᶜ = Zᶜ := by
    ext p
    constructor
    · rintro (⟨x, hx, rfl⟩ | hp)
      · intro hp
        obtain ⟨t, ht, htx⟩ := hfb.ge hp
        have htx' := hf.injective htx
        exact hx.ne (htx' ▸ ht)
      · intro hpZ
        obtain ⟨x, _, hx⟩ := hfb.ge hpZ
        exact hp ⟨x, hx⟩
    · intro hp
      by_cases hr : p ∈ Set.range f
      · obtain ⟨x, hx⟩ := hr
        left
        refine ⟨x, ?_, hx⟩
        have hn : ‖(x : ℂ)‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using x.2
        apply lt_of_le_of_ne hn
        intro he
        exact hp (hfb.le ⟨x, he, hx⟩)
      · exact Or.inr hr
  intro hc
  rcases hc.subset_or_subset hiO heO hd hcov.ge with h | h
  · have hyC : y ∈ Zᶜ := hcov.le (Or.inr hyR)
    obtain ⟨x, _, hx⟩ := h hyC
    exact hy x hx
  · have hzC : f z0 ∈ Zᶜ := hcov.le (Or.inl ⟨z0, hz0, rfl⟩)
    exact h hzC ⟨z0, rfl⟩

/-- Required BranchedArcLift essentiality: the FULL non-loop preimage bounds no disk. -/
theorem nonloop_preimage_essential (C : GenusTwoCoverInputs.Cover)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    {Z : Set MarkedSphere.Space} (a : MarkedSphere.SegmentWitness Z) :
    ¬ SurfaceCurves.BoundsDisk (C.p ⁻¹' Z) := by
  have : T2Space GenusTwo.Space := C.regular.1
  letI : ChartedSpace ℂ GenusTwo.Space := C.regular.2.2.some
  intro hb
  exact nonloop_preimage_nonseparating C hA a (bounds_disk_separates hJ hb)

/-- A genuine essential upstairs curve, retaining the exact full-preimage set. -/
def nonloopPreimageCurve (C : GenusTwoCoverInputs.Cover)
    (hL : GenusTwoCoverInputs.UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    {Z : Set MarkedSphere.Space} (a : MarkedSphere.SegmentWitness Z) : GenusTwo.Curve :=
  ⟨C.p ⁻¹' Z, nonloop_preimage_circle C hL a, nonloop_preimage_essential C hJ hA a⟩

end Topo.GenusTwoPreimages
