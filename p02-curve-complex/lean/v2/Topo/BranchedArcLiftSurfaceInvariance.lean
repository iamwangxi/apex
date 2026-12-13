import Topo.BranchedArcLiftPlaneInvariance

/-! Local charts transfer the proved planar openness theorem to surfaces.
No surface disk-openness statement is an input. -/
noncomputable section
open Set Topology Metric

namespace Topo.GenusTwoPreimages
universe u

/-- Continuous injective maps from open planar subsets to a charted surface
are open maps, by working in a target chart around every image point. -/
theorem surface_invariance_of_domain {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
    (hJ : GenusTwoSphereClassical.Jordan) {U : Set ℂ} (hU : IsOpen U)
    (f : C(U, X)) (hi : Function.Injective f) : IsOpenMap f := by
  intro S hS
  apply isOpen_iff_forall_mem_open.mpr
  rintro p ⟨q, hq, rfl⟩
  let c := chartAt ℂ (f q)
  let k := c.toHomeomorphSourceTarget
  let T : Set U := S ∩ f ⁻¹' c.source
  have hT : IsOpen T := hS.inter (c.open_source.preimage f.continuous)
  let V : Set ℂ := Subtype.val '' T
  have hV : IsOpen V := hU.isOpenMap_subtype_val _ hT
  let v : T ≃ₜ V := IsEmbedding.subtypeVal.homeomorphImage T
  let Q : C(V, c.source) :=
    ⟨fun z ↦ ⟨f (v.symm z).1, (v.symm z).2.2⟩,
      (f.continuous.comp (continuous_subtype_val.comp v.symm.continuous)).subtype_mk
        (fun z ↦ (v.symm z).2.2)⟩
  let a : C(V, ℂ) := ⟨fun z ↦ (k (Q z)).1,
    continuous_subtype_val.comp (k.continuous.comp Q.continuous)⟩
  have hai : Function.Injective a := by
    intro z w he
    apply v.symm.injective
    apply Subtype.ext
    apply hi
    exact congrArg Subtype.val (k.injective (Subtype.ext he))
  have haO : IsOpen (Set.range a) := by
    simpa only [Set.image_univ] using plane_invariance_of_domain hJ hV a hai Set.univ isOpen_univ
  let A : Set c.source := (fun x ↦ (k x).1) ⁻¹' Set.range a
  have hAO : IsOpen A := haO.preimage (continuous_subtype_val.comp k.continuous)
  let O : Set X := Subtype.val '' A
  have hOO : IsOpen O := c.open_source.isOpenMap_subtype_val _ hAO
  refine ⟨O, ?_, hOO, ?_⟩
  · rintro x ⟨y, hy, rfl⟩
    obtain ⟨z, hz⟩ := hy
    have hQ : Q z = y := k.injective (Subtype.ext hz)
    refine ⟨(v.symm z).1, (v.symm z).2.1, ?_⟩
    exact congrArg Subtype.val hQ
  · have hcq : f q ∈ c.source := mem_chart_source ℂ (f q)
    let t : T := ⟨q, hq, hcq⟩
    refine ⟨⟨f q, hcq⟩, ?_, rfl⟩
    refine ⟨v t, ?_⟩
    change (k (Q (v t))).1 = (k ⟨f q, hcq⟩).1
    congr 2
    apply Subtype.ext
    simp [Q, t]

/-- Restriction of a disk embedding to its intrinsic interior is open. -/
theorem surface_embedded_disk_interior_open {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
    (hJ : GenusTwoSphereClassical.Jordan) (f : C(GenusTwo.Disk, X))
    (hi : Function.Injective f) : IsOpen (f '' SurfaceCurves.diskInterior) := by
  let U : Set ℂ := ball 0 1
  let g : C(U, X) := ⟨fun x ↦ f ⟨x, ball_subset_closedBall x.2⟩,
    f.continuous.comp (continuous_subtype_val.subtype_mk (fun x ↦ ball_subset_closedBall x.2))⟩
  have hgi : Function.Injective g := by
    intro x y he
    apply Subtype.ext
    exact congrArg (fun z : GenusTwo.Disk ↦ (z : ℂ)) (hi he)
  have ho := surface_invariance_of_domain hJ isOpen_ball g hgi Set.univ isOpen_univ
  have him : g '' Set.univ = f '' SurfaceCurves.diskInterior := by
    ext p
    constructor
    · rintro ⟨x, _, rfl⟩
      exact ⟨⟨x, ball_subset_closedBall x.2⟩, mem_ball_zero_iff.mp x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, mem_ball_zero_iff.mpr hx⟩, mem_univ _, ?_⟩
      rfl
  rwa [him] at ho

/-- The range of a continuous injective map from a surface to the plane is open. -/
theorem surface_to_plane_open_range {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]
    (hJ : GenusTwoSphereClassical.Jordan) (f : C(X, ℂ)) (hi : Function.Injective f) :
    IsOpen (Set.range f) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro p ⟨q, rfl⟩
  let c := chartAt ℂ q
  let k := c.toHomeomorphSourceTarget
  let a : C(c.target, ℂ) := ⟨fun z ↦ f (k.symm z).1,
    f.continuous.comp (continuous_subtype_val.comp k.symm.continuous)⟩
  have hai : Function.Injective a := by
    intro z w he
    apply k.symm.injective
    exact Subtype.ext (hi he)
  have ho : IsOpen (Set.range a) := by
    simpa only [Set.image_univ] using plane_invariance_of_domain hJ c.open_target a hai Set.univ isOpen_univ
  refine ⟨Set.range a, ?_, ho, ?_⟩
  · rintro x ⟨z, rfl⟩
    exact ⟨(k.symm z).1, rfl⟩
  · refine ⟨k ⟨q, mem_chart_source ℂ q⟩, ?_⟩
    change f (k.symm (k ⟨q, mem_chart_source ℂ q⟩)).1 = f q
    rw [Homeomorph.symm_apply_apply]

end Topo.GenusTwoPreimages
