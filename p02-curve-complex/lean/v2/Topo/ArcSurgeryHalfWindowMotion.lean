import Topo.ArcSurgeryHalfWindowGuard

/-! Both exit branches admit actual supported normalization on the sphere. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery.HalfWindow
open ClassicalInputs Topo.PLBigonSurgery JointMinimalPosition

theorem realize_disk_homeomorph (hA : DiskAlexander) {D : Set Space} (P : DiskPatch D)
    (hDm : Disjoint D marks) (h : ClosedDisc ≃ₜ ClosedDisc)
    (hfix : ∀ z ∈ discBoundary, h z = z) :
    ∃ H : AmbientIsotopy marks,
      (∀ t x, x ∉ D → H.slice t x = x) ∧
      (∀ t x, x ∈ frontier D → H.slice t x = x) ∧
      ∀ z, H.slice 1 (P.chart z).1 = (P.chart (h z)).1 := by
  obtain ⟨J, hJ⟩ := hA h hfix
  let K := diskConjugate P J
  let L : AmbientIsotopy {x : D | x.1 ∈ marks ∪ frontier D} := {
    slice := K.slice
    continuous := K.continuous
    at_zero := K.at_zero
    fixed := by
      intro t x hx
      rcases hx with hm | hb
      · exact False.elim (Set.disjoint_left.mp hDm x.2 hm)
      · exact K.fixed t x hb }
  let H := L.extendByIdentity P.closed
  refine ⟨H, fun _ _ hx ↦ AmbientIsotopy.extensionValue_outside _ hx, ?_, ?_⟩
  · intro t x hx
    have hxD := P.closed.frontier_subset hx
    rw [show H.slice t x = (L.slice t ⟨x, hxD⟩).1 from
      AmbientIsotopy.extendByIdentity_inside P.closed L t ⟨x, hxD⟩]
    exact congrArg Subtype.val (L.fixed t ⟨x, hxD⟩ (Or.inr hx))
  · intro z
    rw [show H.slice 1 (P.chart z).1 = (L.slice 1 (P.chart z)).1 from
      AmbientIsotopy.extendByIdentity_inside P.closed L 1 (P.chart z)]
    change (P.chart (J.slice 1 (P.chart.symm (P.chart z)))).1 = _
    rw [Homeomorph.symm_apply_apply, hJ]

theorem disk_motion_image {D : Set Space} (P : DiskPatch D) (H : AmbientIsotopy marks)
    (h : ClosedDisc ≃ₜ ClosedDisc)
    (he : ∀ z, H.slice 1 (P.chart z).1 = (P.chart (h z)).1) (S : Set ClosedDisc) :
    H.slice 1 '' ((fun z : ClosedDisc ↦ (P.chart z).1) '' S) =
      (fun z : ClosedDisc ↦ (P.chart z).1) '' (h '' S) := by
  rw [← Set.image_comp, ← Set.image_comp]
  congr 1
  funext z
  exact he z

theorem FiberWindow.normalization {E : Set Space} {P : DiskPatch E} {β : Arc}
    {x : Space} {O : Set Space} (W : FiberWindow P β x O)
    (hS : ProperDiskArcSchoenflies) (hA : DiskAlexander) :
    let j := fun z : ClosedDisc ↦ (W.patch.chart z).1
    ∃ H : AmbientIsotopy marks, ∃ τ : unitInterval,
      0 < τ ∧ (τ = mid ∨ τ = 1) ∧
      (∀ t y, y ∉ W.disk → H.slice t y = y) ∧
      (∀ t y, y ∈ frontier W.disk → H.slice t y = y) ∧
      (∀ t y, y ∈ frontier E → H.slice t y = y) ∧
      j '' (W.beta.param '' Set.Icc (0 : unitInterval) τ) ⊆
        H.slice 1 '' (j '' Set.range W.fiber.param) ∧
      (H.slice 1 '' (j '' Set.range W.fiber.param)) ∩ (β.1 ∩ W.disk) =
        j '' (W.beta.param '' Set.Icc (0 : unitInterval) τ) := by
  let j := fun z : ClosedDisc ↦ (W.patch.chart z).1
  have hb : j '' Set.range W.beta.param = β.1 ∩ W.disk := by
    change (Subtype.val ∘ W.patch.chart) '' Set.range W.beta.param = _
    rw [Set.image_comp]
    exact W.beta_exact
  have hm : ∃ h : ClosedDisc ≃ₜ ClosedDisc, ∃ τ : unitInterval,
      (∀ z ∈ discBoundary, h z = z) ∧ 0 < τ ∧ (τ = mid ∨ τ = 1) ∧
      W.beta.param '' Set.Icc (0 : unitInterval) τ ⊆ h '' Set.range W.fiber.param ∧
      (h '' Set.range W.fiber.param) ∩ Set.range W.beta.param =
        W.beta.param '' Set.Icc (0 : unitInterval) τ := by
    by_cases hend : W.fiber.param 1 = W.beta.param 1
    · obtain ⟨h, hfix, hmap⟩ := hS W.fiber W.beta W.same_start.symm hend
      have he : h '' Set.range W.fiber.param = Set.range W.beta.param := by
        rw [← Set.range_comp]
        congr 1
        funext s
        exact hmap s
      have hi : Set.Icc (0 : unitInterval) 1 = Set.univ := by
        ext s
        simp only [Set.mem_Icc, Set.mem_univ, iff_true]
        exact s.2
      refine ⟨h, 1, hfix, by norm_num, Or.inr rfl, ?_, ?_⟩
      · rw [hi, Set.image_univ, he]
      · rw [he, Set.inter_self, hi, Set.image_univ]
    · obtain ⟨h, hfix, hp, he⟩ := Connection.align_to_proper_prefix_controlled
        hS W.beta W.fiber W.same_start
      exact ⟨h, mid, hfix, by change (0 : ℝ) < 1 / 2; norm_num, Or.inl rfl, hp, he hend⟩
  obtain ⟨h, τ, hfix, hτ, hτcases, hprefix, hmeet⟩ := hm
  obtain ⟨H, hout, hboundary, he⟩ := realize_disk_homeomorph hA W.patch W.no_marks h hfix
  have himage := disk_motion_image W.patch H h he (Set.range W.fiber.param)
  refine ⟨H, τ, hτ, hτcases, hout, hboundary, ?_, ?_, ?_⟩
  · intro t y hy
    by_cases hyD : y ∈ W.disk
    · apply hboundary t y
      rw [W.patch.closed.frontier_eq]
      exact ⟨hyD, fun h ↦ hy.2 (interior_mono W.in_side h)⟩
    · exact hout t y hyD
  · rw [himage]
    exact Set.image_mono hprefix
  · rw [himage, ← hb]
    have hj : Function.Injective j := Subtype.val_injective.comp W.patch.chart.injective
    rw [← Set.image_inter hj, hmeet]

end Topo.MarkedSphere.HatcherSurgery.HalfWindow
