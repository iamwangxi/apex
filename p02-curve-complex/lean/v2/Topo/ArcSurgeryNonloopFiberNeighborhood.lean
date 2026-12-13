import Topo.ArcSurgeryNonloopNormalize

/-! An aligned proper beta prefix gives exact radial-fiber behavior in a
relative neighborhood of its boundary start. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery.Nonloop
open ClassicalInputs Topo.PLBigonSurgery JointMinimalPosition HalfWindow

theorem normalized_beta_fiber_neighborhood {E : Set Space} {P : DiskPatch E}
    {β : Arc} {x : Space} {O : Set Space} (W : FiberWindow P β x O)
    (N : Set Space) (hN : IsOpen N) (hxN : x ∈ N) (hND : N ∩ E ⊆ W.disk)
    (h : FixedHomeomorph) (hxfix : h.1 x = x)
    (hE : ∀ y, h.1 y ∈ E ↔ y ∈ E)
    (τ : unitInterval) (hτ : 0 < τ)
    (hprefix : (fun z : ClosedDisc ↦ (W.patch.chart z).1) ''
      (W.beta.param '' Set.Icc (0 : unitInterval) τ) ⊆
      h.1 '' ((fun z : ClosedDisc ↦ (W.patch.chart z).1) '' Set.range W.fiber.param)) :
    ∃ U : Set Space, IsOpen U ∧ x ∈ U ∧
      ((β.map h.symm).1 ∩ interior E) ∩ U =
        (Set.range (radialFiber P W.angle) ∩ interior E) ∩ U := by
  let j : C(ClosedDisc, Space) :=
    ⟨fun z ↦ (W.patch.chart z).1, continuous_subtype_val.comp W.patch.chart.continuous⟩
  have hji : Function.Injective j := Subtype.val_injective.comp W.patch.chart.injective
  let g : C(unitInterval, Space) :=
    ⟨fun s ↦ h.1.symm (j (W.beta.param (affI 0 τ s))),
      h.1.symm.continuous.comp (j.continuous.comp
        (W.beta.param.continuous.comp (affI_continuous 0 τ)))⟩
  have hgi : Function.Injective g :=
    h.1.symm.injective.comp (hji.comp (W.beta.injective.comp (affI_injective hτ)))
  have hf0 : radialFiber P W.angle 0 = x := by
    change (DiskArc.Patch.patchCoordinates P).map (fiberDisk W.angle 0) = x
    rw [fiberDisk_zero]
    exact W.boundary_point
  have hg0 : g 0 = x := by
    change h.1.symm (j (W.beta.param (affI 0 τ 0))) = x
    rw [affI_zero]
    change h.1.symm ((W.patch.chart (W.beta.param 0)).1) = x
    rw [W.start_point]
    exact (congrArg h.1.symm hxfix).symm.trans (h.1.symm_apply_apply x)
  have hgsub : Set.range g ⊆ Set.range (radialFiber P W.angle) := by
    rintro y ⟨s, rfl⟩
    have hz := hprefix (Set.mem_image_of_mem j
      (Set.mem_image_of_mem W.beta.param (affI_mem_Icc hτ.le s)))
    obtain ⟨z, hz, hze⟩ := hz
    have hzg : z = g s := by
      change z = h.1.symm (j (W.beta.param (affI 0 τ s)))
      exact (h.1.symm_apply_apply z).symm.trans (congrArg h.1.symm hze)
    have hzfiber : z ∈ radialFiber P W.angle '' Set.Icc (0 : unitInterval) W.exit_time := by
      rw [← W.fiber_exact]
      change z ∈ (Subtype.val ∘ W.patch.chart) '' Set.range W.fiber.param at hz
      rwa [Set.image_comp] at hz
    rw [hzg] at hzfiber
    obtain ⟨t, _, ht⟩ := hzfiber
    exact ⟨t, ht⟩
  obtain ⟨lo, hi, hlohi, hgrange, hends, _⟩ :=
    subarc_endpoints (radialFiber_injective P W.angle) hgi hgsub
  have hlo : lo = 0 := by
    rcases hends with he | he
    · exact radialFiber_injective P W.angle (he.1.trans (hg0.trans hf0.symm))
    · have hhi : hi = 0 := radialFiber_injective P W.angle (he.2.trans (hg0.trans hf0.symm))
      rw [hhi] at hlohi
      exact False.elim (not_lt_of_ge lo.2.1 hlohi)
  subst lo
  let B : Set Space := h.1.symm '' (j '' (W.beta.param '' Set.Icc τ 1))
  let R : Set Space := radialFiber P W.angle '' Set.Icc hi 1
  have hB : IsClosed B := (((isCompact_Icc.image W.beta.param.continuous).image
    j.continuous).image h.1.symm.continuous).isClosed
  have hR : IsClosed R := (isCompact_Icc.image (radialFiber P W.angle).continuous).isClosed
  have hxB : x ∉ B := by
    rintro ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, he⟩
    have htx : j (W.beta.param t) = x := by
      simpa only [Homeomorph.apply_symm_apply, hxfix] using congrArg h.1 he
    have ht0 : t = 0 := W.beta.injective (hji (htx.trans W.start_point.symm))
    rw [ht0] at ht
    exact hτ.not_ge ht.1
  have hxR : x ∉ R := by
    rintro ⟨t, ht, he⟩
    have ht0 : t = 0 := radialFiber_injective P W.angle (he.trans hf0.symm)
    rw [ht0] at ht
    exact hlohi.not_ge ht.1
  let U := (h.1 ⁻¹' N) ∩ Bᶜ ∩ Rᶜ
  have hU : IsOpen U := ((hN.preimage h.1.continuous).inter hB.isOpen_compl).inter
    hR.isOpen_compl
  have hxU : x ∈ U := ⟨⟨by change h.1 x ∈ N; rw [hxfix]; exact hxN,
    hxB⟩, hxR⟩
  refine ⟨U, hU, hxU, ?_⟩
  ext y
  constructor
  · rintro ⟨⟨hyβ, hyE⟩, hyU⟩
    obtain ⟨z, hz, hzy⟩ := hyβ
    have hhyβ : h.1 y ∈ β.1 := by
      have he : h.1 y = z := by rw [← hzy]; exact h.1.apply_symm_apply z
      exact he ▸ hz
    have hhyD : h.1 y ∈ W.disk := hND
      ⟨hyU.1.1, (hE y).mpr (interior_subset hyE)⟩
    have hbeta : h.1 y ∈ Subtype.val '' (W.patch.chart '' Set.range W.beta.param) :=
      W.beta_exact.symm ▸ ⟨hhyβ, hhyD⟩
    obtain ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, ht⟩ := hbeta
    have htτ : t < τ := by
      by_contra hn
      exact hyU.1.2 ⟨j (W.beta.param t), ⟨W.beta.param t,
        ⟨t, ⟨not_lt.mp hn, t.2.2⟩, rfl⟩, rfl⟩,
        by
          change h.1.symm ((W.patch.chart (W.beta.param t)).1) = y
          rw [ht]
          exact h.1.symm_apply_apply y⟩
    obtain ⟨s, hs⟩ := affI_surj hτ ⟨t.2.1, htτ.le⟩
    have hyg : y ∈ Set.range g := ⟨s, by
      change h.1.symm (j (W.beta.param (affI 0 τ s))) = y
      rw [hs]
      change h.1.symm ((W.patch.chart (W.beta.param t)).1) = y
      rw [ht]
      exact h.1.symm_apply_apply y⟩
    exact ⟨⟨hgsub hyg, hyE⟩, hyU⟩
  · rintro ⟨⟨⟨t, ht⟩, hyE⟩, hyU⟩
    have hthi : t < hi := by
      by_contra hn
      exact hyU.2 ⟨t, ⟨not_lt.mp hn, t.2.2⟩, ht⟩
    have hyg : y ∈ Set.range g := hgrange.symm ▸
      (show y ∈ radialFiber P W.angle '' Set.Icc (0 : unitInterval) hi from
        ⟨t, ⟨t.2.1, hthi.le⟩, ht⟩)
    obtain ⟨s, hs⟩ := hyg
    have hjb : j (W.beta.param (affI 0 τ s)) ∈ β.1 := by
      have hx : j (W.beta.param (affI 0 τ s)) ∈ β.1 ∩ W.disk := by
        rw [← W.beta_exact]
        exact ⟨_, ⟨W.beta.param (affI 0 τ s), Set.mem_range_self _, rfl⟩, rfl⟩
      exact hx.1
    exact ⟨⟨⟨j (W.beta.param (affI 0 τ s)), hjb, hs⟩, hyE⟩, hyU⟩

end Topo.MarkedSphere.HatcherSurgery.Nonloop
