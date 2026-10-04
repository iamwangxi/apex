import Topo.LoopCrossingPushWindows

/-! A normalized disk chart and exact disk-side beta germs. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.LoopCrossingPush
open ClassicalInputs Topo.PLBigonSurgery JointMinimalPosition HatcherSurgery HatcherSurgery.HalfWindow

theorem supported_homeomorph_image {E : Set Space} (h : Space ≃ₜ Space)
    (hfix : ∀ x, x ∉ E → h x = x) : h '' E = E := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    by_contra hn
    have he : h x = x := h.injective (hfix (h x) hn)
    apply hn
    rw [he]
    exact hx
  · intro y hy
    refine ⟨h.symm y, ?_, h.apply_symm_apply y⟩
    by_contra hn
    have he : y = h.symm y := (h.apply_symm_apply y).symm.trans (hfix _ hn)
    exact hn (he ▸ hy)

def normalizedRestriction {E : Set Space} (h : Space ≃ₜ Space)
    (hE : h '' E = E) : E ≃ₜ E :=
  h.subtype (fun x ↦ ⟨fun hx ↦ hE ▸ Set.mem_image_of_mem h hx,
    fun hx ↦ by
      obtain ⟨y, hy, he⟩ := hE.symm ▸ hx
      exact h.injective he ▸ hy⟩)

def normalizedPatch {E : Set Space} (P : DiskPatch E) (h : Space ≃ₜ Space)
    (hE : h '' E = E) : DiskPatch E where
  closed := P.closed
  chart := P.chart.trans (normalizedRestriction h hE)
  inside := by
    calc
      Subtype.val '' ((P.chart.trans (normalizedRestriction h hE)) '' discInside) =
          h '' (Subtype.val '' (P.chart '' discInside)) := by
        simp only [Set.image_image]
        rfl
      _ = interior E := by rw [P.inside, h.image_interior, hE]
  boundary := by
    calc
      Subtype.val '' ((P.chart.trans (normalizedRestriction h hE)) '' discBoundary) =
          h '' (Subtype.val '' (P.chart '' discBoundary)) := by
        simp only [Set.image_image]
        rfl
      _ = frontier E := by rw [P.boundary, h.image_frontier, hE]

theorem normalizedPatch_radial {E : Set Space} (P : DiskPatch E)
    (h : Space ≃ₜ Space) (hE : h '' E = E) (z : Circle) (t : unitInterval) :
    radialFiber (normalizedPatch P h hE) z t = h (radialFiber P z t) := rfl

theorem normalized_fiber_germ {E : Set Space} {P : DiskPatch E} {β : Arc}
    {x : Space} {O : Set Space} (W : FiberWindow P β x O)
    (h : Space ≃ₜ Space) (hE : h '' E = E)
    (hboundary : ∀ y ∈ frontier E, h y = y)
    (U : Set Space) (hU : IsOpen U) (hxU : x ∈ U) (hUD : U ∩ E ⊆ W.disk)
    (τ : unitInterval) (hτ : 0 < τ)
    (hprefix : let j := fun z : ClosedDisc ↦ (W.patch.chart z).1
      j '' (W.beta.param '' Set.Icc (0 : unitInterval) τ) ⊆
        h '' (j '' Set.range W.fiber.param)) :
    ∃ V : Set Space, IsOpen V ∧ x ∈ V ∧
      β.1 ∩ (V ∩ interior E) =
        Set.range (radialFiber (normalizedPatch P h hE) W.angle) ∩ (V ∩ interior E) := by
  let j : C(ClosedDisc, Space) :=
    ⟨fun z ↦ (W.patch.chart z).1, continuous_subtype_val.comp W.patch.chart.continuous⟩
  let g : C(unitInterval, Space) := j.comp W.beta.param
  let f := radialFiber (normalizedPatch P h hE) W.angle
  have hgi : Function.Injective g :=
    (Subtype.val_injective.comp W.patch.chart.injective).comp W.beta.injective
  have hfi : Function.Injective f := radialFiber_injective _ _
  have hg0 : g 0 = x := W.start_point
  have hxfront : x ∈ frontier E := by
    rw [← W.boundary_point]
    exact ((DiskArc.Patch.patchCoordinates P).boundary _).mpr (Circle.norm_coe W.angle)
  have hf0 : f 0 = x := by
    rw [normalizedPatch_radial]
    change h ((DiskArc.Patch.patchCoordinates P).map (fiberDisk W.angle 0)) = x
    rw [fiberDisk_zero, W.boundary_point, hboundary x hxfront]
  have hgp : g '' Set.Icc (0 : unitInterval) τ ⊆ Set.range f := by
    intro y hy
    have hy' : y ∈ h '' (j '' Set.range W.fiber.param) := by
      apply hprefix
      change y ∈ (j ∘ W.beta.param) '' Set.Icc (0 : unitInterval) τ at hy
      rw [Set.image_comp] at hy
      exact hy
    have hfe : j '' Set.range W.fiber.param =
        radialFiber P W.angle '' Set.Icc (0 : unitInterval) W.exit_time := by
      change (Subtype.val ∘ W.patch.chart) '' Set.range W.fiber.param = _
      rw [Set.image_comp]
      exact W.fiber_exact
    rw [hfe] at hy'
    obtain ⟨z, ⟨t, _, rfl⟩, hty⟩ := hy'
    exact ⟨t, (normalizedPatch_radial P h hE W.angle t).trans hty⟩
  obtain ⟨V0, hV0, hxV0, he⟩ := initial_germ_of_prefix g f hgi hfi
    (hg0.trans hf0.symm) τ hτ hgp
  let V := V0 ∩ U
  have hgr : Set.range g = β.1 ∩ W.disk := by
    change Set.range (j ∘ W.beta.param) = _
    rw [Set.range_comp]
    change (Subtype.val ∘ W.patch.chart) '' Set.range W.beta.param = _
    rw [Set.image_comp]
    exact W.beta_exact
  refine ⟨V, hV0.inter hU, ⟨hg0 ▸ hxV0, hxU⟩, ?_⟩
  ext y
  constructor
  · rintro ⟨hyβ, ⟨⟨hyV0, hyU⟩, hyI⟩⟩
    have hyg : y ∈ Set.range g := hgr.symm ▸ ⟨hyβ, hUD ⟨hyU, interior_subset hyI⟩⟩
    exact ⟨((Set.ext_iff.mp he y).mp ⟨hyg, hyV0⟩).1, ⟨⟨hyV0, hyU⟩, hyI⟩⟩
  · rintro ⟨hyf, ⟨⟨hyV0, hyU⟩, hyI⟩⟩
    have hyg := ((Set.ext_iff.mp he y).mpr ⟨hyf, hyV0⟩).1
    exact ⟨(hgr ▸ hyg).1, ⟨⟨hyV0, hyU⟩, hyI⟩⟩

theorem exists_normalized_retained_germs (hJ : JordanSchoenflies)
    (hS : ProperDiskArcSchoenflies) (hA : DiskAlexander)
    {β : Arc} {w : SegmentWitness β.1} {a : ProperArc} (D : HatcherSurgery.CutData w a)
    (hf : FiniteCrossings a.toArc β) {E : Set Space} (P : DiskPatch E)
    (hE : frontier E = D.raw.carrier) :
    ∃ PN : DiskPatch E, ∃ angle : D.retained → Circle,
      ∃ U : D.retained → Set Space,
        (∀ i, IsOpen (U i)) ∧ (∀ i, i.1 ∈ U i) ∧
        (∀ i, (DiskArc.Patch.patchCoordinates PN).map
          (GenusTwo.boundaryPoint (angle i)) = i.1) ∧
        ∀ i, β.1 ∩ (U i ∩ interior E) =
          Set.range (radialFiber PN (angle i)) ∩ (U i ∩ interior E) := by
  classical
  obtain ⟨W, hrelative⟩ := exists_relative_disjoint_retained_windows hJ D hf P hE
    isOpen_univ (Set.subset_univ _)
  obtain ⟨K, τ, hτ, hout, hboundary, hnorm⟩ := W.normalization hS hA
  have hfix : ∀ y, y ∉ E → K.slice 1 y = y := by
    intro y hy
    apply hout
    intro hmem
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
    exact hy ((W.window i).in_side hi)
  have hKE : K.slice 1 '' E = E := supported_homeomorph_image (K.slice 1) hfix
  let PN := normalizedPatch P (K.slice 1) hKE
  have hV : ∀ i : D.retained, ∃ V : Set Space, IsOpen V ∧ i.1 ∈ V ∧
      β.1 ∩ (V ∩ interior E) =
        Set.range (radialFiber PN (W.window i).angle) ∩ (V ∩ interior E) := by
    intro i
    obtain ⟨U, hU, hiU, hUD⟩ := hrelative i
    exact normalized_fiber_germ (W.window i) (K.slice 1) hKE
      (hboundary 1) U hU hiU hUD (τ i) (hτ i).1 (hnorm i).1
  choose V hVopen hiV hVexact using hV
  refine ⟨PN, fun i ↦ (W.window i).angle, V, hVopen, hiV, ?_, hVexact⟩
  intro i
  change K.slice 1 ((DiskArc.Patch.patchCoordinates P).map
    (GenusTwo.boundaryPoint (W.window i).angle)) = i.1
  rw [(W.window i).boundary_point]
  apply hboundary
  rw [hE]
  exact D.back_subset_raw i.2.1.1.1

end Topo.MarkedSphere.LoopCrossingPush
