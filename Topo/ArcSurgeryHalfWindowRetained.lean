import Topo.ArcSurgeryHalfWindowFiber

/-! Retained first-cut points now supply actual beta/fiber proper windows. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery.HalfWindow
open ClassicalInputs Topo.PLBigonSurgery JointMinimalPosition

structure FiberWindow {E : Set Space} (P : DiskPatch E) (β : Arc) (x : Space) (O : Set Space) where
  disk : Set Space
  patch : DiskPatch disk
  in_side : disk ⊆ E
  in_open : disk ⊆ O
  no_marks : Disjoint disk marks
  beta : ProperDiskArc
  fiber : ProperDiskArc
  same_start : beta.param 0 = fiber.param 0
  start_point : (patch.chart (beta.param 0)).1 = x
  beta_exact : Subtype.val '' (patch.chart '' Set.range beta.param) = β.1 ∩ disk
  angle : Circle
  boundary_point : (DiskArc.Patch.patchCoordinates P).map (GenusTwo.boundaryPoint angle) = x
  exit_time : unitInterval
  exit_pos : 0 < exit_time
  fiber_exact : Subtype.val '' (patch.chart '' Set.range fiber.param) =
    radialFiber P angle '' Set.Icc (0 : unitInterval) exit_time
  fiber_finish : (patch.chart (fiber.param 1)).1 = radialFiber P angle exit_time

theorem exists_retained_fiberWindow (hJ : JordanSchoenflies) {β : Arc}
    {w : SegmentWitness β.1} {a : ProperArc} (D : HatcherSurgery.CutData w a)
    (hf : FiniteCrossings a.toArc β) {E : Set Space} (P : DiskPatch E)
    (hE : frontier E = D.raw.carrier) {x : Space} (hx : x ∈ D.retained)
    {O : Set Space} (hO : IsOpen O) (hxO : x ∈ O) : Nonempty (FiberWindow P β x O) := by
  have hxfront : x ∈ frontier E := hE ▸ D.back_subset_raw hx.1.1.1
  let q := DiskArc.Patch.patchCoordinates P
  let z : Circle := (bdryHomeo P).symm ⟨x, hxfront⟩
  have hz : q.map (GenusTwo.boundaryPoint z) = x :=
    congrArg Subtype.val ((bdryHomeo P).apply_symm_apply ⟨x, hxfront⟩)
  let g := radialFiber P z
  let c := q.map ⟨0, by simp⟩
  have hg0 : g 0 = x := by
    change q.map (fiberDisk z 0) = x
    rw [fiberDisk_zero]
    exact hz
  have hg1 : g 1 = c := by
    change q.map (fiberDisk z 1) = c
    rw [fiberDisk_one]
  have hcI : c ∈ interior E := q.inside _ |>.mpr (by change ‖(0 : ℂ)‖ < 1; simp)
  have hxc : x ≠ c := by
    intro he
    rw [he] at hxfront
    exact hxfront.2 hcI
  obtain ⟨F, hFi, hF0, hFO, hFm, hFa, hFb⟩ := D.retained_corner hf hx
    (hO.inter (isClosed_singleton : IsClosed ({c} : Set Space)).isOpen_compl)
    ⟨hxO, by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hxc⟩
  have hfront : ∀ u, F u ∈ frontier E ↔ u.1.im = 0 := by
    intro u
    rw [hE]
    exact hFa u
  have hfinish : g 1 ∉ Set.range F := by
    rintro ⟨u, hu⟩
    exact (hFO (Set.mem_range_self u)).2 (Set.mem_singleton_iff.mpr (hu.trans hg1))
  obtain ⟨positive, Q, hQE, τ, hτ, e, he0, he1, he⟩ := half_window_with_proper_prefix
    hJ P hFi hfront g (radialFiber_injective P z) (hg0.trans hF0.symm) hfinish
    (radialFiber_inside P z)
  obtain ⟨f, hf0, _, hfe⟩ := legCurve_proper hJ hFi positive Q
  have hstart : f.param 0 = e.param 0 := by
    apply Q.chart.injective
    apply Subtype.ext
    exact (hf0.trans hF0).trans (he0.trans hg0).symm
  refine ⟨{
    disk := chartHalfDisk F positive
    patch := Q
    in_side := hQE
    in_open := ?_
    no_marks := chartHalfDisk_no_marks positive hFm
    beta := f
    fiber := e
    same_start := hstart
    start_point := hf0.trans hF0
    beta_exact := hfe.trans (legCurve_source_exact hFb positive)
    angle := z
    boundary_point := hz
    exit_time := τ
    exit_pos := hτ
    fiber_exact := he
    fiber_finish := he1 }⟩
  rintro y ⟨u, rfl⟩
  exact (hFO (Set.mem_range_self (halfEmbedding positive u))).1

theorem exists_loop_retained_fiberWindow (hJ : JordanSchoenflies) {β : Arc}
    {w : SegmentWitness β.1} {a : ProperArc} (D : HatcherSurgery.CutData w a)
    (hf : FiniteCrossings a.toArc β) (hloop : D.raw.first = D.raw.last)
    {x : Space} (hx : x ∈ D.retained) {O : Set Space} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ E : Set Space, ∃ P : DiskPatch E, frontier E = D.raw.carrier ∧
      Disjoint a.toArc.interior (interior E) ∧ Nonempty (FiberWindow P β x O) := by
  obtain ⟨E, ⟨P⟩, hE, hfree⟩ := D.exists_old_free_disk_side hJ hloop
  exact ⟨E, P, hE, hfree, exists_retained_fiberWindow hJ D hf P hE hx hO hxO⟩

theorem FiberWindow.prefix_alignment {E : Set Space} {P : DiskPatch E} {β : Arc}
    {x : Space} {O : Set Space} (W : FiberWindow P β x O)
    (hS : ProperDiskArcSchoenflies) (hA : DiskAlexander) :
    let j := fun z : ClosedDisc ↦ (W.patch.chart z).1
    ∃ H : AmbientIsotopy marks, (∀ t y, y ∉ W.disk → H.slice t y = y) ∧
      j '' (W.beta.param '' Set.Icc (0 : unitInterval) mid) ⊆
        H.slice 1 '' (j '' Set.range W.fiber.param) ∧
      (W.fiber.param 1 ≠ W.beta.param 1 →
        (H.slice 1 '' (j '' Set.range W.fiber.param)) ∩ (β.1 ∩ W.disk) =
          j '' (W.beta.param '' Set.Icc (0 : unitInterval) mid)) := by
  obtain ⟨H, hfix, hprefix, hmeet⟩ := Connection.ambient_align_to_proper_prefix
    hS hA W.patch W.no_marks W.beta W.fiber W.same_start
  refine ⟨H, hfix, hprefix, ?_⟩
  intro hne
  have he : (fun z : ClosedDisc ↦ (W.patch.chart z).1) '' Set.range W.beta.param =
      β.1 ∩ W.disk := by
    change (Subtype.val ∘ W.patch.chart) '' Set.range W.beta.param = _
    rw [Set.image_comp]
    exact W.beta_exact
  rw [← he]
  exact hmeet hne

end Topo.MarkedSphere.HatcherSurgery.HalfWindow
