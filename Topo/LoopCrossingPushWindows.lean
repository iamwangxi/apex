import Topo.LoopCrossingPushGerm

/-! Retained windows with the disk-side relative neighborhood kept explicit. -/

noncomputable section
open Set Topology
namespace Topo.MarkedSphere.LoopCrossingPush
open ClassicalInputs Topo.PLBigonSurgery JointMinimalPosition HatcherSurgery HatcherSurgery.HalfWindow

theorem exists_relative_retained_fiberWindow (hJ : JordanSchoenflies) {β : Arc}
    {w : SegmentWitness β.1} {a : ProperArc} (D : HatcherSurgery.CutData w a)
    (hf : FiniteCrossings a.toArc β) {E : Set Space} (P : DiskPatch E)
    (hE : frontier E = D.raw.carrier) {x : Space} (hx : x ∈ D.retained)
    {O : Set Space} (hO : IsOpen O) (hxO : x ∈ O) : ∃ W : FiberWindow P β x O,
      ∃ U : Set Space, IsOpen U ∧ x ∈ U ∧ U ∩ E ⊆ W.disk := by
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
  have hstart : g 0 = F ⟨0, by simp⟩ := hg0.trans hF0.symm
  obtain ⟨positive, U, hU, h0U, hUD, hUI, hQE⟩ :=
    chartHalfDisk_relative_neighborhood hJ P hFi hfront
  obtain ⟨Q⟩ := chartHalfDisk_patch hJ hFi positive
  have h0 : g 0 ∈ frontier (chartHalfDisk F positive) :=
    hstart ▸ chartHalfDisk_center_frontier hJ hFi positive
  have h1 : g 1 ∉ chartHalfDisk F positive := by
    rintro ⟨v, hv⟩
    exact hfinish ⟨halfEmbedding positive v, hv⟩
  obtain ⟨τ, hτ, e, he0, he1, he⟩ := proper_prefix_of_entry Q g
    (radialFiber_injective P z) h0 h1
    (entry_from_relative_neighborhood g hU (hstart ▸ h0U) hUI (radialFiber_inside P z))
  obtain ⟨f, hf0, _, hfe⟩ := legCurve_proper hJ hFi positive Q
  have hstart : f.param 0 = e.param 0 := by
    apply Q.chart.injective
    apply Subtype.ext
    exact (hf0.trans hF0).trans (he0.trans hg0).symm
  have hinOpen : chartHalfDisk F positive ⊆ O := by
    rintro y ⟨u, rfl⟩
    exact (hFO (Set.mem_range_self (halfEmbedding positive u))).1
  let W : FiberWindow P β x O := {
    disk := chartHalfDisk F positive
    patch := Q
    in_side := hQE
    in_open := hinOpen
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
    fiber_finish := he1 }
  exact ⟨W, U, hU, hF0 ▸ h0U, hUD⟩

theorem exists_relative_disjoint_retained_windows (hJ : JordanSchoenflies) {β : Arc}
    {w : SegmentWitness β.1} {a : ProperArc} (D : HatcherSurgery.CutData w a)
    (hf : FiniteCrossings a.toArc β) {E : Set Space} (P : DiskPatch E)
    (hE : frontier E = D.raw.carrier) {O : Set Space} (hO : IsOpen O)
    (hcover : D.retained ⊆ O) :
    ∃ W : DisjointFiberWindows P β D.retained O,
      ∀ i : D.retained, ∃ U : Set Space,
        IsOpen U ∧ i.1 ∈ U ∧ U ∩ E ⊆ (W.window i).disk := by
  classical
  have hfin := D.retained_finite (β := β) hf
  obtain ⟨V, hV, hsep⟩ := hfin.t2_separation
  let N := fun x ↦ V x ∩ O
  have hW : ∀ x : D.retained, ∃ W : FiberWindow P β x.1 (N x.1),
      ∃ U : Set Space, IsOpen U ∧ x.1 ∈ U ∧ U ∩ E ⊆ W.disk := by
    intro x
    exact exists_relative_retained_fiberWindow hJ D hf P hE x.2
      ((hV x.1).2.inter hO) ⟨(hV x.1).1, hcover x.2⟩
  choose W U hU hxU hUE using hW
  let W' : DisjointFiberWindows P β D.retained O := {
    finite := hfin
    neighborhood := N
    neighborhood_open := fun x ↦ (hV x).2.inter hO
    neighborhood_contains := fun x hx ↦ ⟨(hV x).1, hcover hx⟩
    neighborhood_subset := fun _ _ hx ↦ hx.2
    window := W
    disjoint := by
      intro x y hxy
      exact (hsep x.2 y.2 (fun he ↦ hxy (Subtype.ext he))).mono
        (fun z hz ↦ ((W x).in_open hz).1) (fun z hz ↦ ((W y).in_open hz).1) }
  exact ⟨W', fun i ↦ ⟨U i, hU i, hxU i, hUE i⟩⟩

end Topo.MarkedSphere.LoopCrossingPush
