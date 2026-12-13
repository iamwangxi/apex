import Topo.ArcSurgeryNonloopBoundary
import Topo.ArcSurgeryHalfWindowGlobal

/-! Actual retained windows for a boundary subarc with distinct marked ends. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery.Nonloop
open ClassicalInputs Topo.PLBigonSurgery JointMinimalPosition HalfWindow

/-- Preserve the relative neighborhood information used to build a half window. -/
theorem relative_neighborhood_of_half_side (hJ : JordanSchoenflies) {E : Set Space}
    (P : DiskPatch E) {F : C(GenusTwo.Disk, Space)} (hFi : Function.Injective F)
    (hfront : ∀ z, F z ∈ frontier E ↔ z.1.im = 0) (positive : Bool)
    (hDE : chartHalfDisk F positive ⊆ E) :
    ∃ U : Set Space, IsOpen U ∧ F ⟨0, by simp⟩ ∈ U ∧
      U ∩ E ⊆ chartHalfDisk F positive ∧
      U ∩ interior E ⊆ interior (chartHalfDisk F positive) := by
  obtain ⟨p, U, hU, h0U, hUD, hUI, hpDE⟩ :=
    chartHalfDisk_relative_neighborhood hJ P hFi hfront
  have hp : p = positive := by
    obtain ⟨q, hq⟩ := Connection.boundary_chart_side hJ P F hFi hfront
    have hside : ∀ b : Bool, chartHalfDisk F b ⊆ E → q = b := by
      intro b hb
      have hz : legDisk b mid ∈ closedHalf b := by
        constructor
        · rw [legDisk_norm]; norm_num [mid]
        · rw [legDisk_height]; norm_num [mid]
      have hyE : F (legDisk b mid) ∈ E := hb
        (chartHalfDisk_carrier F b ▸ Set.mem_image_of_mem F hz)
      have hyn : ‖(legDisk b mid).1‖ < 1 := by rw [legDisk_norm]; norm_num [mid]
      have hy := (hq (legDisk b mid) hyn).2.mp hyE
      cases q <;> cases b <;>
        first | rfl | norm_num [legDisk, scaledDisk, scaledComplex, axisDisk, mid] at hy
    exact (hside p hpDE).symm.trans (hside positive hDE)
  subst p
  exact ⟨U, hU, h0U, hUD, hUI⟩

structure RelativeFiberWindow {E : Set Space} (P : DiskPatch E) (β : Arc)
    (x : Space) (O : Set Space) extends FiberWindow P β x O where
  near : Set Space
  near_open : IsOpen near
  near_contains : x ∈ near
  near_in_open : near ⊆ O
  near_side : near ∩ E ⊆ disk
  near_inside : near ∩ interior E ⊆ interior disk

theorem exists_relative_retained_fiberWindow (hJ : JordanSchoenflies) {β : Arc}
    {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)
    (hf : FiniteCrossings a.toArc β) (hne : D.raw.first ≠ D.raw.last)
    {E : Set Space} (P : DiskPatch E) (hfront : D.raw.carrier ⊆ frontier E)
    {x : Space} (hx : x ∈ D.retained)
    {O : Set Space} (hO : IsOpen O) (hxO : x ∈ O) :
    Nonempty (RelativeFiberWindow P β x O) := by
  have hxraw : x ∈ D.raw.carrier \ marks := ⟨D.back_subset_raw hx.1.1.1, hx.1.1.2⟩
  have hxfront : x ∈ frontier E := hfront hxraw.1
  obtain ⟨N, hN, hxN, hlocal⟩ := boundary_subarc_neighborhood P D.raw hne hfront hxraw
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
    ((hO.inter hN).inter (isClosed_singleton : IsClosed ({c} : Set Space)).isOpen_compl)
    ⟨⟨hxO, hxN⟩, by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hxc⟩
  have hFfront : ∀ u, F u ∈ frontier E ↔ u.1.im = 0 := by
    intro u
    have huN : F u ∈ N := (hFO (Set.mem_range_self u)).1.2
    constructor
    · intro hu
      exact (hFa u).mp ((hlocal ▸ (show F u ∈ frontier E ∩ N from ⟨hu, huN⟩)).1)
    · intro hu
      exact hfront ((hFa u).mpr hu)
  have hfinish : g 1 ∉ Set.range F := by
    rintro ⟨u, hu⟩
    exact (hFO (Set.mem_range_self u)).2 (Set.mem_singleton_iff.mpr (hu.trans hg1))
  obtain ⟨positive, Q, hQE, τ, hτ, e, he0, he1, he⟩ := half_window_with_proper_prefix
    hJ P hFi hFfront g (radialFiber_injective P z) (hg0.trans hF0.symm) hfinish
    (radialFiber_inside P z)
  obtain ⟨R, hR, h0R, hRD, hRI⟩ :=
    relative_neighborhood_of_half_side hJ P hFi hFfront positive hQE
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
    fiber_finish := he1
    near := R ∩ O
    near_open := hR.inter hO
    near_contains := ⟨hF0 ▸ h0R, hxO⟩
    near_in_open := Set.inter_subset_right
    near_side := fun _ hx ↦ hRD ⟨hx.1.1, hx.2⟩
    near_inside := fun _ hx ↦ hRI ⟨hx.1.1, hx.2⟩ }⟩
  rintro y ⟨u, rfl⟩
  exact (hFO (Set.mem_range_self (halfEmbedding positive u))).1.1

theorem exists_retained_fiberWindow (hJ : JordanSchoenflies) {β : Arc}
    {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)
    (hf : FiniteCrossings a.toArc β) (hne : D.raw.first ≠ D.raw.last)
    {E : Set Space} (P : DiskPatch E) (hfront : D.raw.carrier ⊆ frontier E)
    {x : Space} (hx : x ∈ D.retained)
    {O : Set Space} (hO : IsOpen O) (hxO : x ∈ O) : Nonempty (FiberWindow P β x O) := by
  obtain ⟨W⟩ := exists_relative_retained_fiberWindow hJ D hf hne P hfront hx hO hxO
  exact ⟨W.toFiberWindow⟩

theorem exists_disjoint_retained_windows (hJ : JordanSchoenflies) {β : Arc}
    {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)
    (hf : FiniteCrossings a.toArc β) (hne : D.raw.first ≠ D.raw.last)
    {E : Set Space} (P : DiskPatch E) (hfront : D.raw.carrier ⊆ frontier E)
    {O : Set Space} (hO : IsOpen O) (hcover : D.retained ⊆ O) :
    Nonempty (DisjointFiberWindows P β D.retained O) := by
  have hfin := D.retained_finite (β := β) hf
  obtain ⟨V, hV, hsep⟩ := hfin.t2_separation
  let U := fun x ↦ V x ∩ O
  have hW : ∀ x : D.retained, Nonempty (FiberWindow P β x.1 (U x.1)) := by
    intro x
    exact exists_retained_fiberWindow hJ D hf hne P hfront x.2 ((hV x.1).2.inter hO)
      ⟨(hV x.1).1, hcover x.2⟩
  let W := fun x : D.retained ↦ Classical.choice (hW x)
  refine ⟨{
    finite := hfin
    neighborhood := U
    neighborhood_open := fun x ↦ (hV x).2.inter hO
    neighborhood_contains := fun x hx ↦ ⟨(hV x).1, hcover hx⟩
    neighborhood_subset := fun _ _ hx ↦ hx.2
    window := W
    disjoint := ?_ }⟩
  intro x y hxy
  exact (hsep x.2 y.2 (fun he ↦ hxy (Subtype.ext he))).mono
    (fun z hz ↦ ((W x).in_open hz).1) (fun z hz ↦ ((W y).in_open hz).1)

theorem exists_cut_avoiding_retained_windows (hJ : JordanSchoenflies) {β : Arc}
    {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)
    (hf : FiniteCrossings a.toArc β) (hne : D.raw.first ≠ D.raw.last)
    {E : Set Space} (P : DiskPatch E) (hfront : D.raw.carrier ⊆ frontier E) :
    Nonempty (DisjointFiberWindows P β D.retained ({w.param D.time}ᶜ)) := by
  apply exists_disjoint_retained_windows hJ D hf hne P hfront isClosed_singleton.isOpen_compl
  intro x hx
  exact hx.2

end Topo.MarkedSphere.HatcherSurgery.Nonloop
