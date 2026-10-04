import Topo.ArcSurgeryNonloopWindows

/-! Relative retained neighborhoods and a normalization preserving every
actual window and the given disk side. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery.Nonloop
open ClassicalInputs Topo.PLBigonSurgery JointMinimalPosition HalfWindow

theorem exists_relative_disjoint_retained_windows (hJ : JordanSchoenflies) {β : Arc}
    {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)
    (hf : FiniteCrossings a.toArc β) (hne : D.raw.first ≠ D.raw.last)
    {E : Set Space} (P : DiskPatch E) (hfront : D.raw.carrier ⊆ frontier E)
    {O : Set Space} (hO : IsOpen O) (hcover : D.retained ⊆ O) :
    ∃ W : DisjointFiberWindows P β D.retained O,
    ∃ N : D.retained → Set Space, ∀ i,
      IsOpen (N i) ∧ i.1 ∈ N i ∧ N i ⊆ O ∧
      N i ∩ E ⊆ (W.window i).disk ∧
      N i ∩ interior E ⊆ interior (W.window i).disk := by
  have hfin := D.retained_finite (β := β) hf
  obtain ⟨V, hV, hsep⟩ := hfin.t2_separation
  let U := fun x ↦ V x ∩ O
  have hW : ∀ x : D.retained, Nonempty (RelativeFiberWindow P β x.1 (U x.1)) := by
    intro x
    exact exists_relative_retained_fiberWindow hJ D hf hne P hfront x.2
      ((hV x.1).2.inter hO) ⟨(hV x.1).1, hcover x.2⟩
  let R := fun x : D.retained ↦ Classical.choice (hW x)
  let W : DisjointFiberWindows P β D.retained O := {
    finite := hfin
    neighborhood := U
    neighborhood_open := fun x ↦ (hV x).2.inter hO
    neighborhood_contains := fun x hx ↦ ⟨(hV x).1, hcover hx⟩
    neighborhood_subset := fun _ _ hx ↦ hx.2
    window := fun x ↦ (R x).toFiberWindow
    disjoint := by
      intro x y hxy
      exact (hsep x.2 y.2 (fun he ↦ hxy (Subtype.ext he))).mono
        (fun z hz ↦ ((R x).in_open hz).1) (fun z hz ↦ ((R y).in_open hz).1) }
  exact ⟨W, fun i ↦ (R i).near, fun i ↦
    ⟨(R i).near_open, (R i).near_contains,
      (R i).near_in_open.trans Set.inter_subset_right, (R i).near_side, (R i).near_inside⟩⟩

theorem supported_slice_mem_iff {D : Set Space} (H : AmbientIsotopy marks)
    (hfix : ∀ t x, x ∉ D → H.slice t x = x) (t : unitInterval) (x : Space) :
    H.slice t x ∈ D ↔ x ∈ D := by
  constructor
  · intro hx
    by_contra hn
    exact hn ((hfix t x hn) ▸ hx)
  · exact supported_slice_mem H hfix t

theorem normalization_preserving_windows {E : Set Space} {P : DiskPatch E}
    {β : Arc} {points O : Set Space} (W : DisjointFiberWindows P β points O)
    (hS : ProperDiskArcSchoenflies) (hA : DiskAlexander) :
    ∃ K : AmbientIsotopy marks, ∃ τ : points → unitInterval,
      (∀ i, 0 < τ i ∧ (τ i = mid ∨ τ i = 1)) ∧
      (∀ t y, y ∉ ⋃ i : points, (W.window i).disk → K.slice t y = y) ∧
      (∀ t y, y ∈ frontier E → K.slice t y = y) ∧
      (∀ t i y, K.slice t y ∈ (W.window i).disk ↔ y ∈ (W.window i).disk) ∧
      (∀ t y, K.slice t y ∈ E ↔ y ∈ E) ∧
      ∀ i : points, let V := W.window i
        let j := fun z : ClosedDisc ↦ (V.patch.chart z).1
        j '' (V.beta.param '' Set.Icc (0 : unitInterval) (τ i)) ⊆
          K.slice 1 '' (j '' Set.range V.fiber.param) ∧
        (K.slice 1 '' (j '' Set.range V.fiber.param)) ∩ (β.1 ∩ V.disk) =
          j '' (V.beta.param '' Set.Icc (0 : unitInterval) (τ i)) := by
  classical
  let : Fintype points := W.finite.fintype
  have hn := fun i : points ↦ (W.window i).normalization hS hA
  choose H τ hpos hcases hout hboundary hraw hprefix hmeet using hn
  let disks := fun i : points ↦ (W.window i).disk
  obtain ⟨K, hsupport, hlocal⟩ := compose_disjoint_isotopies disks H hout W.disjoint Finset.univ
  have hsupport' : ∀ t y, y ∉ ⋃ i : points, disks i → K.slice t y = y := by
    intro t y hy
    apply hsupport t y
    simpa only [diskUnion, Finset.mem_univ, Set.iUnion_true] using hy
  have hEfix : ∀ t y, y ∉ E → K.slice t y = y := by
    intro t y hy
    apply hsupport' t y
    intro hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    exact hy ((W.window i).in_side hi)
  refine ⟨K, τ, fun i ↦ ⟨hpos i, hcases i⟩, hsupport', ?_, ?_,
    supported_slice_mem_iff K hEfix, ?_⟩
  · intro t y hy
    by_cases hym : y ∈ diskUnion disks Finset.univ
    · obtain ⟨i, _, hyi⟩ := (mem_diskUnion disks Finset.univ y).mp hym
      rw [hlocal i (Finset.mem_univ _) t y hyi]
      exact hraw i t y hy
    · exact hsupport t y hym
  · intro t i y
    constructor
    · intro hy
      let z := (H i).slice t |>.symm (K.slice t y)
      have hzD : z ∈ disks i := (supported_slice_mem_iff (H i) (hout i) t z).mp
        (by simpa only [z, Homeomorph.apply_symm_apply] using hy)
      have hzy : K.slice t z = K.slice t y :=
        (hlocal i (Finset.mem_univ _) t z hzD).trans ((H i).slice t |>.apply_symm_apply _)
      exact K.slice t |>.injective hzy ▸ hzD
    · intro hy
      rw [hlocal i (Finset.mem_univ _) t y hy]
      exact supported_slice_mem (H i) (hout i) t hy
  · intro i
    have himage : K.slice 1 '' ((fun z : ClosedDisc ↦ ((W.window i).patch.chart z).1) ''
        Set.range (W.window i).fiber.param) =
        (H i).slice 1 '' ((fun z : ClosedDisc ↦ ((W.window i).patch.chart z).1) ''
          Set.range (W.window i).fiber.param) := by
      apply Set.image_congr
      rintro y ⟨z, _, rfl⟩
      exact hlocal i (Finset.mem_univ _) 1 _ ((W.window i).patch.chart z).2
    dsimp only
    rw [himage]
    exact ⟨hprefix i, hmeet i⟩

end Topo.MarkedSphere.HatcherSurgery.Nonloop
