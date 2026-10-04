import Topo.ArcSurgerySideStraight

/-! Complete physical local disk-side data along raw, and a finite cover.
These results do not assert a global disk before its seams are constructed. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.Global
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery

/-- A straight chart supplies a genuine old-free half-disk whenever the
old arc in the chart is contained in the horizontal raw axis. -/
theorem side_of_straight_chart (hJ : JordanSchoenflies) (a : ProperArc)
    {R O : Set Space} {x : Space} (F : C(GenusTwo.Disk, Space))
    (hFi : Function.Injective F) (hF0 : F ⟨0, by simp⟩ = x) (hFO : Set.range F ⊆ O)
    (hFR : ∀ z, F z ∈ R ↔ z.1.im = 0) (hOld : a.carrier ∩ Set.range F ⊆ R) :
    ∃ K : Set Space, ∃ _P : DiskPatch K, ∃ U : Set Space,
      IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ K ⊆ O ∧ R ∩ U ⊆ frontier K ∧
      Disjoint a.toArc.interior (interior K) := by
  obtain ⟨P⟩ := HalfWindow.chartHalfDisk_patch hJ hFi true
  let U := F '' {z : GenusTwo.Disk | ‖z.1‖ < 1 / 2}
  have hKF : HalfWindow.chartHalfDisk F true ⊆ Set.range F := by
    rw [HalfWindow.chartHalfDisk_carrier]
    rintro y ⟨z, _, rfl⟩
    exact Set.mem_range_self z
  refine ⟨HalfWindow.chartHalfDisk F true, P, U, HalfWindow.small_round_image_open hJ hFi,
    ⟨⟨0, by simp⟩, by simp, hF0⟩,
    (by rintro y ⟨z, _, rfl⟩; exact hFO (Set.mem_range_self z)),
    fun y hy ↦ hFO (hKF hy), ?_, ?_⟩
  · rintro y ⟨hyR, z, hz, rfl⟩
    rw [HalfWindow.chartHalfDisk_frontier hJ hFi]
    have him := (hFR z).mp hyR
    refine ⟨z, ⟨hz.le, ?_, ?_⟩, rfl⟩
    · simp [HalfWindow.height, him]
    · exact Or.inr (by simp [HalfWindow.height, him])
  · rw [HalfWindow.chartHalfDisk_inside hJ hFi]
    apply Set.disjoint_left.mpr
    rintro y hy ⟨z, hz, rfl⟩
    have him := (hFR z).mp (hOld ⟨hy.1, Set.mem_range_self z⟩)
    have hh : 0 < z.1.im := hz.2
    exact hh.ne' him

variable {β : Arc} {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)

/-- The old/raw equality on the interior of back is independent of beta
crossings. The cut point and marked end are the only excluded points. -/
theorem back_local_eq {x : Space} (hx : x ∈ Set.range D.back) (hxm : x ∉ marks)
    (hxcut : x ≠ w.param D.time) :
    ∃ N : Set Space, IsOpen N ∧ x ∈ N ∧ D.raw.carrier ∩ N = a.carrier ∩ N := by
  obtain ⟨u, hu⟩ := hx
  have hu0 : u ≠ 0 := by
    intro he
    apply hxcut
    rw [← hu, he]
    change a.param (affI D.oldTime 0 0) = w.param D.time
    rw [affI_zero, D.hit]
  have hu1 : u ≠ 1 := by
    intro he
    exact hxm (by rw [← hu, he, D.back_finish]; exact Set.mem_range_self _)
  have hulo : 0 < u := lt_of_le_of_ne u.2.1 (Ne.symm hu0)
  have huhi : u < 1 := lt_of_le_of_ne u.2.2 hu1
  have hbOld : Set.range D.back ⊆ a.toArc.1 := by
    rintro y ⟨v, hv⟩
    exact ⟨affI D.oldTime 0 v, hv⟩
  have hbRaw : Set.range D.back ⊆ D.raw.toArc.1 := by
    change Set.range D.back ⊆ D.raw.carrier
    rw [D.raw_carrier]
    exact Set.subset_union_right
  obtain ⟨N₀, hN₀, hx₀, hsub₀⟩ := local_arc_nbhd a.toArc D.back_injective hbOld hulo huhi
  obtain ⟨N₁, hN₁, hx₁, hsub₁⟩ := local_arc_nbhd D.raw.toArc D.back_injective hbRaw hulo huhi
  refine ⟨N₀ ∩ N₁, hN₀.inter hN₁, hu ▸ ⟨hx₀, hx₁⟩, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hyN⟩
    exact ⟨hbOld (hsub₁ ⟨hy, hyN.2⟩), hyN⟩
  · rintro ⟨hy, hyN⟩
    exact ⟨hbRaw (hsub₀ ⟨hy, hyN.1⟩), hyN⟩

/-- Every physical raw point has an arbitrarily small actual disk side
avoiding the old interior, including every interior point of both halves. -/
theorem exists_local_side (ht : RelativeTameness) (hJ : JordanSchoenflies)
    (hf : FiniteCrossings a.toArc β) (hne : D.raw.first ≠ D.raw.last)
    {x : Space} (hx : x ∈ D.raw.carrier) {O : Set Space} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ K : Set Space, ∃ _P : DiskPatch K, ∃ U : Set Space,
      IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ K ⊆ O ∧ D.raw.carrier ∩ U ⊆ frontier K ∧
      Disjoint a.toArc.interior (interior K) := by
  by_cases hxm : x ∈ marks
  · have hxends : x = mark w.first ∨ x = mark a.first := by
      obtain ⟨u, hu⟩ := hx
      by_cases hu0 : u = 0
      · exact Or.inl (hu.symm.trans (hu0 ▸ D.raw.start))
      by_cases hu1 : u = 1
      · exact Or.inr (hu.symm.trans (hu1 ▸ D.raw.finish))
      exact False.elim (D.raw.avoids u hu0 hu1 (hu.symm ▸ hxm))
    exact D.exists_small_raw_endpoint_patch ht hJ hne hxends hO hxO
  by_cases hxcut : x = w.param D.time
  · subst x
    obtain ⟨K, P, U, hU, hxU, hUO, hKO, _, hfr, hfree⟩ := D.exists_raw_corner_patch hJ hf hO hxO
    exact ⟨K, P, U, hU, hxU, hUO, hKO, hfr, hfree⟩
  have hxraw : x ∈ D.raw.toArc.interior := ⟨hx, hxm⟩
  by_cases hxold : x ∈ a.carrier
  · have hback : x ∈ Set.range D.back := by
      have he : x ∈ D.raw.carrier ∩ a.toArc.interior := ⟨hx, hxold, hxm⟩
      rw [D.raw_old_interior] at he
      exact he.1
    obtain ⟨N, hN, hxN, hEq⟩ := back_local_eq D hback hxm hxcut
    obtain ⟨F, hFi, hF0, hFO, hFa⟩ := Straight.exists_chart ht D.raw.toArc hxraw
      (hO.inter hN) ⟨hxO, hxN⟩
    apply side_of_straight_chart hJ a F hFi hF0 (fun y hy ↦ (hFO hy).1) hFa
    intro y hy
    have hr : y ∈ D.raw.carrier ∩ N := hEq.symm ▸ ⟨hy.1, (hFO hy.2).2⟩
    exact hr.1
  · have haC : IsClosed a.carrier := (isCompact_range a.param.continuous).isClosed
    obtain ⟨F, hFi, hF0, hFO, hFa⟩ := Straight.exists_chart ht D.raw.toArc hxraw
      (hO.inter haC.isOpen_compl) ⟨hxO, hxold⟩
    apply side_of_straight_chart hJ a F hFi hF0 (fun y hy ↦ (hFO hy).1) hFa
    intro y hy
    exact False.elim ((hFO hy.2).2 hy.1)

/-- An exhibited local disk, with its physical boundary inclusion. -/
structure SideAt (R A : Set Space) (x : Space) where
  disk : Set Space
  patch : DiskPatch disk
  neighborhood : Set Space
  open_neighborhood : IsOpen neighborhood
  mem_neighborhood : x ∈ neighborhood
  boundary : R ∩ neighborhood ⊆ frontier disk
  avoids : Disjoint A (interior disk)

/-- Compactness supplies a finite actual local cover of the complete raw.
No coorientation or seam conclusion is inserted into this certificate. -/
theorem exists_finite_side_cover (ht : RelativeTameness) (hJ : JordanSchoenflies)
    (hf : FiniteCrossings a.toArc β) (hne : D.raw.first ≠ D.raw.last) :
    ∃ p : ∀ x : D.raw.carrier, SideAt D.raw.carrier a.toArc.interior x.1,
      ∃ s : Finset D.raw.carrier, D.raw.carrier ⊆ ⋃ x ∈ s, (p x).neighborhood := by
  classical
  have hall : ∀ x : D.raw.carrier, Nonempty (SideAt D.raw.carrier a.toArc.interior x.1) := by
    intro x
    obtain ⟨K, P, U, hU, hxU, _, _, hfront, hfree⟩ :=
      exists_local_side D ht hJ hf hne x.2 isOpen_univ (Set.mem_univ _)
    exact ⟨⟨K, P, U, hU, hxU, hfront, hfree⟩⟩
  let p := fun x : D.raw.carrier ↦ Classical.choice (hall x)
  have hcover : D.raw.carrier ⊆ ⋃ x, (p x).neighborhood := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, (p ⟨x, hx⟩).mem_neighborhood⟩
  obtain ⟨s, hs⟩ := (isCompact_range D.raw.param.continuous).elim_finite_subcover
    (fun x ↦ (p x).neighborhood) (fun x ↦ (p x).open_neighborhood) hcover
  exact ⟨p, s, hs⟩

end Topo.MarkedSphere.ArcSurgeryTaskSide.Global
