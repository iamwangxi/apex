import Topo.SurgerySpecifications
import Topo.ArcSurgeryTaskSideEndpoints
import Topo.ArcSurgeryTaskSideCap

/-! Geometric preparation for the frozen non-loop disk-side task.
The unused old half is kept as an actual compact embedded interval.
No disk-side existence proposition is taken as an input here. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery
open ClassicalInputs JointMinimalPosition Topo.PLBigonSurgery

namespace CutData
variable {Z : Set Space} {w : SegmentWitness Z} {a : ProperArc} (D : CutData w a)

/-- The remaining old half, with its physical first-crossing endpoint. -/
def forward : C(unitInterval, Space) := D.reverse.back

theorem forward_apply (s : unitInterval) :
    D.forward s = a.param (affI D.oldTime 1 s) := D.forward_back s

theorem forward_injective : Function.Injective D.forward := D.reverse.back_injective

theorem forward_start : D.forward 0 = w.param D.time := by
  rw [D.forward_apply, affI_zero, D.hit]

theorem forward_finish : D.forward 1 = mark a.last := by
  rw [D.forward_apply, affI_one, a.finish]

theorem forward_range : Set.range D.forward = a.param '' Set.Icc D.oldTime 1 := by
  apply Set.Subset.antisymm
  · rintro x ⟨s, rfl⟩
    exact ⟨affI D.oldTime 1 s, affI_mem_Icc D.oldTime_lt_one.le s, D.forward_apply s |>.symm⟩
  · rintro x ⟨s, hs, rfl⟩
    obtain ⟨t, ht⟩ := affI_surj D.oldTime_lt_one hs
    exact ⟨t, by rw [D.forward_apply, ht]⟩

theorem forward_closed : IsClosed (Set.range D.forward) :=
  (D.forward.continuous.isClosedEmbedding D.forward_injective).isClosed_range

theorem back_range : Set.range D.back = a.param '' Set.Icc 0 D.oldTime := by
  apply Set.Subset.antisymm
  · rintro x ⟨s, rfl⟩
    refine ⟨affI D.oldTime 0 s, ?_, rfl⟩
    rw [affI_symm]
    exact affI_mem_Icc D.oldTime_pos.le (unitInterval.symm s)
  · rintro x ⟨s, hs, rfl⟩
    obtain ⟨t, ht⟩ := affI_surj D.oldTime_pos hs
    refine ⟨unitInterval.symm t, ?_⟩
    change a.param (affI D.oldTime 0 (unitInterval.symm t)) = a.param s
    rw [affI_symm, unitInterval.symm_symm, ht]

theorem stem_range : Set.range D.stem = w.param '' Set.Icc 0 D.time := by
  apply Set.Subset.antisymm
  · rintro x ⟨s, rfl⟩
    exact ⟨affI 0 D.time s, affI_mem_Icc D.time_pos.le s, rfl⟩
  · rintro x ⟨s, hs, rfl⟩
    obtain ⟨t, ht⟩ := affI_surj D.time_pos hs
    exact ⟨t, by change w.param (affI 0 D.time t) = w.param s; rw [ht]⟩

theorem old_carrier_split : a.carrier = Set.range D.back ∪ Set.range D.forward := by
  rw [D.back_range, D.forward_range, ← Set.image_union]
  apply Set.Subset.antisymm
  · rintro x ⟨s, rfl⟩
    refine ⟨s, ?_, rfl⟩
    rcases le_total s D.oldTime with hs | hs
    · exact Or.inl ⟨s.2.1, hs⟩
    · exact Or.inr ⟨hs, s.2.2⟩
  · rintro x ⟨s, _, rfl⟩
    exact Set.mem_range_self s

theorem closure_forwardInterior : closure D.forwardInterior = Set.range D.forward := by
  apply Set.Subset.antisymm
  · apply D.forward_closed.closure_subset_iff.mpr
    rw [D.forward_range]
    exact Set.image_mono (fun _ hs ↦ ⟨hs.1.le, hs.2.le⟩)
  · rw [D.forward_range, ← closure_Ioo D.oldTime_lt_one.ne]
    exact image_closure_subset_closure_image a.param.continuous

theorem stem_back_meet (hne : D.raw.first ≠ D.raw.last) :
    Set.range D.stem ∩ Set.range D.back = {w.param D.time} := by
  apply Set.Subset.antisymm
  · rintro x ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    rcases D.stem_back_parameters s t (hs.trans ht.symm) with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    · exact Set.mem_singleton_iff.mpr (hs.symm.trans (by
        change w.param (affI 0 D.time 1) = w.param D.time
        rw [affI_one]))
    · have he : w.first = a.first := mark_injective
        (D.stem_start.symm.trans ((hs.trans ht.symm).trans D.back_finish))
      exact False.elim (hne he)
  · rintro x rfl
    exact ⟨⟨1, by change w.param (affI 0 D.time 1) = _; rw [affI_one]⟩,
      ⟨0, by change a.param (affI D.oldTime 0 0) = _; rw [affI_zero, D.hit]⟩⟩

theorem stem_forward_parameters (s t : unitInterval) (h : D.stem s = D.forward t) :
    (s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 1) :=
  D.reverse.stem_back_parameters s t h

theorem back_forward_parameters (s t : unitInterval) (h : D.back s = D.forward t) :
    (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1 ∧ a.first = a.last) := by
  change a.param (affI D.oldTime 0 s) = D.forward t at h
  rw [D.forward_apply] at h
  rcases a.simple _ _ h with he | ⟨he0, he1⟩ | ⟨he1, he0⟩
  · have hb := affI_mem_Icc D.oldTime_pos.le (unitInterval.symm s)
    rw [← affI_symm] at hb
    have hf := affI_mem_Icc D.oldTime_lt_one.le t
    have he' : affI D.oldTime 0 s = D.oldTime := le_antisymm hb.2 (he ▸ hf.1)
    left
    refine ⟨affI_injective_of_ne D.oldTime_zero (he'.trans (affI_zero _ _).symm), ?_⟩
    exact affI_injective D.oldTime_lt_one (he.symm.trans (he'.trans (affI_zero _ _).symm))
  · right
    refine ⟨affI_injective_of_ne D.oldTime_zero (he0.trans (affI_one _ _).symm),
      affI_injective D.oldTime_lt_one (he1.trans (affI_one _ _).symm), ?_⟩
    exact mark_injective (a.start.symm.trans (he0 ▸ he1 ▸ h |>.trans a.finish))
  · have hb := affI_mem_Icc D.oldTime_pos.le (unitInterval.symm s)
    rw [← affI_symm] at hb
    exact False.elim (D.oldTime_lt_one.not_ge (he1 ▸ hb.2))

/-- Every contact of the closed remaining half with raw is one of the
crossing or the two raw ends; extra contacts have exact endpoint labels. -/
theorem forward_raw_contacts {x : Space} (hx : x ∈ Set.range D.forward ∩ D.raw.carrier) :
    x = w.param D.time ∨
      (x = mark w.first ∧ w.first = a.last) ∨
      (x = mark a.first ∧ a.first = a.last) := by
  obtain ⟨⟨t, ht⟩, hraw⟩ := hx
  rw [D.raw_carrier] at hraw
  rcases hraw with ⟨s, hs⟩ | ⟨s, hs⟩
  · rcases D.stem_forward_parameters s t (hs.trans ht.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (ht.symm.trans D.forward_start)
    · exact Or.inr (Or.inl ⟨hs.symm.trans D.stem_start,
        mark_injective (D.stem_start.symm.trans ((hs.trans ht.symm).trans D.forward_finish))⟩)
  · rcases D.back_forward_parameters s t (hs.trans ht.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl, he⟩
    · exact Or.inl (ht.symm.trans D.forward_start)
    · exact Or.inr (Or.inr ⟨hs.symm.trans D.back_finish, he⟩)

theorem mem_forward_raw_iff (x : Space) :
    x ∈ Set.range D.forward ∩ D.raw.carrier ↔
      x = w.param D.time ∨
        (x = mark w.first ∧ w.first = a.last) ∨
        (x = mark a.first ∧ a.first = a.last) := by
  constructor
  · exact D.forward_raw_contacts
  · rintro (rfl | ⟨rfl, he⟩ | ⟨rfl, he⟩)
    · refine ⟨⟨0, D.forward_start⟩, ?_⟩
      rw [D.raw_carrier]
      exact Or.inr ⟨0, by change a.param (affI D.oldTime 0 0) = _; rw [affI_zero, D.hit]⟩
    · refine ⟨⟨1, by rw [D.forward_finish, he]⟩, ?_⟩
      rw [D.raw_carrier]
      exact Or.inl ⟨0, D.stem_start⟩
    · refine ⟨⟨1, by rw [D.forward_finish, he]⟩, ?_⟩
      rw [D.raw_carrier]
      exact Or.inr ⟨1, D.back_finish⟩

theorem forwardInterior_closure_contacts {x : Space}
    (hx : x ∈ closure D.forwardInterior ∩ D.raw.carrier) :
    x = w.param D.time ∨
      (x = mark w.first ∧ w.first = a.last) ∨
      (x = mark a.first ∧ a.first = a.last) := by
  rw [D.closure_forwardInterior] at hx
  exact D.forward_raw_contacts hx

/-- Raw meets the unmarked old arc precisely in the selected old half.
The shared endpoints never enter this equality. -/
theorem raw_old_interior :
    D.raw.carrier ∩ a.toArc.interior = Set.range D.back \ marks := by
  apply Set.Subset.antisymm
  · rintro x ⟨hr, ha, hm⟩
    refine ⟨?_, hm⟩
    rw [D.raw_carrier] at hr
    rcases hr with ⟨s, hs⟩ | hb
    · have he := D.stem_old_intersection (s := s) (hs.symm ▸ (show x ∈ a.carrier \ marks
        from ⟨ha, hm⟩))
      exact ⟨0, by
        change a.param (affI D.oldTime 0 0) = x
        rw [affI_zero, ← D.hit, ← he, hs]⟩
    · exact hb
  · rintro x ⟨⟨s, hs⟩, hm⟩
    refine ⟨?_, ?_, hm⟩
    · rw [D.raw_carrier]
      exact Or.inr ⟨s, hs⟩
    · exact ⟨affI D.oldTime 0 s, hs⟩

/-- Every unmarked raw point other than the cut has a genuine open
neighbourhood missing the entire closed remaining old half. -/
theorem exists_forward_free_neighborhood {x : Space} (hx : x ∈ D.raw.carrier)
    (hxm : x ∉ marks) (hxcut : x ≠ w.param D.time) :
    ∃ O : Set Space, IsOpen O ∧ x ∈ O ∧
      Disjoint O (closure D.forwardInterior) := by
  refine ⟨(Set.range D.forward)ᶜ, D.forward_closed.isOpen_compl, ?_, ?_⟩
  · intro hf
    rcases D.forward_raw_contacts ⟨hf, hx⟩ with he | ⟨he, _⟩ | ⟨he, _⟩
    · exact hxcut he
    · exact hxm (he ▸ Set.mem_range_self _)
    · exact hxm (he ▸ Set.mem_range_self _)
  · rw [D.closure_forwardInterior]
    exact Set.disjoint_left.mpr (fun _ hn hm ↦ hn hm)

/-- Once raw is on a exhibited disk boundary, only the remaining open old
half is responsible for the old-interior exclusion. -/
theorem old_free_iff_forward_free {E : Set Space}
    (hfront : D.raw.carrier ⊆ frontier E) :
    Disjoint a.toArc.interior (interior E) ↔
      Disjoint D.forwardInterior (interior E) := by
  constructor
  · intro hd
    apply hd.mono_left
    rintro x ⟨s, hs, rfl⟩
    exact ⟨Set.mem_range_self s, a.avoids s (ne_of_gt (D.oldTime_pos.trans hs.1))
      (ne_of_lt hs.2)⟩
  · intro hd
    apply Set.disjoint_left.mpr
    rintro x ⟨⟨s, rfl⟩, hm⟩ hx
    by_cases hs : s ≤ D.oldTime
    · have hb : a.param s ∈ Set.range D.back := by
        rw [D.back_range]
        exact ⟨s, ⟨s.2.1, hs⟩, rfl⟩
      have hr : a.param s ∈ D.raw.carrier := by
        rw [D.raw_carrier]
        exact Or.inr hb
      exact (hfront hr).2 hx
    · have hs1 : s < 1 := lt_of_le_of_ne s.2.2 (fun he ↦ hm (by
        rw [he, a.finish]
        exact Set.mem_range_self _))
      exact Set.disjoint_left.mp hd ⟨s, ⟨not_le.mp hs, hs1⟩, rfl⟩ hx

end CutData

namespace CutData
open ArcSurgeryTaskSide
variable {β : Arc} {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)

/-- A genuine small chart in which raw is exactly one horizontal and one
vertical half axis. It applies to both old endpoint configurations. -/
theorem exists_raw_corner_chart (hf : FiniteCrossings a.toArc β)
    {O : Set Space} (hO : IsOpen O) (hxO : w.param D.time ∈ O) :
    ∃ F : C(GenusTwo.Disk, Space), ∃ s t : ℝ,
      (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ Function.Injective F ∧
      F ⟨0, by simp⟩ = w.param D.time ∧ Set.range F ⊆ O ∧
      Disjoint (Set.range F) marks ∧
      (∀ z, F z ∈ a.carrier ↔ z.1.im = 0) ∧
      (∀ z, F z ∈ β.1 ↔ z.1.re = 0) ∧
      (∀ z, F z ∈ D.raw.carrier ↔
        (z.1.im = 0 ∧ 0 ≤ z.1.re * s) ∨ (z.1.re = 0 ∧ 0 ≤ z.1.im * t)) := by
  let r := affI D.oldTime 1 mid
  have hm0 : (0 : unitInterval) < mid := by change (0 : ℝ) < 1 / 2; norm_num
  have hm1 : mid < (1 : unitInterval) := by change (1 / 2 : ℝ) < 1; norm_num
  have hr := affI_lt D.oldTime_lt_one hm0 hm1
  have hr0 : 0 < r := D.oldTime_pos.trans hr.1
  let tail : Set Space := a.param '' Set.Icc r 1
  have htail : IsClosed tail := (isCompact_Icc.image a.param.continuous).isClosed
  have hxnot : w.param D.time ∉ tail := by
    rintro ⟨u, hu, hue⟩
    have heu : D.oldTime = u := proper_injective_at_interior a D.oldTime_zero D.oldTime_one
      (D.hit.symm.trans hue.symm)
    exact hr.1.not_ge (hu.1.trans_eq heu.symm)
  have hcross : w.param D.time ∈ a.toArc.interior ∩ β.interior := by
    have hm := w.avoids D.time D.time_zero D.time_one
    exact ⟨⟨⟨D.oldTime, D.hit.symm⟩, hm⟩, ⟨w.image.subset (Set.mem_range_self _), hm⟩⟩
  obtain ⟨F, hFi, hF0, hFO, hFm, hFa, hFb⟩ :=
    exists_corner_disc (hf.2 _ hcross) (hO.inter htail.isOpen_compl) ⟨hxO, hxnot⟩
  let e := Axes.initial a r
  have hei : Function.Injective e := Axes.initial_injective a hr0 hr.2
  have hFe : ∀ z, F z ∈ Set.range e ↔ z.1.im = 0 := by
    intro z
    constructor
    · rintro ⟨u, hu⟩
      exact (hFa z).mp ⟨affI 0 r u, hu⟩
    · intro hz
      obtain ⟨u, hu⟩ := (hFa z).mpr hz
      have hul : u < r := by
        by_contra hn
        exact (hFO (Set.mem_range_self z)).2 ⟨u, ⟨not_lt.mp hn, u.2.2⟩, hu⟩
      rw [show Set.range e = a.param '' Set.Icc 0 r from Axes.initial_range a hr0]
      exact ⟨u, ⟨u.2.1, hul.le⟩, hu⟩
  obtain ⟨τ, hτ⟩ := affI_surj hr0 ⟨D.oldTime.2.1, hr.1.le⟩
  have heτ : e τ = w.param D.time := by
    change a.param (affI 0 r τ) = _
    rw [hτ, D.hit]
  obtain ⟨s, hs, hback⟩ := Axes.horizontal_prefix_side e hei τ hFi (hF0.trans heτ.symm) hFe
  have hbackrange : e '' Set.Icc (0 : unitInterval) τ = Set.range D.back := by
    rw [Axes.initial_prefix_range a hr0, hτ, D.back_range]
  rw [hbackrange] at hback
  obtain ⟨positive, hstem⟩ := HalfWindow.stem_side_in_chart w D.time hFi hF0 hFb
  let t : ℝ := if positive then -1 else 1
  have ht : t = 1 ∨ t = -1 := by cases positive <;> simp [t]
  have hstem' : ∀ z : GenusTwo.Disk, z.1.re = 0 →
      (F z ∈ Set.range D.stem ↔ 0 ≤ z.1.im * t) := by
    intro z hz
    rw [D.stem_range, hstem z hz]
    cases positive <;> simp [t, HalfWindow.height]
  refine ⟨F, s, t, hs, ht, hFi, hF0, fun x hx ↦ (hFO hx).1, hFm, hFa, hFb, ?_⟩
  intro z
  rw [D.raw_carrier]
  constructor
  · rintro (hst | hbk)
    · have hzb : F z ∈ β.1 := by
        rw [D.stem_range] at hst
        obtain ⟨u, _, hu⟩ := hst
        exact w.image.subset ⟨u, hu⟩
      have hz := (hFb z).mp hzb
      exact Or.inr ⟨hz, (hstem' z hz).mp hst⟩
    · have hza : F z ∈ a.carrier := by
        obtain ⟨u, hu⟩ := hbk
        exact ⟨affI D.oldTime 0 u, hu⟩
      have hz := (hFa z).mp hza
      exact Or.inl ⟨hz, (hback z hz).mp hbk⟩
  · rintro (⟨hz, hh⟩ | ⟨hz, hh⟩)
    · exact Or.inr ((hback z hz).mpr hh)
    · exact Or.inl ((hstem' z hz).mpr hh)

/-- At the actual first crossing there is an old-free closed disk piece
whose frontier contains all raw points in a genuine open neighbourhood.
This is a local disk construction, not the global frozen specification. -/
theorem exists_raw_corner_patch (hJ : JordanSchoenflies) (hf : FiniteCrossings a.toArc β)
    {O : Set Space} (hO : IsOpen O) (hxO : w.param D.time ∈ O) :
    ∃ K : Set Space, ∃ _P : DiskPatch K, ∃ U : Set Space,
      IsOpen U ∧ w.param D.time ∈ U ∧ U ⊆ O ∧ K ⊆ O ∧
      Disjoint K marks ∧ D.raw.carrier ∩ U ⊆ frontier K ∧
      Disjoint a.toArc.interior (interior K) := by
  obtain ⟨F, s, t, hs, ht, hFi, hF0, hFO, hFm, hFa, _, hraw⟩ :=
    D.exists_raw_corner_chart hf hO hxO
  let ρ := reflDisk s t hs ht
  let F' := F.comp ρ
  have hF'i : Function.Injective F' := hFi.comp (reflDisk_injective hs ht)
  have hF'a : ∀ z, F' z ∈ a.carrier ↔ z.1.im = 0 := by
    intro z
    change F (ρ z) ∈ a.carrier ↔ _
    rw [hFa]
    change (reflC s t z.1).im = 0 ↔ _
    rw [reflC_im]
    rcases ht with rfl | rfl <;> simp
  obtain ⟨P⟩ := Quarter.disk_patch hJ hF'i
  let U := F '' {z : GenusTwo.Disk | ‖z.1‖ < 1 / 2}
  have hU : IsOpen U := HalfWindow.small_round_image_open hJ hFi
  have h0 : w.param D.time ∈ U := by
    exact ⟨⟨0, by simp⟩, by simp, hF0⟩
  have hKsub : Quarter.disk F' ⊆ Set.range F := by
    rw [Quarter.disk_carrier]
    rintro x ⟨z, _, rfl⟩
    exact Set.mem_range_self (ρ z)
  refine ⟨Quarter.disk F', P, U, hU, h0,
    (by rintro x ⟨z, _, rfl⟩; exact hFO (Set.mem_range_self z)),
    fun x hx ↦ hFO (hKsub hx), hFm.mono_left hKsub, ?_, Quarter.disk_old_free hJ hF'i hF'a⟩
  rintro x ⟨hxraw, z, hz, rfl⟩
  have hρn : ‖(ρ z).1‖ < 1 / 2 := by
    change ‖reflC s t z.1‖ < 1 / 2
    rw [reflC_norm hs ht]
    exact hz
  have hzraw := (hraw z).mp hxraw
  have hρq : ρ z ∈ Quarter.closedPiece := by
    refine ⟨hρn.le, ?_, ?_⟩
    · change 0 ≤ (reflC s t z.1).re
      rw [reflC_re]
      rcases hzraw with ⟨_, hh⟩ | ⟨he, _⟩
      · simpa only [mul_comm] using hh
      · rw [he, mul_zero]
    · change 0 ≤ (reflC s t z.1).im
      rw [reflC_im]
      rcases hzraw with ⟨he, _⟩ | ⟨_, hh⟩
      · rw [he, mul_zero]
      · simpa only [mul_comm] using hh
  have hρaxis : (ρ z).1.im = 0 ∨ (ρ z).1.re = 0 := by
    rcases hzraw with ⟨he, _⟩ | ⟨he, _⟩
    · left
      change (reflC s t z.1).im = 0
      rw [reflC_im, he, mul_zero]
    · right
      change (reflC s t z.1).re = 0
      rw [reflC_re, he, mul_zero]
  have hfront := Quarter.horizontal_vertical_frontier hJ hF'i hρq hρaxis
  change F (ρ (ρ z)) ∈ frontier (Quarter.disk F') at hfront
  rw [reflDisk_reflDisk hs ht] at hfront
  exact hfront

theorem first_not_back (hne : D.raw.first ≠ D.raw.last) : mark w.first ∉ Set.range D.back := by
  rintro ⟨u, hu⟩
  by_cases hu1 : u = 1
  · have he : a.first = w.first := mark_injective (by simpa [hu1, D.back_finish] using hu)
    exact hne he.symm
  · exact D.back_avoids u hu1 (hu ▸ Set.mem_range_self w.first)

theorem last_not_stem (hne : D.raw.first ≠ D.raw.last) : mark a.first ∉ Set.range D.stem := by
  rintro ⟨u, hu⟩
  by_cases hu0 : u = 0
  · have he : w.first = a.first := mark_injective (by simpa [hu0, D.stem_start] using hu)
    exact hne he
  · exact D.stem_avoids u hu0 (hu ▸ Set.mem_range_self a.first)

/-- At a shared raw start the opposite raw branch is an actual Jordan
curve. Its already-proved old-free disk supplies a local endpoint side. -/
theorem exists_shared_first_patch (hJ : JordanSchoenflies)
    (hne : D.raw.first ≠ D.raw.last) (hshared : w.first = a.last) :
    ∃ K : Set Space, ∃ _P : DiskPatch K, ∃ U : Set Space,
      IsOpen U ∧ mark w.first ∈ U ∧ D.raw.carrier ∩ U ⊆ frontier K ∧
      Disjoint a.toArc.interior (interior K) := by
  obtain ⟨K, ⟨P⟩, hfront, hfree⟩ := D.reverse.exists_old_free_disk_side hJ hshared
  have hb : IsClosed (Set.range D.back) :=
    (D.back.continuous.isClosedEmbedding D.back_injective).isClosed_range
  refine ⟨K, P, (Set.range D.back)ᶜ, hb.isOpen_compl, D.first_not_back hne, ?_, ?_⟩
  · rintro x ⟨hx, hn⟩
    rw [D.raw_carrier] at hx
    rcases hx with hs | hb
    · rw [hfront, D.reverse.raw_carrier]
      exact Or.inl hs
    · exact False.elim (hn hb)
  · change Disjoint (a.reverse.carrier \ marks) (interior K) at hfree
    rw [ProperArc.reverse_carrier] at hfree
    exact hfree

/-- At the old loop base either Jordan disk has an old-free interior;
the compact stem stays away from this distinct raw endpoint. -/
theorem exists_loop_last_patch (hJ : JordanSchoenflies)
    (hne : D.raw.first ≠ D.raw.last) (hloop : a.first = a.last) :
    ∃ K : Set Space, ∃ _P : DiskPatch K, ∃ U : Set Space,
      IsOpen U ∧ mark a.first ∈ U ∧ D.raw.carrier ∩ U ⊆ frontier K ∧
      Disjoint a.toArc.interior (interior K) := by
  let cw := a.circle hloop
  obtain ⟨J⟩ := hJ ⟨cw.param, cw.continuous⟩ cw.injective
  change JordanSides (Set.range cw.param) at J
  rw [cw.image] at J
  let K := closure (J.side false)
  have hfront : frontier K = a.carrier := J.legal_closedSide_frontier false
  have hs : IsClosed (Set.range D.stem) :=
    (D.stem.continuous.isClosedEmbedding D.stem_injective).isClosed_range
  refine ⟨K, J.legal_diskPatch false, (Set.range D.stem)ᶜ,
    hs.isOpen_compl, D.last_not_stem hne, ?_, ?_⟩
  · rintro x ⟨hx, hn⟩
    rw [D.raw_carrier] at hx
    rcases hx with hs | ⟨u, hu⟩
    · exact False.elim (hn hs)
    · rw [hfront]
      exact ⟨affI D.oldTime 0 u, hu⟩
  · apply Set.disjoint_left.mpr
    intro x hx hi
    exact ((hfront.symm ▸ hx.1 : x ∈ frontier K)).2 hi

/-- Both raw endpoints have actual old-free local disk pieces. The shared
start and the old loop base are handled without changing endpoint labels. -/
theorem exists_raw_endpoint_patches (ht : RelativeTameness) (hJ : JordanSchoenflies)
    (hne : D.raw.first ≠ D.raw.last) :
    (∃ K : Set Space, ∃ _P : DiskPatch K, ∃ U : Set Space,
      IsOpen U ∧ mark w.first ∈ U ∧ D.raw.carrier ∩ U ⊆ frontier K ∧
        Disjoint a.toArc.interior (interior K)) ∧
    (∃ K : Set Space, ∃ _P : DiskPatch K, ∃ U : Set Space,
      IsOpen U ∧ mark a.first ∈ U ∧ D.raw.carrier ∩ U ⊆ frontier K ∧
        Disjoint a.toArc.interior (interior K)) := by
  constructor
  · by_cases hshared : w.first = a.last
    · exact D.exists_shared_first_patch hJ hne hshared
    · have hnotold : mark w.first ∉ a.carrier := by
        rintro ⟨u, hu⟩
        by_cases hu0 : u = 0
        · have he : a.first = w.first := mark_injective (by simpa [hu0, a.start] using hu)
          exact hne he.symm
        by_cases hu1 : u = 1
        · have he : a.last = w.first := mark_injective (by simpa [hu1, a.finish] using hu)
          exact hshared he.symm
        exact a.avoids u hu0 hu1 (hu ▸ Set.mem_range_self _)
      have hclosed : IsClosed a.carrier := (isCompact_range a.param.continuous).isClosed
      obtain ⟨K, P, U, hU, hxU, _, hKO, hfront, _⟩ :=
        Endpoints.exists_endpoint_disk ht hJ (D.raw.segment hne)
          (show mark w.first ∈ D.raw.carrier from ⟨0, D.raw.start⟩)
          hclosed.isOpen_compl hnotold
      refine ⟨K, P, U, hU, hxU, hfront, ?_⟩
      exact Set.disjoint_left.mpr (fun x hx hi ↦ hKO (interior_subset hi) hx.1)
  · by_cases hloop : a.first = a.last
    · exact D.exists_loop_last_patch hJ hne hloop
    · have hs : IsClosed (Set.range D.stem) :=
        (D.stem.continuous.isClosedEmbedding D.stem_injective).isClosed_range
      obtain ⟨K, P, U, hU, hxU, hUO, _, hfront, hfree⟩ :=
        Endpoints.exists_endpoint_disk ht hJ (a.segment hloop)
          (show mark a.first ∈ a.carrier from ⟨0, a.start⟩)
          hs.isOpen_compl (D.last_not_stem hne)
      refine ⟨K, P, U, hU, hxU, ?_, hfree.mono_left Set.sdiff_subset⟩
      rintro x ⟨hx, hxU⟩
      rw [D.raw_carrier] at hx
      rcases hx with hst | ⟨u, hu⟩
      · exact False.elim (hUO hxU hst)
      · exact hfront ⟨⟨affI D.oldTime 0 u, hu⟩, hxU⟩

/-- All endpoint configurations have arbitrarily small actual free sides. -/
theorem exists_small_raw_endpoint_patch (ht : RelativeTameness) (hJ : JordanSchoenflies)
    (hne : D.raw.first ≠ D.raw.last) {x : Space}
    (hx : x = mark w.first ∨ x = mark a.first)
    {O : Set Space} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ K : Set Space, ∃ _P : DiskPatch K, ∃ U : Set Space,
      IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ K ⊆ O ∧
      D.raw.carrier ∩ U ⊆ frontier K ∧ Disjoint a.toArc.interior (interior K) := by
  obtain ⟨hfirst, hlast⟩ := D.exists_raw_endpoint_patches ht hJ hne
  have hlocal : ∃ K : Set Space, ∃ _P : DiskPatch K, ∃ V : Set Space,
      IsOpen V ∧ x ∈ V ∧ D.raw.carrier ∩ V ⊆ frontier K ∧
        Disjoint a.toArc.interior (interior K) := by
    rcases hx with rfl | rfl
    · exact hfirst
    · exact hlast
  have hxraw : x ∈ D.raw.carrier := by
    rcases hx with rfl | rfl
    · exact ⟨0, D.raw.start⟩
    · exact ⟨1, D.raw.finish⟩
  obtain ⟨K, P, V, hV, hxV, hfront, hfree⟩ := hlocal
  exact Cap.shrink_local_side hJ P hV hfront hfree hxraw hxV hO hxO

/-- The two raw ends have disjoint actual old-free disk pieces. Each piece
still contains raw on its frontier throughout an open endpoint neighbourhood. -/
theorem exists_disjoint_raw_endpoint_patches (ht : RelativeTameness)
    (hJ : JordanSchoenflies) (hne : D.raw.first ≠ D.raw.last) :
    ∃ K₀ K₁ : Set Space, ∃ _P₀ : DiskPatch K₀, ∃ _P₁ : DiskPatch K₁,
      ∃ U₀ U₁ : Set Space, IsOpen U₀ ∧ IsOpen U₁ ∧
      mark w.first ∈ U₀ ∧ mark a.first ∈ U₁ ∧ Disjoint K₀ K₁ ∧ Disjoint U₀ U₁ ∧
      D.raw.carrier ∩ U₀ ⊆ frontier K₀ ∧ D.raw.carrier ∩ U₁ ⊆ frontier K₁ ∧
      Disjoint a.toArc.interior (interior K₀) ∧ Disjoint a.toArc.interior (interior K₁) := by
  have hm : mark w.first ≠ mark a.first := fun he ↦ hne (mark_injective he)
  obtain ⟨O₀, O₁, hO₀, hO₁, hx₀, hx₁, hd⟩ := t2_separation hm
  obtain ⟨K₀, P₀, U₀, hU₀, hxU₀, hUO₀, hKO₀, hfront₀, hfree₀⟩ :=
    D.exists_small_raw_endpoint_patch ht hJ hne (Or.inl rfl) hO₀ hx₀
  obtain ⟨K₁, P₁, U₁, hU₁, hxU₁, hUO₁, hKO₁, hfront₁, hfree₁⟩ :=
    D.exists_small_raw_endpoint_patch ht hJ hne (Or.inr rfl) hO₁ hx₁
  exact ⟨K₀, K₁, P₀, P₁, U₀, U₁, hU₀, hU₁, hxU₀, hxU₁,
    hd.mono hKO₀ hKO₁, hd.mono hUO₀ hUO₁, hfront₀, hfront₁, hfree₀, hfree₁⟩

/-- At a shared start, either side of the actual stem/forward Jordan curve
has arbitrarily small old-free pieces. This leaves the side available for
matching to a later longitudinal construction instead of choosing it early. -/
theorem exists_shared_first_two_sides (hJ : JordanSchoenflies)
    (hne : D.raw.first ≠ D.raw.last) (hshared : w.first = a.last) :
    ∃ J : JordanSides D.reverse.raw.carrier, ∀ b : Bool,
      ∀ O : Set Space, IsOpen O → mark w.first ∈ O →
      ∃ K : Set Space, ∃ _P : DiskPatch K, ∃ U : Set Space,
        IsOpen U ∧ mark w.first ∈ U ∧ U ⊆ O ∧ K ⊆ O ∧ K ⊆ closure (J.side b) ∧
        D.raw.carrier ∩ U ⊆ frontier K ∧ Disjoint a.toArc.interior (interior K) := by
  let cw := D.reverse.raw.circle hshared
  obtain ⟨J⟩ := hJ ⟨cw.param, cw.continuous⟩ cw.injective
  change JordanSides (Set.range cw.param) at J
  rw [cw.image] at J
  refine ⟨J, ?_⟩
  intro b O hO hxO
  let E := closure (J.side b)
  have hfront : frontier E = D.reverse.raw.carrier := J.legal_closedSide_frontier b
  have hfirst : mark w.first ∈ frontier E := by
    rw [hfront]
    exact ⟨0, D.reverse.raw.start⟩
  have hb : IsClosed (Set.range D.back) :=
    (D.back.continuous.isClosedEmbedding D.back_injective).isClosed_range
  obtain ⟨K, P, U, hU, hxU, hUO, hKE, hKO, hfrK, hKI⟩ :=
    Cap.exists_boundary_cap hJ (J.legal_diskPatch b) hfirst
      (hO.inter hb.isOpen_compl) ⟨hxO, D.first_not_back hne⟩
  refine ⟨K, P, U, hU, hxU, fun x hx ↦ (hUO hx).1, fun x hx ↦ (hKO hx).1,
    hKE, ?_, ?_⟩
  · rintro x ⟨hx, hxU⟩
    apply hfrK
    refine ⟨?_, hxU⟩
    rw [D.raw_carrier] at hx
    rcases hx with hstem | hback
    · rw [hfront, D.reverse.raw_carrier]
      exact Or.inl hstem
    · exact False.elim ((hUO hxU).2 hback)
  · apply Set.disjoint_left.mpr
    rintro x ⟨hxold, _⟩ hxK
    change x ∈ a.carrier at hxold
    rw [D.old_carrier_split] at hxold
    rcases hxold with hback | hforward
    · exact (hKO (interior_subset hxK)).2 hback
    · have hxfr : x ∈ frontier E := by
        rw [hfront, D.reverse.raw_carrier]
        exact Or.inr hforward
      exact hxfr.2 (hKI hxK)

end CutData
end Topo.MarkedSphere.HatcherSurgery
