import Topo.HatcherSurgeryRawConcat

/-! Actual unpushed branches at a first crossing on the marked sphere.
This module constructs arcs, but does not assert a push-off theorem. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery
open ClassicalInputs JointMinimalPosition Topo.PLBigonSurgery

def _root_.Topo.MarkedSphere.JointMinimalPosition.ProperArc.reverse (a : ProperArc) : ProperArc where
  first := a.last
  last := a.first
  param := ⟨a.param ∘ unitInterval.symm,
    a.param.continuous.comp unitInterval.continuous_symm⟩
  start := by simp [a.finish]
  finish := by simp [a.start]
  avoids s h0 h1 := a.avoids _
    (fun h ↦ h1 (unitInterval.symm_eq_zero.mp h))
    (fun h ↦ h0 (unitInterval.symm_eq_one.mp h))
  simple s t h := by
    rcases a.simple _ _ h with he | ⟨he, he'⟩ | ⟨he, he'⟩
    · exact Or.inl (unitInterval.symm_involutive.injective he)
    · exact Or.inr (Or.inr ⟨unitInterval.symm_eq_zero.mp he,
        unitInterval.symm_eq_one.mp he'⟩)
    · exact Or.inr (Or.inl ⟨unitInterval.symm_eq_one.mp he,
        unitInterval.symm_eq_zero.mp he'⟩)

theorem _root_.Topo.MarkedSphere.JointMinimalPosition.ProperArc.reverse_carrier (a : ProperArc) :
    a.reverse.carrier = a.carrier := by
  change Set.range (a.param ∘ unitInterval.symm) = Set.range a.param
  rw [Set.range_comp, unitInterval.symm_involutive.surjective.range_eq, Set.image_univ]

structure CutData {Z : Set Space} (w : SegmentWitness Z) (a : ProperArc) where
  time : unitInterval
  oldTime : unitInterval
  time_zero : time ≠ 0
  time_one : time ≠ 1
  oldTime_zero : oldTime ≠ 0
  oldTime_one : oldTime ≠ 1
  hit : w.param time = a.param oldTime
  before : ∀ u, u < time → w.param u ∉ a.carrier \ marks

namespace CutData
variable {Z : Set Space} {w : SegmentWitness Z} {a : ProperArc} (D : CutData w a)

theorem time_pos : 0 < D.time := lt_of_le_of_ne D.time.2.1 (Ne.symm D.time_zero)
theorem time_lt_one : D.time < 1 := lt_of_le_of_ne D.time.2.2 D.time_one
theorem oldTime_pos : 0 < D.oldTime :=
  lt_of_le_of_ne D.oldTime.2.1 (Ne.symm D.oldTime_zero)
theorem oldTime_lt_one : D.oldTime < 1 :=
  lt_of_le_of_ne D.oldTime.2.2 D.oldTime_one

def stem : C(unitInterval, Space) :=
  ⟨fun s ↦ w.param (affI 0 D.time s), w.continuous.comp (affI_continuous 0 D.time)⟩

def back : C(unitInterval, Space) :=
  ⟨fun s ↦ a.param (affI D.oldTime 0 s),
    a.param.continuous.comp (affI_continuous D.oldTime 0)⟩

theorem stem_injective : Function.Injective D.stem :=
  w.injective.comp (affI_injective D.time_pos)

theorem back_injective : Function.Injective D.back := by
  intro s t h
  have hs := affI_mem_Icc D.oldTime_pos.le (unitInterval.symm s)
  have ht := affI_mem_Icc D.oldTime_pos.le (unitInterval.symm t)
  rw [← affI_symm] at hs ht
  rcases a.simple _ _ h with he | ⟨_, he⟩ | ⟨he, _⟩
  · exact affI_injective_of_ne D.oldTime_zero he
  · exact False.elim (D.oldTime_lt_one.not_ge (he ▸ ht.2))
  · exact False.elim (D.oldTime_lt_one.not_ge (he ▸ hs.2))

theorem stem_start : D.stem 0 = mark w.first := by
  change w.param (affI 0 D.time 0) = _
  rw [affI_zero, w.start]

theorem back_finish : D.back 1 = mark a.first := by
  change a.param (affI D.oldTime 0 1) = _
  rw [affI_one, a.start]

theorem joint : D.stem 1 = D.back 0 := by
  change w.param (affI 0 D.time 1) = a.param (affI D.oldTime 0 0)
  rw [affI_one, affI_zero]
  exact D.hit

theorem stem_avoids (s : unitInterval) (hs : s ≠ 0) : D.stem s ∉ marks := by
  apply w.avoids
  · intro he
    exact hs (affI_injective D.time_pos (he.trans (affI_zero 0 D.time).symm))
  · intro he
    exact D.time_lt_one.not_ge (he ▸ (affI_mem_Icc D.time_pos.le s).2)

theorem back_avoids (s : unitInterval) (hs : s ≠ 1) : D.back s ∉ marks := by
  apply a.avoids
  · intro he
    exact hs (affI_injective_of_ne D.oldTime_zero
      (he.trans (affI_one D.oldTime 0).symm))
  · intro he
    have hb := affI_mem_Icc D.oldTime_pos.le (unitInterval.symm s)
    rw [← affI_symm] at hb
    exact D.oldTime_lt_one.not_ge (he ▸ hb.2)

theorem stem_back_parameters (s t : unitInterval) (h : D.stem s = D.back t) :
    (s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 1) := by
  by_cases hs1 : s = 1
  · left
    refine ⟨hs1, D.back_injective ?_⟩
    exact h.symm.trans (hs1 ▸ D.joint)
  by_cases hs0 : s = 0
  · right
    refine ⟨hs0, ?_⟩
    by_contra ht
    exact D.back_avoids t ht (by rw [← h, hs0, D.stem_start]; exact Set.mem_range_self _)
  exfalso
  have hlt : affI 0 D.time s < D.time := by
    have hle := (affI_mem_Icc D.time_pos.le s).2
    apply lt_of_le_of_ne hle
    intro he
    exact hs1 (affI_injective D.time_pos (he.trans (affI_one 0 D.time).symm))
  apply D.before _ hlt
  exact ⟨⟨affI D.oldTime 0 t, h.symm⟩, D.stem_avoids s hs0⟩

def raw : ProperArc :=
  concatProper w.first a.first D.stem D.back D.stem_injective D.back_injective
    D.joint D.stem_start D.back_finish D.stem_avoids D.back_avoids D.stem_back_parameters

theorem raw_carrier : D.raw.carrier = Set.range D.stem ∪ Set.range D.back :=
  concatProper_carrier _ _ _ _ _ _ _ _ _ _ _ _

def reverse : CutData w a.reverse where
  time := D.time
  oldTime := unitInterval.symm D.oldTime
  time_zero := D.time_zero
  time_one := D.time_one
  oldTime_zero h := D.oldTime_one (unitInterval.symm_eq_zero.mp h)
  oldTime_one h := D.oldTime_zero (unitInterval.symm_eq_one.mp h)
  hit := by simpa only [ProperArc.reverse, ContinuousMap.coe_mk,
    Function.comp_apply, unitInterval.symm_symm] using D.hit
  before := by rw [ProperArc.reverse_carrier]; exact D.before

theorem raw_endpoints : D.raw.first = w.first ∧ D.raw.last = a.first := ⟨rfl, rfl⟩
theorem reverse_raw_endpoints : D.reverse.raw.first = w.first ∧
    D.reverse.raw.last = a.last := ⟨rfl, rfl⟩

theorem raw_essential (hn : w.first ≠ a.first) (c2b : ArcNonseparation) :
    Essential D.raw.carrier := by
  exact essential_of_nonseparating
    (c2b D.raw.param (D.raw.segment hn).injective).isPreconnected

theorem nonloop_has_essential_branch (hn : a.first ≠ a.last)
    (c2b : ArcNonseparation) : Essential D.raw.carrier ∨ Essential D.reverse.raw.carrier := by
  by_cases h : w.first = a.first
  · right
    apply D.reverse.raw_essential _ c2b
    exact fun h' ↦ hn (h.symm.trans h')
  · exact Or.inl (D.raw_essential h c2b)

theorem loop_other_base_both_essential (hn : w.first ≠ a.first)
    (he : a.first = a.last) (c2b : ArcNonseparation) :
    Essential D.raw.carrier ∧ Essential D.reverse.raw.carrier :=
  ⟨D.raw_essential hn c2b,
    D.reverse.raw_essential (fun h ↦ hn (h.trans he.symm)) c2b⟩

end CutData
end Topo.MarkedSphere.HatcherSurgery
