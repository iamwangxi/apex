import Topo.ArcSurgerySideNormalEntry

/-! The ordinary right endpoint of a prefix band has an actual free raw
chart and a selected half-window, supplied by the existing geometric inputs. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.OrdinaryWindow
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery

variable {β : Arc} {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)

theorem free_chart (ht : RelativeTameness) {x : Space} (hx : x ∈ D.raw.carrier)
    (hxm : x ∉ marks) (hxcut : x ≠ w.param D.time)
    {O : Set Space} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ F : C(GenusTwo.Disk, Space), Function.Injective F ∧ F ⟨0, by simp⟩ = x ∧
      Set.range F ⊆ O ∧ (∀ z, F z ∈ D.raw.carrier ↔ z.1.im = 0) ∧
      a.toArc.interior ∩ Set.range F ⊆ D.raw.carrier := by
  have hxraw : x ∈ D.raw.toArc.interior := ⟨hx, hxm⟩
  by_cases hxold : x ∈ a.carrier
  · have hback : x ∈ Set.range D.back := by
      have he : x ∈ D.raw.carrier ∩ a.toArc.interior := ⟨hx, hxold, hxm⟩
      rw [D.raw_old_interior] at he
      exact he.1
    obtain ⟨N, hN, hxN, hEq⟩ := Global.back_local_eq D hback hxm hxcut
    obtain ⟨F, hFi, hF0, hFO, hFR⟩ := Straight.exists_chart ht D.raw.toArc hxraw
      (hO.inter hN) ⟨hxO, hxN⟩
    refine ⟨F, hFi, hF0, fun y hy ↦ (hFO hy).1, hFR, ?_⟩
    intro y hy
    have hr : y ∈ D.raw.carrier ∩ N := hEq.symm ▸ ⟨hy.1.1, (hFO hy.2).2⟩
    exact hr.1
  · have haC : IsClosed a.carrier := (isCompact_range a.param.continuous).isClosed
    obtain ⟨F, hFi, hF0, hFO, hFR⟩ := Straight.exists_chart ht D.raw.toArc hxraw
      (hO.inter haC.isOpen_compl) ⟨hxO, hxold⟩
    refine ⟨F, hFi, hF0, fun y hy ↦ (hFO hy).1, hFR, ?_⟩
    intro y hy
    exact False.elim ((hFO hy.2).2 hy.1.1)

/-- At every unmarked non-cut right endpoint, the normal of the actual
current band determines a real supported window with genuine initial entry. -/
theorem right_normal_window (ht : RelativeTameness) (hJ : JordanSchoenflies)
    {s c : unitInterval} (B : PositiveBands.Data D s c)
    (hc0 : 0 < c) (hc1 : c < 1) (hcut : D.raw.param c ≠ w.param D.time) :
    ∃ F : C(GenusTwo.Disk, Space), ∃ b : Bool,
      Function.Injective F ∧ F ⟨0, by simp⟩ = D.raw.param c ∧
      (∀ z, F z ∈ D.raw.carrier ↔ z.1.im = 0) ∧
      a.toArc.interior ∩ Set.range F ⊆ D.raw.carrier ∧
      ∃ _P : DiskPatch (HalfWindow.chartHalfDisk F b),
        Disjoint (HalfWindow.chartHalfDisk F b) marks ∧
        Disjoint D.raw.carrier (interior (HalfWindow.chartHalfDisk F b)) ∧
        Disjoint a.toArc.interior (interior (HalfWindow.chartHalfDisk F b)) ∧
        RectSeam.fiber B.map 1 0 ∈ frontier (HalfWindow.chartHalfDisk F b) ∧
        RectSeam.fiber B.map 1 1 ∉ HalfWindow.chartHalfDisk F b ∧
        (∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε →
          RectSeam.fiber B.map 1 t ∈ interior (HalfWindow.chartHalfDisk F b)) := by
  let g := RectSeam.fiber B.map 1
  have hg0 : g 0 = D.raw.param c := by
    change B.map (1, 0) = _
    rw [B.base, affI_one]
  have hxm : D.raw.param c ∉ marks := D.raw.avoids c hc0.ne' hc1.ne
  have hxg : D.raw.param c ≠ g 1 := by
    intro he
    have ht : (0 : unitInterval) = 1 :=
      PositiveBands.normal_injective D B 1 (hg0.trans he)
    exact zero_ne_one ht
  let O : Set Space := marksᶜ ∩ ({g 1} : Set Space)ᶜ
  have hO : IsOpen O := marks_finite.isClosed.isOpen_compl.inter isClosed_singleton.isOpen_compl
  have hxO : D.raw.param c ∈ O := ⟨hxm, hxg⟩
  obtain ⟨F, hFi, hF0, hFO, hFR, hOld⟩ := free_chart D ht (Set.mem_range_self c) hxm hcut hO hxO
  have hFm : Disjoint (Set.range F) marks :=
    Set.disjoint_left.mpr (fun y hy hm ↦ (hFO hy).1 hm)
  have h1 : g 1 ∉ Set.range F := fun hy ↦ (hFO hy).2 rfl
  obtain ⟨b, P, hm, hR, hA, hfront, hout, hentry⟩ :=
    NormalEntry.exists_window hJ F hFi hFm hFR hOld g (hF0.trans hg0.symm) h1
      (fun t ht ↦ (PositiveBands.normal_free D B 1 ht.ne').1)
  exact ⟨F, b, hFi, hF0, hFR, hOld, P, hm, hR, hA, hfront, hout, hentry⟩

end Topo.MarkedSphere.ArcSurgeryTaskSide.OrdinaryWindow
