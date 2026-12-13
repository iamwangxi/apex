import Topo.HatcherSurgeryAffected

/-! An explicit bypass inside a clean crossing chart. This is the local
quadrant piece only; attaching global strips is a separate obligation. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery

def elbowComplex (s : unitInterval) : ℂ :=
  ((s : ℝ) / 4 - 1 / 2 : ℝ) + ((s : ℝ) / 4 + 1 / 4 : ℝ) * Complex.I

theorem elbowComplex_re (s : unitInterval) :
    (elbowComplex s).re = (s : ℝ) / 4 - 1 / 2 := by simp [elbowComplex]

theorem elbowComplex_im (s : unitInterval) :
    (elbowComplex s).im = (s : ℝ) / 4 + 1 / 4 := by simp [elbowComplex]

theorem elbowComplex_signs (s : unitInterval) :
    (elbowComplex s).re < 0 ∧ 0 < (elbowComplex s).im := by
  rw [elbowComplex_re, elbowComplex_im]
  constructor <;> linarith [s.2.1, s.2.2]

theorem elbowComplex_norm (s : unitInterval) : ‖elbowComplex s‖ ≤ 3 / 4 := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [abs_of_neg (elbowComplex_signs s).1, abs_of_pos (elbowComplex_signs s).2,
    elbowComplex_re, elbowComplex_im]
  linarith

theorem elbowComplex_continuous : Continuous elbowComplex := by
  unfold elbowComplex
  fun_prop

theorem elbowComplex_mem (s : unitInterval) :
    elbowComplex s ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (elbowComplex_norm s).trans (by norm_num)

def elbow : C(unitInterval, GenusTwo.Disk) :=
  ⟨fun s ↦ ⟨elbowComplex s, elbowComplex_mem s⟩,
    elbowComplex_continuous.subtype_mk elbowComplex_mem⟩

theorem elbow_injective : Function.Injective elbow := by
  intro s t h
  have he := congrArg (fun z : GenusTwo.Disk ↦ z.1.re) h
  change (elbowComplex s).re = (elbowComplex t).re at he
  rw [elbowComplex_re, elbowComplex_re] at he
  apply Subtype.ext
  linarith

theorem elbow_misses_axes (s : unitInterval) : (elbow s).1.re ≠ 0 ∧ (elbow s).1.im ≠ 0 :=
  ⟨(elbowComplex_signs s).1.ne, (elbowComplex_signs s).2.ne'⟩

def chartElbow (C : C(GenusTwo.Disk, Space)) : C(unitInterval, Space) := C.comp elbow

theorem chartElbow_injective {C : C(GenusTwo.Disk, Space)}
    (hC : Function.Injective C) : Function.Injective (chartElbow C) :=
  hC.comp elbow_injective

theorem chartElbow_safe {C : C(GenusTwo.Disk, Space)} {a b : Arc} {S : Set Space}
    (ha : ∀ z, C z ∈ a.1 ↔ z.1.im = 0)
    (hb : ∀ z, C z ∈ b.1 ↔ z.1.re = 0)
    (hm : Disjoint (Set.range C) marks) (hS : Disjoint (Set.range C) S) :
    Disjoint (Set.range (chartElbow C)) (a.1 ∪ b.1 ∪ marks ∪ S) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨s, rfl⟩ (((hx | hx) | hx) | hx)
  · exact (elbow_misses_axes s).2 ((ha _).mp hx)
  · exact (elbow_misses_axes s).1 ((hb _).mp hx)
  · exact Set.disjoint_left.mp hm (Set.mem_range_self _) hx
  · exact Set.disjoint_left.mp hS (Set.mem_range_self _) hx

end Topo.MarkedSphere.HatcherSurgery
