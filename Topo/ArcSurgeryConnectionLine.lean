import Topo.ArcSurgeryConnectionRow
import Mathlib.Analysis.Convex.PathConnected

/-! Explicit connector geometry in the same disk half-side. Attachment
points lie below the crossing row, on their respective beta sides. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery.Connection
open ClassicalInputs Topo.PLBigonSurgery

def sideHeight (positive : Bool) (z : GenusTwo.Disk) : ℝ :=
  if positive then z.1.im else -z.1.im

def diskLine (p q : GenusTwo.Disk) : C(unitInterval, GenusTwo.Disk) :=
  ⟨fun s ↦ ⟨AffineMap.lineMap p.1 q.1 (s : ℝ),
    (convex_closedBall (0 : ℂ) 1).lineMap_mem p.2 q.2 s.2⟩, by
    apply Continuous.subtype_mk
    exact (Path.segment p.1 q.1).continuous⟩

theorem diskLine_val (p q : GenusTwo.Disk) (s : unitInterval) :
    (diskLine p q s).1 = (1 - (s : ℝ)) • p.1 + (s : ℝ) • q.1 :=
  AffineMap.lineMap_apply_module _ _ _

@[simp] theorem diskLine_zero (p q : GenusTwo.Disk) : diskLine p q 0 = p := by
  apply Subtype.ext
  simp [diskLine]

@[simp] theorem diskLine_one (p q : GenusTwo.Disk) : diskLine p q 1 = q := by
  apply Subtype.ext
  simp [diskLine]

theorem diskLine_injective {p q : GenusTwo.Disk} (hpq : p ≠ q) :
    Function.Injective (diskLine p q) := by
  intro s t he
  have he' := congrArg Subtype.val he
  have hne : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
  apply Subtype.ext
  exact AffineMap.lineMap_injective ℝ hne he'

theorem diskLine_inside {p q : GenusTwo.Disk}
    (hp : ‖p.1‖ < 1) (hq : ‖q.1‖ < 1) (s : unitInterval) :
    ‖(diskLine p q s).1‖ < 1 := by
  exact mem_ball_zero_iff.mp ((convex_ball (0 : ℂ) 1).lineMap_mem
    (mem_ball_zero_iff.mpr hp) (mem_ball_zero_iff.mpr hq) s.2)

theorem diskLine_height (positive : Bool) (p q : GenusTwo.Disk) (s : unitInterval) :
    sideHeight positive (diskLine p q s) =
      (1 - (s : ℝ)) * sideHeight positive p + (s : ℝ) * sideHeight positive q := by
  cases positive <;> simp [sideHeight, diskLine_val] <;> ring

theorem diskLine_height_pos (positive : Bool) {p q : GenusTwo.Disk}
    (hp : 0 < sideHeight positive p) (hq : 0 < sideHeight positive q) (s : unitInterval) :
    0 < sideHeight positive (diskLine p q s) := by
  rw [diskLine_height]
  by_cases hs : s = 0
  · simp [hs, hp]
  have hsp : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm
    (fun he ↦ hs (Subtype.ext he)))
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr s.2.2) hp.le) (mul_pos hsp hq)

theorem sideHeight_pos_im_ne_zero {positive : Bool} {z : GenusTwo.Disk}
    (hz : 0 < sideHeight positive z) : z.1.im ≠ 0 := by
  cases positive <;> simp only [sideHeight, Bool.false_eq_true, ite_false, ite_true] at hz
  · exact fun he ↦ by rw [he] at hz; linarith
  · exact ne_of_gt hz

theorem sideRow_height (positive : Bool) (s : unitInterval) :
    sideHeight positive (sideRowDisk positive s) = 1 / 4 := by
  change (if positive then (sideRowComplex positive s).im
    else -(sideRowComplex positive s).im) = _
  rw [sideRowComplex_im]
  cases positive <;> norm_num

theorem diskLine_height_below (positive : Bool) {p q : GenusTwo.Disk}
    (hp : sideHeight positive p < 1 / 4) (hq : sideHeight positive q = 1 / 4)
    (s : unitInterval) (hs : s ≠ 1) : sideHeight positive (diskLine p q s) < 1 / 4 := by
  rw [diskLine_height, hq]
  have hsp : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 (fun he ↦ hs (Subtype.ext he))
  have hm := mul_pos (sub_pos.mpr hsp) (sub_pos.mpr hp)
  nlinarith

theorem diskLine_height_below' (positive : Bool) {p q : GenusTwo.Disk}
    (hp : sideHeight positive p = 1 / 4) (hq : sideHeight positive q < 1 / 4)
    (s : unitInterval) (hs : s ≠ 0) : sideHeight positive (diskLine p q s) < 1 / 4 := by
  rw [diskLine_height, hp]
  have hsp : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm
    (fun he ↦ hs (Subtype.ext he)))
  have hm := mul_pos hsp (sub_pos.mpr hq)
  nlinarith

theorem diskLine_re_neg {p q : GenusTwo.Disk} (hp : p.1.re < 0) (hq : q.1.re < 0)
    (s : unitInterval) : (diskLine p q s).1.re < 0 :=
  (convex_halfSpace_re_lt (0 : ℝ)).lineMap_mem hp hq s.2

theorem diskLine_re_pos {p q : GenusTwo.Disk} (hp : 0 < p.1.re) (hq : 0 < q.1.re)
    (s : unitInterval) : 0 < (diskLine p q s).1.re :=
  (convex_halfSpace_re_gt (0 : ℝ)).lineMap_mem hp hq s.2

def Attachment (positive right : Bool) (z : GenusTwo.Disk) : Prop :=
  ‖z.1‖ < 1 ∧ 0 < sideHeight positive z ∧ sideHeight positive z < 1 / 4 ∧
    if right then 0 < z.1.re else z.1.re < 0

theorem left_connector_meets_row (positive : Bool) {p : GenusTwo.Disk}
    (hp : sideHeight positive p < 1 / 4) :
    Set.range (diskLine p (sideRowDisk positive 0)) ∩ Set.range (sideRowDisk positive) =
      {sideRowDisk positive 0} := by
  apply Set.Subset.antisymm
  · rintro x ⟨⟨s, hs⟩, t, ht⟩
    have hh : sideHeight positive (diskLine p (sideRowDisk positive 0) s) = 1 / 4 :=
      (congrArg (sideHeight positive) (hs.trans ht.symm)).trans (sideRow_height positive t)
    have hs1 : s = 1 := by
      by_contra hn
      exact (diskLine_height_below positive hp (sideRow_height positive 0) s hn).ne hh
    exact Set.mem_singleton_iff.mpr (hs.symm.trans (hs1 ▸ diskLine_one _ _))
  · rintro x rfl
    exact ⟨⟨1, diskLine_one _ _⟩, ⟨0, rfl⟩⟩

theorem right_connector_meets_row (positive : Bool) {q : GenusTwo.Disk}
    (hq : sideHeight positive q < 1 / 4) :
    Set.range (sideRowDisk positive) ∩ Set.range (diskLine (sideRowDisk positive 1) q) =
      {sideRowDisk positive 1} := by
  apply Set.Subset.antisymm
  · rintro x ⟨⟨t, ht⟩, s, hs⟩
    have hh : sideHeight positive (diskLine (sideRowDisk positive 1) q s) = 1 / 4 :=
      (congrArg (sideHeight positive) (hs.trans ht.symm)).trans (sideRow_height positive t)
    have hs0 : s = 0 := by
      by_contra hn
      exact (diskLine_height_below' positive (sideRow_height positive 1) hq s hn).ne hh
    exact Set.mem_singleton_iff.mpr (hs.symm.trans (hs0 ▸ diskLine_zero _ _))
  · rintro x rfl
    exact ⟨⟨1, rfl⟩, ⟨0, diskLine_zero _ _⟩⟩

end Topo.MarkedSphere.HatcherSurgery.Connection
