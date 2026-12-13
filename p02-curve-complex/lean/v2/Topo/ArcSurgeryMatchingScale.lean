import Topo.ArcSurgeryMatchingPrepare

/-! Small real dilations of actual disk charts, with a prescribed positive
upper bound. They preserve horizontal and transverse axes exactly. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgerySideTaskMatching.Scale
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery ArcSurgeryTaskSide

def disk (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : C(GenusTwo.Disk, GenusTwo.Disk) :=
  ⟨fun z ↦ ⟨(r : ℂ) * z.1, by
    apply mem_closedBall_zero_iff.mpr
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    exact (mul_le_of_le_one_right hr0 (mem_closedBall_zero_iff.mp z.2)).trans hr1⟩,
    by apply Continuous.subtype_mk; fun_prop⟩

@[simp] theorem disk_norm (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (z : GenusTwo.Disk) :
    ‖(disk r hr0 hr1 z).1‖ = r * ‖z.1‖ := by
  change ‖(r : ℂ) * z.1‖ = _
  simp [abs_of_nonneg hr0]

@[simp] theorem disk_re (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (z : GenusTwo.Disk) :
    (disk r hr0 hr1 z).1.re = r * z.1.re := by simp [disk]

@[simp] theorem disk_im (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (z : GenusTwo.Disk) :
    (disk r hr0 hr1 z).1.im = r * z.1.im := by simp [disk]

@[simp] theorem disk_zero (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    disk r hr0 hr1 ⟨0, by simp⟩ = ⟨0, by simp⟩ := by apply Subtype.ext; simp [disk]

theorem disk_injective {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    Function.Injective (disk r hr.le hr1) := by
  intro z u he
  apply Subtype.ext
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  exact mul_left_cancel₀ hc (congrArg Subtype.val he)

theorem exists_in_open (F : C(GenusTwo.Disk, Space)) {O : Set Space}
    (hO : IsOpen O) (h0 : F ⟨0, by simp⟩ ∈ O) {q : ℝ} (hq : 0 < q) :
    ∃ r : ℝ, ∃ hr : 0 < r, ∃ hr1 : r ≤ 1,
      r ≤ q ∧ Set.range (F.comp (disk r hr.le hr1)) ⊆ O := by
  have hn : F ⁻¹' O ∈ 𝓝 (⟨0, by simp⟩ : GenusTwo.Disk) :=
    F.continuous.continuousAt (hO.mem_nhds h0)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hn
  let r := min (ε / 2) (min (1 / 2) (q / 2))
  have hr : 0 < r := lt_min (by linarith) (lt_min (by norm_num) (by linarith))
  have hr1 : r ≤ 1 := (min_le_right _ _).trans ((min_le_left _ _).trans (by norm_num))
  have hrq : r ≤ q := (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
  refine ⟨r, hr, hr1, hrq, ?_⟩
  rintro y ⟨z, rfl⟩
  apply hball
  change dist (disk r hr.le hr1 z) (⟨0, by simp⟩ : GenusTwo.Disk) < ε
  rw [Subtype.dist_eq, dist_zero_right, disk_norm]
  have hnz := mem_closedBall_zero_iff.mp z.2
  have hmul : r * ‖z.1‖ ≤ r := mul_le_of_le_one_right hr.le hnz
  have hre : r ≤ ε / 2 := min_le_left _ _
  linarith

end Topo.MarkedSphere.ArcSurgerySideTaskMatching.Scale
