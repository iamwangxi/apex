import Topo.ArcSurgeryHalfWindowExit

/-! The actual beta half leg is a proper interval in the constructed window. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery.HalfWindow
open ClassicalInputs Topo.PLBigonSurgery

def axisDisk : C(unitInterval, GenusTwo.Disk) :=
  ⟨fun s ↦ ⟨((s : ℝ) : ℂ) * Complex.I, by
    apply mem_closedBall_zero_iff.mpr
    simpa only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, abs_of_nonneg s.2.1] using s.2.2⟩, by
    apply Continuous.subtype_mk
    fun_prop⟩

def legDisk (positive : Bool) : C(unitInterval, GenusTwo.Disk) :=
  (scaledDisk positive).comp axisDisk

@[simp] theorem legDisk_re (positive : Bool) (s : unitInterval) :
    (legDisk positive s).1.re = 0 := by
  change (scaledComplex positive (((s : ℝ) : ℂ) * Complex.I)).re = 0
  rw [scaledComplex_re]
  simp

theorem legDisk_norm (positive : Bool) (s : unitInterval) :
    ‖(legDisk positive s).1‖ = (s : ℝ) / 2 := by
  change ‖scaledComplex positive (((s : ℝ) : ℂ) * Complex.I)‖ = _
  rw [scaledComplex_norm]
  simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_eq_abs, abs_of_nonneg s.2.1]

theorem legDisk_height (positive : Bool) (s : unitInterval) :
    height positive (legDisk positive s).1 = (s : ℝ) / 2 := by
  change height positive (scaledComplex positive (((s : ℝ) : ℂ) * Complex.I)) = _
  rw [scaledComplex_height]
  simp

@[simp] theorem legDisk_zero (positive : Bool) : legDisk positive 0 = ⟨0, by simp⟩ := by
  apply Subtype.ext
  cases positive <;> simp [legDisk, scaledDisk, scaledComplex, axisDisk]

theorem legDisk_injective (positive : Bool) : Function.Injective (legDisk positive) := by
  intro s t he
  have hh := congrArg (fun z : GenusTwo.Disk ↦ height positive z.1) he
  rw [legDisk_height, legDisk_height] at hh
  exact Subtype.ext (by linarith)

theorem height_le_norm (positive : Bool) (z : ℂ) : height positive z ≤ ‖z‖ := by
  cases positive
  · exact (neg_le_abs z.im).trans (Complex.abs_im_le_norm z)
  · exact (le_abs_self z.im).trans (Complex.abs_im_le_norm z)

theorem legDisk_range (positive : Bool) : Set.range (legDisk positive) =
    {z : GenusTwo.Disk | z ∈ closedHalf positive ∧ z.1.re = 0} := by
  apply Set.Subset.antisymm
  · rintro z ⟨s, rfl⟩
    refine ⟨⟨?_, ?_⟩, legDisk_re positive s⟩
    · rw [legDisk_norm]
      linarith [s.2.2]
    · rw [legDisk_height]
      linarith [s.2.1]
  · rintro z ⟨hz, hre⟩
    let s : unitInterval := ⟨2 * height positive z.1, by
      constructor
      · linarith [hz.2]
      · linarith [height_le_norm positive z.1, hz.1]⟩
    refine ⟨s, ?_⟩
    have hh : height positive (legDisk positive s).1 = height positive z.1 := by
      rw [legDisk_height]
      change 2 * height positive z.1 / 2 = height positive z.1
      ring
    apply Subtype.ext
    apply Complex.ext
    · exact (legDisk_re positive s).trans hre.symm
    · cases positive <;> simp only [height, Bool.false_eq_true, ite_false, ite_true] at hh
      · linarith
      · exact hh

def legCurve (F : C(GenusTwo.Disk, Space)) (positive : Bool) : C(unitInterval, Space) :=
  F.comp (legDisk positive)

theorem legCurve_source_exact {β : Arc} {F : C(GenusTwo.Disk, Space)}
    (hFb : ∀ z, F z ∈ β.1 ↔ z.1.re = 0) (positive : Bool) :
    Set.range (legCurve F positive) = β.1 ∩ chartHalfDisk F positive := by
  rw [legCurve, ContinuousMap.coe_comp, Set.range_comp, legDisk_range, chartHalfDisk_carrier]
  apply Set.Subset.antisymm
  · rintro x ⟨z, ⟨hz, hre⟩, rfl⟩
    exact ⟨(hFb z).mpr hre, ⟨z, hz, rfl⟩⟩
  · rintro x ⟨hxb, z, hz, rfl⟩
    exact ⟨z, ⟨hz, (hFb z).mp hxb⟩, rfl⟩

theorem legCurve_proper (hJ : JordanSchoenflies) {F : C(GenusTwo.Disk, Space)}
    (hFi : Function.Injective F) (positive : Bool) (P : DiskPatch (chartHalfDisk F positive)) :
    ∃ f : ProperDiskArc, (P.chart (f.param 0)).1 = F ⟨0, by simp⟩ ∧
      (P.chart (f.param 1)).1 = legCurve F positive 1 ∧
      Subtype.val '' (P.chart '' Set.range f.param) = Set.range (legCurve F positive) := by
  let g := legCurve F positive
  have hgi : Function.Injective g := hFi.comp (legDisk_injective positive)
  have hgD : Set.range g ⊆ chartHalfDisk F positive := by
    rintro x ⟨s, rfl⟩
    rw [chartHalfDisk_carrier]
    exact ⟨legDisk positive s, ((legDisk_range positive).subset (Set.mem_range_self s)).1, rfl⟩
  have hg0 : g 0 ∈ frontier (chartHalfDisk F positive) := by
    change F (legDisk positive 0) ∈ _
    rw [legDisk_zero]
    exact chartHalfDisk_center_frontier hJ hFi positive
  have hg1 : g 1 ∈ frontier (chartHalfDisk F positive) := by
    rw [chartHalfDisk_frontier hJ hFi]
    refine ⟨legDisk positive 1, ⟨?_, ?_, Or.inl ?_⟩, rfl⟩
    · rw [legDisk_norm]; norm_num
    · rw [legDisk_height]; norm_num
    · rw [legDisk_norm]; norm_num
  have hgint : ∀ s, s ≠ 0 → s ≠ 1 → g s ∈ interior (chartHalfDisk F positive) := by
    intro s hs0 hs1
    rw [chartHalfDisk_inside hJ hFi]
    refine ⟨legDisk positive s, ⟨?_, ?_⟩, rfl⟩
    · rw [legDisk_norm]
      have hs : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 (fun he ↦ hs1 (Subtype.ext he))
      linarith
    · rw [legDisk_height]
      have hs : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm (fun he ↦ hs0 (Subtype.ext he)))
      linarith
  let f := Connection.properDiskArc_of_curve P g hgi hgD hg0 hg1 hgint
  refine ⟨f, ?_, ?_, Connection.properDiskArc_of_curve_exact P g hgi hgD hg0 hg1 hgint⟩
  · change (P.chart (P.chart.symm ⟨g 0, hgD (Set.mem_range_self 0)⟩)).1 = _
    rw [Homeomorph.apply_symm_apply]
    change F (legDisk positive 0) = _
    rw [legDisk_zero]
  · change (P.chart (P.chart.symm ⟨g 1, hgD (Set.mem_range_self 1)⟩)).1 = _
    rw [Homeomorph.apply_symm_apply]

end Topo.MarkedSphere.HatcherSurgery.HalfWindow
