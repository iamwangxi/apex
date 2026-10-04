import Topo.ArcSurgerySideAssembly

/-! An actual normal selects a half-window directly from the raw chart.
The boundary of the current prefix disk need not be a whole diameter. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.NormalEntry
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery

theorem initial_open_segment (g : C(unitInterval, Space)) {U : Set Space}
    (hU : IsOpen U) (h0 : g 0 ∈ U) :
    ∃ ε : unitInterval, 0 < ε ∧ ∀ t, t ≤ ε → g t ∈ U := by
  have hn : g ⁻¹' U ∈ 𝓝 (0 : unitInterval) :=
    g.continuous.continuousAt (hU.mem_nhds h0)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  let ε : unitInterval := ⟨min (r / 2) (1 / 2), by
    constructor
    · exact le_min (by linarith) (by norm_num)
    · exact (min_le_right _ _).trans (by norm_num)⟩
  have hε : 0 < ε := by
    change (0 : ℝ) < min (r / 2) (1 / 2)
    exact lt_min (by linarith) (by norm_num)
  refine ⟨ε, hε, ?_⟩
  intro t ht
  apply hball
  change dist t (0 : unitInterval) < r
  rw [Subtype.dist_eq, Real.dist_eq]
  change |(t : ℝ) - 0| < r
  rw [sub_zero, abs_of_nonneg t.2.1]
  have ht' : (t : ℝ) ≤ min (r / 2) (1 / 2) := ht
  linarith [min_le_left (r / 2) (1 / 2)]

theorem half_interiors_disjoint (hJ : JordanSchoenflies)
    {F : C(GenusTwo.Disk, Space)} (hFi : Function.Injective F) :
    Disjoint (interior (HalfWindow.chartHalfDisk F true))
      (interior (HalfWindow.chartHalfDisk F false)) := by
  rw [HalfWindow.chartHalfDisk_inside hJ hFi,
    HalfWindow.chartHalfDisk_inside hJ hFi]
  apply Set.disjoint_left.mpr
  rintro y ⟨z, hz, hzy⟩ ⟨u, hu, huy⟩
  have hzu : z = u := hFi (hzy.trans huy.symm)
  subst u
  have hp := hz.2
  have hn := hu.2
  change 0 < z.1.im at hp
  change 0 < -z.1.im at hn
  linarith

/-- Positive parameters of a normal cannot change chart half-side without
meeting raw. Connectedness supplies the whole initial interval in one side. -/
theorem select_side (hJ : JordanSchoenflies) {R : Set Space}
    (F : C(GenusTwo.Disk, Space)) (hFi : Function.Injective F)
    (hFR : ∀ z, F z ∈ R ↔ z.1.im = 0)
    (g : C(unitInterval, Space)) (h0 : F ⟨0, by simp⟩ = g 0)
    (hg : ∀ t, 0 < t → g t ∉ R) :
    ∃ b : Bool, ∃ ε : unitInterval, 0 < ε ∧
      ∀ t, 0 < t → t ≤ ε → g t ∈ interior (HalfWindow.chartHalfDisk F b) := by
  let U := F '' {z : GenusTwo.Disk | ‖z.1‖ < 1 / 2}
  have hU : IsOpen U := HalfWindow.small_round_image_open hJ hFi
  have hcenter : F ⟨0, by simp⟩ ∈ U := ⟨⟨0, by simp⟩, by simp, rfl⟩
  obtain ⟨ε, hε, hprefix⟩ := initial_open_segment g hU (h0 ▸ hcenter)
  let S := g '' Set.Ioc (0 : unitInterval) ε
  have hpre : IsPreconnected S := isPreconnected_Ioc.image g g.continuous.continuousOn
  have hcover : S ⊆ interior (HalfWindow.chartHalfDisk F true) ∪
      interior (HalfWindow.chartHalfDisk F false) := by
    rintro y ⟨t, ht, rfl⟩
    obtain ⟨z, hz, hzg⟩ := hprefix t ht.2
    have him : z.1.im ≠ 0 := fun he ↦ hg t ht.1 (hzg ▸ (hFR z).mpr he)
    rcases lt_or_gt_of_ne him with hn | hp
    · right
      rw [HalfWindow.chartHalfDisk_inside hJ hFi]
      exact ⟨z, ⟨hz, by change 0 < -z.1.im; linarith⟩, hzg⟩
    · left
      rw [HalfWindow.chartHalfDisk_inside hJ hFi]
      exact ⟨z, ⟨hz, hp⟩, hzg⟩
  rcases hpre.subset_or_subset isOpen_interior isOpen_interior
      (half_interiors_disjoint hJ hFi) hcover with hp | hn
  · exact ⟨true, ε, hε, fun t ht hte ↦ hp ⟨t, ⟨ht, hte⟩, rfl⟩⟩
  · exact ⟨false, ε, hε, fun t ht hte ↦ hn ⟨t, ⟨ht, hte⟩, rfl⟩⟩

/-- A free raw chart and the current normal supply all the physical window
guards and the genuine entry required by supported normal matching. -/
theorem exists_window (hJ : JordanSchoenflies) {R A : Set Space}
    (F : C(GenusTwo.Disk, Space)) (hFi : Function.Injective F)
    (hFm : Disjoint (Set.range F) marks)
    (hFR : ∀ z, F z ∈ R ↔ z.1.im = 0)
    (hOld : A ∩ Set.range F ⊆ R)
    (g : C(unitInterval, Space)) (h0 : F ⟨0, by simp⟩ = g 0)
    (h1 : g 1 ∉ Set.range F) (hg : ∀ t, 0 < t → g t ∉ R) :
    ∃ b : Bool, ∃ _P : DiskPatch (HalfWindow.chartHalfDisk F b),
      Disjoint (HalfWindow.chartHalfDisk F b) marks ∧
      Disjoint R (interior (HalfWindow.chartHalfDisk F b)) ∧
      Disjoint A (interior (HalfWindow.chartHalfDisk F b)) ∧
      g 0 ∈ frontier (HalfWindow.chartHalfDisk F b) ∧
      g 1 ∉ HalfWindow.chartHalfDisk F b ∧
      (∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε →
        g t ∈ interior (HalfWindow.chartHalfDisk F b)) := by
  obtain ⟨b, ε, hε, hentry⟩ := select_side hJ F hFi hFR g h0 hg
  obtain ⟨P⟩ := HalfWindow.chartHalfDisk_patch hJ hFi b
  have hWF : HalfWindow.chartHalfDisk F b ⊆ Set.range F := by
    rw [HalfWindow.chartHalfDisk_carrier]
    rintro y ⟨z, _, rfl⟩
    exact Set.mem_range_self z
  have hR : Disjoint R (interior (HalfWindow.chartHalfDisk F b)) := by
    rw [HalfWindow.chartHalfDisk_inside hJ hFi]
    apply Set.disjoint_left.mpr
    rintro y hy ⟨z, hz, rfl⟩
    have him := (hFR z).mp hy
    have hh := hz.2
    cases b <;> simp [HalfWindow.height, him] at hh
  have hA : Disjoint A (interior (HalfWindow.chartHalfDisk F b)) := by
    apply Set.disjoint_left.mpr
    intro y hy hi
    exact Set.disjoint_left.mp hR (hOld ⟨hy, hWF (interior_subset hi)⟩) hi
  refine ⟨b, P, HalfWindow.chartHalfDisk_no_marks b hFm, hR, hA, ?_,
    fun hy ↦ h1 (hWF hy), ε, hε, fun t ht hte ↦ hentry t ht hte.le⟩
  rw [← h0]
  exact HalfWindow.chartHalfDisk_center_frontier hJ hFi b

end Topo.MarkedSphere.ArcSurgeryTaskSide.NormalEntry
