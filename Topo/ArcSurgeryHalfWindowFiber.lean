import Topo.ArcSurgeryHalfWindowLeg

/-! Continuity supplies entry, and the actual radial fiber supplies a proper prefix. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery.HalfWindow
open ClassicalInputs Topo.PLBigonSurgery

theorem entry_from_relative_neighborhood {E D U : Set Space} (g : C(unitInterval, Space))
    (hU : IsOpen U) (h0U : g 0 ∈ U) (hUI : U ∩ interior E ⊆ interior D)
    (hgI : ∀ t, 0 < t → g t ∈ interior E) :
    ∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε → g t ∈ interior D := by
  have hn : g ⁻¹' U ∈ 𝓝 (0 : unitInterval) := g.continuous.continuousAt (hU.mem_nhds h0U)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  let ε : unitInterval := ⟨min (r / 2) (1 / 2), by
    constructor
    · exact le_min (by linarith) (by norm_num)
    · exact (min_le_right _ _).trans (by norm_num)⟩
  have hε : 0 < ε := by
    change (0 : ℝ) < min (r / 2) (1 / 2)
    exact lt_min (by linarith) (by norm_num)
  refine ⟨ε, hε, ?_⟩
  intro t ht0 htε
  apply hUI
  refine ⟨hball ?_, hgI t ht0⟩
  change dist t (0 : unitInterval) < r
  rw [Subtype.dist_eq, Real.dist_eq]
  change |(t : ℝ) - 0| < r
  rw [sub_zero, abs_of_nonneg t.2.1]
  have ht : (t : ℝ) < min (r / 2) (1 / 2) := htε
  linarith [min_le_left (r / 2) (1 / 2)]

def fiberDisk (z : Circle) : C(unitInterval, GenusTwo.Disk) :=
  ⟨fun s ↦ ⟨((1 - (s : ℝ) : ℝ) : ℂ) * (z : ℂ), by
    apply mem_closedBall_zero_iff.mpr
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr s.2.2), Circle.norm_coe, mul_one]
    linarith [s.2.1]⟩, by
    apply Continuous.subtype_mk
    fun_prop⟩

theorem fiberDisk_norm (z : Circle) (s : unitInterval) :
    ‖(fiberDisk z s).1‖ = 1 - (s : ℝ) := by
  change ‖((1 - (s : ℝ) : ℝ) : ℂ) * (z : ℂ)‖ = _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr s.2.2), Circle.norm_coe, mul_one]

theorem fiberDisk_injective (z : Circle) : Function.Injective (fiberDisk z) := by
  intro s t he
  have hn := congrArg (fun w : GenusTwo.Disk ↦ ‖w.1‖) he
  rw [fiberDisk_norm, fiberDisk_norm] at hn
  exact Subtype.ext (by linarith)

@[simp] theorem fiberDisk_zero (z : Circle) : fiberDisk z 0 = GenusTwo.boundaryPoint z := by
  apply Subtype.ext
  simp [fiberDisk, GenusTwo.boundaryPoint]

@[simp] theorem fiberDisk_one (z : Circle) : fiberDisk z 1 = ⟨0, by simp⟩ := by
  apply Subtype.ext
  simp [fiberDisk]

def radialFiber {E : Set Space} (P : DiskPatch E) (z : Circle) : C(unitInterval, Space) :=
  (DiskArc.Patch.patchCoordinates P).map.comp (fiberDisk z)

theorem radialFiber_injective {E : Set Space} (P : DiskPatch E) (z : Circle) :
    Function.Injective (radialFiber P z) :=
  (DiskArc.Patch.patchCoordinates P).injective.comp (fiberDisk_injective z)

theorem radialFiber_inside {E : Set Space} (P : DiskPatch E) (z : Circle)
    (t : unitInterval) (ht : 0 < t) : radialFiber P z t ∈ interior E := by
  apply (DiskArc.Patch.patchCoordinates P).inside _ |>.mpr
  rw [fiberDisk_norm]
  have ht' : 0 < (t : ℝ) := ht
  linarith

theorem half_window_with_proper_prefix (hJ : JordanSchoenflies) {E : Set Space}
    (P : DiskPatch E) {F : C(GenusTwo.Disk, Space)} (hFi : Function.Injective F)
    (hfront : ∀ z, F z ∈ frontier E ↔ z.1.im = 0)
    (g : C(unitInterval, Space)) (hgi : Function.Injective g)
    (hstart : g 0 = F ⟨0, by simp⟩) (hfinish : g 1 ∉ Set.range F)
    (hgI : ∀ t, 0 < t → g t ∈ interior E) :
    ∃ positive : Bool, ∃ Q : DiskPatch (chartHalfDisk F positive),
      chartHalfDisk F positive ⊆ E ∧ ∃ τ : unitInterval, 0 < τ ∧ ∃ e : ProperDiskArc,
        (Q.chart (e.param 0)).1 = g 0 ∧ (Q.chart (e.param 1)).1 = g τ ∧
        Subtype.val '' (Q.chart '' Set.range e.param) = g '' Set.Icc (0 : unitInterval) τ := by
  obtain ⟨positive, U, hU, h0U, _, hUI, hDE⟩ :=
    chartHalfDisk_relative_neighborhood hJ P hFi hfront
  obtain ⟨Q⟩ := chartHalfDisk_patch hJ hFi positive
  have h0 : g 0 ∈ frontier (chartHalfDisk F positive) :=
    hstart ▸ chartHalfDisk_center_frontier hJ hFi positive
  have h1 : g 1 ∉ chartHalfDisk F positive := by
    rintro ⟨w, hw⟩
    exact hfinish ⟨halfEmbedding positive w, hw⟩
  obtain ⟨τ, hτ, e, he0, he1, he⟩ := proper_prefix_of_entry Q g hgi h0 h1
    (entry_from_relative_neighborhood g hU (hstart ▸ h0U) hUI hgI)
  exact ⟨positive, Q, hDE, τ, hτ, e, he0, he1, he⟩

end Topo.MarkedSphere.HatcherSurgery.HalfWindow
