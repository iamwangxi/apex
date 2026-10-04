import Topo.ArcSurgeryTaskSideAxes
import Topo.LiftForwardAdjacencyConeAtlas
import Topo.ArcCrossingControl

/-! Actual local disk pieces at the marked endpoint of an embedded interval.
The only inputs are the frozen single-arc taming and Jordan statements. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.Endpoints
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery Topo.BranchRadialNormalization

def scaledAngle (ε α : ℝ) (z : ℂ) : ℂ := phase α * ((ε : ℂ) * z)

theorem scaledAngle_norm {ε : ℝ} (hε : 0 ≤ ε) (α : ℝ) (z : ℂ) :
    ‖scaledAngle ε α z‖ = ε * ‖z‖ := by
  simp [scaledAngle, abs_of_nonneg hε]

theorem scaledAngle_injective {ε : ℝ} (hε : 0 < ε) (α : ℝ) :
    Function.Injective (scaledAngle ε α) := by
  intro z u he
  have hp : phase α ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_phase]; norm_num)
  have he' := mul_left_cancel₀ hp he
  have hεc : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  exact mul_left_cancel₀ hεc he'

theorem scaledAngle_mem_graph {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R)
    (α : ℝ) (z : GenusTwo.Disk) :
    scaledAngle ε α z.1 ∈ graph (fun _ ↦ α) R ↔ z.1.im = 0 ∧ 0 ≤ z.1.re := by
  have hp : phase α ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_phase]; norm_num)
  constructor
  · rintro ⟨r, hr, he⟩
    have he' : (ε : ℂ) * z.1 = (r : ℂ) := by
      apply mul_left_cancel₀ hp
      simpa only [scaledAngle, polar, mul_comm (phase α) (r : ℂ)] using he
    have hi := congrArg Complex.im he'
    have hre := congrArg Complex.re he'
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.mul_re, sub_zero] at hi hre
    exact ⟨(mul_eq_zero.mp hi).resolve_left hε.ne', by nlinarith [hr.1]⟩
  · rintro ⟨hi, hr⟩
    refine ⟨ε * z.1.re, ⟨mul_nonneg hε.le hr, ?_⟩, ?_⟩
    · have hz : z.1.re ≤ 1 := (Complex.re_le_norm _).trans (mem_closedBall_zero_iff.mp z.2)
      exact (mul_le_of_le_one_right hε.le hz).trans hεR
    · have he : (ε : ℂ) * z.1 = ((ε * z.1.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [hi]
      simp only [scaledAngle, he, polar]
      exact mul_comm _ _

/-- A real small endpoint chart of any marked embedded interval. -/
theorem exists_endpoint_ray_chart (ht : RelativeTameness) {Z : Set Space}
    (w : SegmentWitness Z) {k : Mark} (hk : mark k ∈ Z)
    {O : Set Space} (hO : IsOpen O) (hkO : mark k ∈ O) :
    ∃ F : C(GenusTwo.Disk, Space), Function.Injective F ∧ F ⟨0, by simp⟩ = mark k ∧
      Set.range F ⊆ O ∧ (∀ z, F z ∈ Z ↔ z.1.im = 0 ∧ 0 ≤ z.1.re) := by
  let a : Arc := ⟨Z, Or.inl ⟨w⟩⟩
  obtain ⟨H, hPL⟩ := tame_arc ht a
  let h := isotopySlice H 1
  have hk' : mark k ∈ h.1 '' Z := ⟨mark k, hk, h.2 k⟩
  obtain ⟨R, hR, α, hEq⟩ := Topo.LiftForwardAdjacency.PL_radial_graph (w.map h) hk' hPL
  let j : ℂ → Space := h.1.symm ∘ Topo.LiftForwardAdjacency.coneAt k
  have hj : IsOpenEmbedding j := h.1.symm.isOpenEmbedding.comp (Topo.LiftForwardAdjacency.coneAt_openEmbedding k)
  have hj0 : j 0 = mark k := by
    change h.1.symm (Topo.LiftForwardAdjacency.coneAt k 0) = mark k
    rw [Topo.LiftForwardAdjacency.coneAt_center]
    exact h.symm.2 k
  have hgerm : ∀ z : ℂ, ‖z‖ ≤ R → (j z ∈ Z ↔ z ∈ graph (fun _ ↦ α) R) := by
    intro z hz
    constructor
    · intro hZ
      have hh : Topo.LiftForwardAdjacency.coneAt k z ∈ (h.1 '' Z) ∩ carrier (Topo.LiftForwardAdjacency.coneAt k) R := by
        refine ⟨⟨j z, hZ, ?_⟩, ?_⟩
        · simp [j]
        · rw [carrier_eq]
          exact ⟨z, mem_closedBall_zero_iff.mpr hz, rfl⟩
      rw [hEq] at hh
      obtain ⟨u, hu, he⟩ := hh
      exact ((Topo.LiftForwardAdjacency.coneAt_openEmbedding k).injective he) ▸ hu
    · intro hzgraph
      have hh : Topo.LiftForwardAdjacency.coneAt k z ∈ (h.1 '' Z) ∩ carrier (Topo.LiftForwardAdjacency.coneAt k) R := by
        rw [hEq]
        exact ⟨z, hzgraph, rfl⟩
      obtain ⟨x, hx, he⟩ := hh.1
      have hxj : x = j z := by
        change x = h.1.symm (Topo.LiftForwardAdjacency.coneAt k z)
        rw [← he, Homeomorph.symm_apply_apply]
      exact hxj ▸ hx
  have hpre : IsOpen (j ⁻¹' O) := hO.preimage hj.continuous
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.mp hpre 0 (by
    change j 0 ∈ O
    rw [hj0]
    exact hkO)
  let ε := min R (δ / 2)
  have hε : 0 < ε := lt_min hR (by linarith)
  have hεR : ε ≤ R := min_le_left _ _
  have hεδ : ε < δ := (min_le_right R (δ / 2)).trans_lt (by linarith)
  let F : C(GenusTwo.Disk, Space) :=
    ⟨fun z ↦ j (scaledAngle ε α z.1), by
      apply hj.continuous.comp
      unfold scaledAngle
      fun_prop⟩
  have hFi : Function.Injective F := hj.injective.comp
    ((scaledAngle_injective hε α).comp Subtype.val_injective)
  have hnorm : ∀ z : GenusTwo.Disk, ‖scaledAngle ε α z.1‖ ≤ ε := by
    intro z
    rw [scaledAngle_norm hε.le]
    exact mul_le_of_le_one_right hε.le (mem_closedBall_zero_iff.mp z.2)
  refine ⟨F, hFi, ?_, ?_, ?_⟩
  · change j (scaledAngle ε α 0) = mark k
    simpa [scaledAngle] using hj0
  · rintro x ⟨z, rfl⟩
    apply hδO
    rw [Metric.mem_ball, dist_zero_right]
    exact (hnorm z).trans_lt hεδ
  · intro z
    change j (scaledAngle ε α z.1) ∈ Z ↔ _
    rw [hgerm _ ((hnorm z).trans hεR), scaledAngle_mem_graph hε hεR]

/-- The endpoint ray bounds an actual free local quarter-disk piece.
No regular-neighbourhood existence statement is used as a parameter. -/
theorem exists_endpoint_disk (ht : RelativeTameness) (hJ : JordanSchoenflies)
    {Z : Set Space} (w : SegmentWitness Z) {k : Mark} (hk : mark k ∈ Z)
    {O : Set Space} (hO : IsOpen O) (hkO : mark k ∈ O) :
    ∃ K : Set Space, ∃ _P : DiskPatch K, ∃ U : Set Space,
      IsOpen U ∧ mark k ∈ U ∧ U ⊆ O ∧ K ⊆ O ∧
      Z ∩ U ⊆ frontier K ∧ Disjoint Z (interior K) := by
  obtain ⟨F, hFi, hF0, hFO, hray⟩ := exists_endpoint_ray_chart ht w hk hO hkO
  obtain ⟨P⟩ := Quarter.disk_patch hJ hFi
  let U := F '' {z : GenusTwo.Disk | ‖z.1‖ < 1 / 2}
  refine ⟨Quarter.disk F, P, U, HalfWindow.small_round_image_open hJ hFi,
    ⟨⟨0, by simp⟩, by simp, hF0⟩,
    (by rintro x ⟨z, _, rfl⟩; exact hFO (Set.mem_range_self z)), ?_, ?_, ?_⟩
  · rw [Quarter.disk_carrier]
    rintro x ⟨z, _, rfl⟩
    exact hFO (Set.mem_range_self z)
  · rintro x ⟨hx, z, hz, rfl⟩
    have hr := (hray z).mp hx
    exact Quarter.horizontal_vertical_frontier hJ hFi ⟨hz.le, hr.2, by rw [hr.1]⟩ (Or.inl hr.1)
  · rw [Quarter.disk_inside hJ hFi]
    apply Set.disjoint_left.mpr
    rintro x hx ⟨z, hz, rfl⟩
    exact hz.2.2.ne' ((hray z).mp hx).1

end Topo.MarkedSphere.ArcSurgeryTaskSide.Endpoints
