import Topo.PLBigonSurgeryArcExit

/-!
# The arc `a` inside a three-quarter corner disk

For a corner chart `F` with `a` the real axis, `a ∩ K` is exactly the image of the real segment
`[-pmR, pmR]`; in particular it is connected.
-/

noncomputable section
open Set Topology Real

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

/-- The real segment of the chart, in disk coordinates. -/
def realSeg : Set GenusTwo.Disk := {z | z.1.im = 0 ∧ ‖z.1‖ ≤ pmR}

theorem realSeg_isPreconnected : IsPreconnected realSeg := by
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  have he : Subtype.val '' realSeg = Metric.closedBall (0 : ℂ) pmR ∩ {z : ℂ | z.im = 0} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨mem_closedBall_zero_iff.mpr hw.2, hw.1⟩
    · rintro ⟨hz, him⟩
      refine ⟨⟨z, ?_⟩, ⟨him, mem_closedBall_zero_iff.mp hz⟩, rfl⟩
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        (mem_closedBall_zero_iff.mp hz).trans pmR_lt_one.le
  rw [he]
  have hc : Convex ℝ {z : ℂ | z.im = 0} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    simp [hx, hy]
  exact ((convex_closedBall _ _).inter hc).isPreconnected

theorem realSeg_nonempty : realSeg.Nonempty := by
  refine ⟨⟨0, by simp⟩, ?_, ?_⟩
  · rfl
  · change ‖(0 : ℂ)‖ ≤ pmR
    simpa using pmR_pos.le

theorem realSeg_subset_closure : realSeg ⊆ closure pacRegion := by
  intro z hz
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hp := pmR_pos
  have hp1 := pmR_lt_one
  set δ : ℝ := min (1 / 2) (ε / (2 * pmR)) with hδ
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδε : δ ≤ ε / (2 * pmR) := min_le_right _ _
  let v : ℂ := ((1 - δ : ℝ) : ℂ) * z.1 - ((δ * pmR / 2 : ℝ) : ℂ) * Complex.I
  have hzn : ‖z.1‖ ≤ pmR := hz.2
  have hvn : ‖v‖ < pmR := by
    calc ‖v‖ ≤ ‖((1 - δ : ℝ) : ℂ) * z.1‖ + ‖((δ * pmR / 2 : ℝ) : ℂ) * Complex.I‖ :=
          norm_sub_le _ _
      _ = (1 - δ) * ‖z.1‖ + δ * pmR / 2 := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
          abs_of_nonneg (by positivity)]
        ring
      _ ≤ (1 - δ) * pmR + δ * pmR / 2 := by
        have : (1 - δ) * ‖z.1‖ ≤ (1 - δ) * pmR :=
          mul_le_mul_of_nonneg_left hzn (by linarith)
        linarith
      _ < pmR := by nlinarith
  refine ⟨dpt v (hvn.le.trans pmR_lt_one.le), ⟨hvn, ?_⟩, ?_⟩
  · rintro ⟨_, him⟩
    have hv : v.im = -(δ * pmR / 2) := by simp [v, hz.1]
    change 0 ≤ v.im at him
    rw [hv] at him
    nlinarith
  · rw [Subtype.dist_eq, dist_eq_norm]
    change ‖z.1 - v‖ < ε
    have hsub : z.1 - v = ((δ : ℝ) : ℂ) * z.1 + ((δ * pmR / 2 : ℝ) : ℂ) * Complex.I := by
      simp only [v]
      push_cast
      ring
    rw [hsub]
    calc ‖((δ : ℝ) : ℂ) * z.1 + ((δ * pmR / 2 : ℝ) : ℂ) * Complex.I‖
        ≤ ‖((δ : ℝ) : ℂ) * z.1‖ + ‖((δ * pmR / 2 : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = δ * ‖z.1‖ + δ * pmR / 2 := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hδpos.le,
          abs_of_nonneg (by positivity)]
        ring
      _ ≤ δ * pmR + δ * pmR / 2 := by
        have : δ * ‖z.1‖ ≤ δ * pmR := mul_le_mul_of_nonneg_left hzn hδpos.le
        linarith
      _ < ε := by
        have h1 : δ * pmR ≤ ε / 2 := by
          calc δ * pmR ≤ ε / (2 * pmR) * pmR := mul_le_mul_of_nonneg_right hδε hp.le
            _ = ε / 2 := by field_simp
        linarith

theorem a_inter_pac {a : Arc} {F : C(GenusTwo.Disk, Space)} (hFi : Function.Injective F)
    (hFa : ∀ z, F z ∈ a.1 ↔ z.1.im = 0) :
    a.1 ∩ closure (F '' pacRegion) = F '' realSeg := by
  have hemb := F.continuous.isClosedEmbedding hFi
  apply Set.Subset.antisymm
  · rintro x ⟨hxa, hxK⟩
    rw [hemb.closure_image_eq] at hxK
    obtain ⟨z, hz, rfl⟩ := hxK
    obtain ⟨hzn, _⟩ := closure_minimal pacRegion_subset_closed pacClosed_isClosed hz
    exact ⟨z, ⟨(hFa z).mp hxa, hzn⟩, rfl⟩
  · rintro x ⟨z, hz, rfl⟩
    refine ⟨(hFa z).mpr hz.1, ?_⟩
    rw [hemb.closure_image_eq]
    exact ⟨z, realSeg_subset_closure hz, rfl⟩

theorem a_inter_pac_isConnected {a : Arc} {F : C(GenusTwo.Disk, Space)}
    (hFi : Function.Injective F) (hFa : ∀ z, F z ∈ a.1 ↔ z.1.im = 0) :
    IsConnected (a.1 ∩ closure (F '' pacRegion)) := by
  rw [a_inter_pac hFi hFa]
  exact ⟨realSeg_nonempty.image F, realSeg_isPreconnected.image F F.continuous.continuousOn⟩

/-- (G-a1): `a ∩ E` is connected, for `E = W ∪ K_p ∪ K_q`. -/
theorem a_inter_E_isConnected (hJ : JordanSchoenflies) {a b : Arc} (hab : FiniteCrossings a b)
    (W : EmptyBigon a b) {Fp Fq : C(GenusTwo.Disk, Space)} (hFpi : Function.Injective Fp)
    (hFpa : ∀ z, Fp z ∈ a.1 ↔ z.1.im = 0) (hp0 : Fp ⟨0, by simp⟩ ∈ Set.range W.left)
    (hFqi : Function.Injective Fq) (hFqa : ∀ z, Fq z ∈ a.1 ↔ z.1.im = 0)
    (hq0 : Fq ⟨0, by simp⟩ ∈ Set.range W.left) :
    IsConnected (a.1 ∩ (W.carrier ∪ closure (Fp '' pacRegion) ∪ closure (Fq '' pacRegion))) := by
  have hL : IsConnected (a.1 ∩ W.carrier) := by
    rw [a_inter_carrier hJ hab W]
    exact isConnected_range W.left.continuous
  have hKp := a_inter_pac_isConnected hFpi hFpa
  have hKq := a_inter_pac_isConnected hFqi hFqa
  have hpmem : Fp ⟨0, by simp⟩ ∈ a.1 ∩ closure (Fp '' pacRegion) := by
    rw [a_inter_pac hFpi hFpa]
    exact ⟨⟨0, by simp⟩, ⟨rfl, by
      change ‖(0 : ℂ)‖ ≤ pmR
      simpa using pmR_pos.le⟩, rfl⟩
  have hqmem : Fq ⟨0, by simp⟩ ∈ a.1 ∩ closure (Fq '' pacRegion) := by
    rw [a_inter_pac hFqi hFqa]
    exact ⟨⟨0, by simp⟩, ⟨rfl, by
      change ‖(0 : ℂ)‖ ≤ pmR
      simpa using pmR_pos.le⟩, rfl⟩
  have hpL : Fp ⟨0, by simp⟩ ∈ a.1 ∩ W.carrier := by
    rw [a_inter_carrier hJ hab W]
    exact hp0
  have hqL : Fq ⟨0, by simp⟩ ∈ a.1 ∩ W.carrier := by
    rw [a_inter_carrier hJ hab W]
    exact hq0
  have h1 : IsConnected ((a.1 ∩ W.carrier) ∪ (a.1 ∩ closure (Fp '' pacRegion))) :=
    hL.union ⟨_, hpL, hpmem⟩ hKp
  have h2 : IsConnected (((a.1 ∩ W.carrier) ∪ (a.1 ∩ closure (Fp '' pacRegion))) ∪
      (a.1 ∩ closure (Fq '' pacRegion))) :=
    h1.union ⟨_, Or.inl hqL, hqmem⟩ hKq
  have heq : a.1 ∩ (W.carrier ∪ closure (Fp '' pacRegion) ∪ closure (Fq '' pacRegion)) =
      ((a.1 ∩ W.carrier) ∪ (a.1 ∩ closure (Fp '' pacRegion))) ∪
        (a.1 ∩ closure (Fq '' pacRegion)) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union]
    tauto
  rw [heq]
  exact h2

end Topo.PLBigonSurgery
