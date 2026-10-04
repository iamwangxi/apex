import Topo.PLBigonSurgeryCornerSectors

/-!
# Two opposite interior quadrants are impossible

If two opposite quadrants of a corner disk were inside the bigon, both halves of the real axis
(through the corner) would lie in `a ∩ W = L`.  But the corner is an endpoint of the arc `L`, and
a continuous injective chart of an interval cannot enter an arc on both sides of an endpoint.
-/

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

/-- A continuous injective chart of an interval cannot pass through an endpoint of an embedded
interval while staying inside it. -/
theorem arc_endpoint_one_sided {X : Type*} [TopologicalSpace X] [T2Space X]
    (e : C(unitInterval, X)) (he : Function.Injective e) (γ : ℝ → X) (hγ : Continuous γ)
    (hγi : Set.InjOn γ (Set.Icc (-1) 1)) (hrange : ∀ x, γ x ∈ Set.range e)
    (h0 : γ 0 = e 0 ∨ γ 0 = e 1) : False := by
  have hemb : Topology.IsEmbedding e := (e.continuous.isClosedEmbedding he).isEmbedding
  let ρ : Set.range e ≃ₜ unitInterval := hemb.toHomeomorph.symm
  let f : ℝ → ℝ := fun x ↦ (ρ ⟨γ x, hrange x⟩ : ℝ)
  have hfc : Continuous f :=
    continuous_subtype_val.comp (ρ.continuous.comp (hγ.subtype_mk hrange))
  have hfi : Set.InjOn f (Set.Icc (-1) 1) := by
    intro x hx y hy h
    have h' : ρ ⟨γ x, hrange x⟩ = ρ ⟨γ y, hrange y⟩ := Subtype.ext h
    have h'' := ρ.injective h'
    exact hγi hx hy (congrArg Subtype.val h'')
  have hfr : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := fun x ↦ (ρ ⟨γ x, hrange x⟩).2
  have hf0 : f 0 = 0 ∨ f 0 = 1 := by
    rcases h0 with h | h
    · left
      have : ρ ⟨γ 0, hrange 0⟩ = 0 := by
        apply hemb.toHomeomorph.injective
        rw [show hemb.toHomeomorph (ρ ⟨γ 0, hrange 0⟩) = ⟨γ 0, hrange 0⟩ from
          hemb.toHomeomorph.apply_symm_apply _]
        exact Subtype.ext h
      exact congrArg Subtype.val this
    · right
      have : ρ ⟨γ 0, hrange 0⟩ = 1 := by
        apply hemb.toHomeomorph.injective
        rw [show hemb.toHomeomorph (ρ ⟨γ 0, hrange 0⟩) = ⟨γ 0, hrange 0⟩ from
          hemb.toHomeomorph.apply_symm_apply _]
        exact Subtype.ext h
      exact congrArg Subtype.val this
  have hm1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_refl _, by norm_num⟩
  have h0m : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1m : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_refl _⟩
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (by norm_num : (-1 : ℝ) ≤ 1)
      hfc.continuousOn hfi with hmono | hanti
  · have hl : f (-1) < f 0 := hmono hm1 h0m (by norm_num)
    have hr : f 0 < f 1 := hmono h0m h1m (by norm_num)
    rcases hf0 with h | h
    · linarith [(hfr (-1)).1]
    · linarith [(hfr 1).2]
  · have hl : f 0 < f (-1) := hanti hm1 h0m (by norm_num)
    have hr : f 1 < f 0 := hanti h0m h1m (by norm_num)
    rcases hf0 with h | h
    · linarith [(hfr 1).1]
    · linarith [(hfr (-1)).2]

/-- Clamp to `[-1, 1]`. -/
def clampR (x : ℝ) : ℝ := max (-1) (min 1 x)

theorem clampR_continuous : Continuous clampR :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clampR_le (x : ℝ) : |clampR x| ≤ 1 := by
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem clampR_of_mem {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : clampR x = x := by
  unfold clampR
  rw [min_eq_right hx.2, max_eq_right hx.1]

/-- A point of the real axis of the unit disk, depending continuously on `x : ℝ`. -/
def realDiskPoint (x : ℝ) : GenusTwo.Disk :=
  ⟨((clampR x / 2 : ℝ) : ℂ), by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_div]
    have := clampR_le x
    norm_num
    linarith⟩

theorem realDiskPoint_continuous : Continuous realDiskPoint :=
  Continuous.subtype_mk (Complex.continuous_ofReal.comp (clampR_continuous.div_const 2)) _

theorem realDiskPoint_im (x : ℝ) : (realDiskPoint x).1.im = 0 := by
  simp [realDiskPoint]

theorem realDiskPoint_re (x : ℝ) : (realDiskPoint x).1.re = clampR x / 2 := by
  simp [realDiskPoint]

theorem realDiskPoint_norm (x : ℝ) : ‖(realDiskPoint x).1‖ < 1 := by
  change ‖((clampR x / 2 : ℝ) : ℂ)‖ < 1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div]
  have := clampR_le x
  norm_num
  linarith

theorem realDiskPoint_injOn : Set.InjOn realDiskPoint (Set.Icc (-1) 1) := by
  intro x hx y hy h
  have h' := congrArg (fun p : GenusTwo.Disk ↦ p.1.re) h
  simp only [realDiskPoint_re] at h'
  rw [clampR_of_mem hx, clampR_of_mem hy] at h'
  linarith

theorem realDiskPoint_zero : realDiskPoint 0 = ⟨0, by simp⟩ := by
  apply Subtype.ext
  simp [realDiskPoint, clampR]

/-- Two opposite interior quadrants of a corner disk at an endpoint of `L` are impossible. -/
theorem not_opposite (hJ : JordanSchoenflies) {a b : Arc} (hab : FiniteCrossings a b)
    (W : EmptyBigon a b) {F : C(GenusTwo.Disk, Space)} (hFi : Function.Injective F)
    (hFa : ∀ z, F z ∈ a.1 ↔ z.1.im = 0) {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (h1 : ∀ w ∈ sector s t, F w ∈ W.carrier) (h2 : ∀ w ∈ sector (-s) (-t), F w ∈ W.carrier)
    (hend : F ⟨0, by simp⟩ = W.left 0 ∨ F ⟨0, by simp⟩ = W.left 1) : False := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have ht0 : t ≠ 0 := by rcases ht with rfl | rfl <;> norm_num
  have hrange : ∀ x : ℝ, F (realDiskPoint x) ∈ Set.range W.left := by
    intro x
    have hW : F (realDiskPoint x) ∈ W.carrier := by
      rcases le_or_gt 0 ((realDiskPoint x).1.re * s) with hge | hlt
      · exact image_closedSector_subset W hs0 ht0 h1 (realDiskPoint_norm x) hge
          (by rw [realDiskPoint_im, zero_mul])
      · exact image_closedSector_subset W (neg_ne_zero.mpr hs0) (neg_ne_zero.mpr ht0) h2
          (realDiskPoint_norm x) (by rw [mul_neg]; linarith)
          (by rw [realDiskPoint_im, zero_mul])
    have hA : F (realDiskPoint x) ∈ a.1 := (hFa _).mpr (realDiskPoint_im x)
    rw [← a_inter_carrier hJ hab W]
    exact ⟨hA, hW⟩
  refine arc_endpoint_one_sided W.left W.left_embedding (fun x ↦ F (realDiskPoint x))
    (F.continuous.comp realDiskPoint_continuous) ?_ hrange ?_
  · intro x hx y hy h
    exact realDiskPoint_injOn hx hy (hFi h)
  · rw [realDiskPoint_zero]
    exact hend

end Topo.PLBigonSurgery
