import Topo.PLBigonSurgeryCornerQuadrant

/-!
# Sectors of a corner disk

Sign-indexed open quadrants of the unit disk, openness of images of open subsets of the open
disk under an embedded chart, the closed-sector closure lemma, and the exclusion of two
adjacent interior quadrants.  Everything is derived from the already proved
Jordan--Schoenflies consequences; no new input is used.
-/

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

/-- The open quadrant of the open unit disk with sign data `(s, t)`. -/
def sector (s t : ℝ) : Set GenusTwo.Disk :=
  {w | ‖w.1‖ < 1 ∧ 0 < w.1.re * s ∧ 0 < w.1.im * t}

theorem quadrantOf_eq_sector (z : GenusTwo.Disk) :
    quadrantOf z = sector z.1.re z.1.im := rfl

theorem sector_same_sign {s x y : ℝ} (hx : 0 < x * s) (hy : 0 < y * s) : 0 < x * y := by
  have hs : 0 < s * s := by
    rcases lt_trichotomy s 0 with h0 | h0 | h0
    · nlinarith
    · subst h0
      simp at hx
    · nlinarith
  have h : 0 < x * y * (s * s) := by
    calc 0 < (x * s) * (y * s) := mul_pos hx hy
      _ = x * y * (s * s) := by ring
  exact (mul_pos_iff_of_pos_right hs).mp h

theorem sector_constant {a b : Arc} (W : EmptyBigon a b) {F : C(GenusTwo.Disk, Space)}
    (hFa : ∀ z, F z ∈ a.1 ↔ z.1.im = 0) (hFb : ∀ z, F z ∈ b.1 ↔ z.1.re = 0)
    {s t : ℝ} {w w' : GenusTwo.Disk} (hw : w ∈ sector s t) (hw' : w' ∈ sector s t) :
    F w ∈ W.carrier ↔ F w' ∈ W.carrier := by
  have hre' : w'.1.re ≠ 0 := fun h ↦ by
    have := hw'.2.1
    rw [h, zero_mul] at this
    exact lt_irrefl _ this
  have him' : w'.1.im ≠ 0 := fun h ↦ by
    have := hw'.2.2
    rw [h, zero_mul] at this
    exact lt_irrefl _ this
  exact corner_quadrant_constant W hFa hFb hw'.1 hre' him'
    ⟨hw.1, sector_same_sign hw.2.1 hw'.2.1, sector_same_sign hw.2.2 hw'.2.2⟩

/-- Images of open subsets of the open disk under an embedded chart are open in the sphere. -/
theorem corner_image_open (hJ : JordanSchoenflies) {F : C(GenusTwo.Disk, Space)}
    (hFi : Function.Injective F) {H : Set GenusTwo.Disk} (hH : IsOpen H)
    (hHd : H ⊆ SurfaceCurves.diskInterior) : IsOpen (F '' H) := by
  have hemb : Topology.IsEmbedding F := (F.continuous.isClosedEmbedding hFi).isEmbedding
  have hV := GenusTwoPreimages.sphere_embedded_disk_interior_open hJ F hFi
  obtain ⟨t, ht, hpre⟩ := hemb.isInducing.isOpen_iff.mp hH
  have : F '' H = t ∩ F '' SurfaceCurves.diskInterior := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, ⟨w, hHd hw, rfl⟩⟩
      rw [← hpre] at hw
      exact hw
    · rintro ⟨hyt, w, hw, rfl⟩
      refine ⟨w, ?_, rfl⟩
      rw [← hpre]
      exact hyt
  rw [this]
  exact ht.inter hV

/-- Every point of the closed sector inside the open disk is a limit of points of the open
sector. -/
theorem mem_closure_sector {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) {w : GenusTwo.Disk}
    (hw : ‖w.1‖ < 1) (h1 : 0 ≤ w.1.re * s) (h2 : 0 ≤ w.1.im * t) :
    w ∈ closure (sector s t) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hc : 0 < |s| + |t| := by
    have := abs_pos.mpr hs
    positivity
  set m := min ε (1 - ‖w.1‖) with hm
  have hmpos : 0 < m := lt_min hε (by linarith)
  set δ := m / (2 * (|s| + |t|)) with hδ
  have hδpos : 0 < δ := by positivity
  let v : ℂ := w.1 + ⟨δ * s, δ * t⟩
  have hvn : ‖(⟨δ * s, δ * t⟩ : ℂ)‖ ≤ δ * (|s| + |t|) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [abs_mul, abs_of_pos hδpos]
    nlinarith
  have hδc : δ * (|s| + |t|) = m / 2 := by
    rw [hδ]
    field_simp
  have hnorm : ‖v‖ < 1 := by
    calc ‖v‖ ≤ ‖w.1‖ + ‖(⟨δ * s, δ * t⟩ : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖w.1‖ + m / 2 := by linarith
      _ < 1 := by
        have : m ≤ 1 - ‖w.1‖ := min_le_right _ _
        linarith
  refine ⟨⟨v, by simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm.le⟩,
    ⟨hnorm, ?_, ?_⟩, ?_⟩
  · change 0 < (w.1 + ⟨δ * s, δ * t⟩).re * s
    simp only [Complex.add_re]
    have : 0 < s * s := mul_self_pos.mpr hs
    nlinarith
  · change 0 < (w.1 + ⟨δ * s, δ * t⟩).im * t
    simp only [Complex.add_im]
    have : 0 < t * t := mul_self_pos.mpr ht
    nlinarith
  · rw [Subtype.dist_eq, dist_eq_norm]
    change ‖w.1 - (w.1 + ⟨δ * s, δ * t⟩)‖ < ε
    rw [sub_add_cancel_left, norm_neg]
    calc ‖(⟨δ * s, δ * t⟩ : ℂ)‖ ≤ δ * (|s| + |t|) := hvn
      _ = m / 2 := hδc
      _ < ε := by
        have : m ≤ ε := min_le_left _ _
        linarith

theorem image_closedSector_subset {a b : Arc} (W : EmptyBigon a b) {F : C(GenusTwo.Disk, Space)}
    {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (hin : ∀ w ∈ sector s t, F w ∈ W.carrier)
    {w : GenusTwo.Disk} (hw : ‖w.1‖ < 1) (h1 : 0 ≤ w.1.re * s) (h2 : 0 ≤ w.1.im * t) :
    F w ∈ W.carrier := by
  have hcl := mem_closure_sector hs ht hw h1 h2
  have hmem : F w ∈ closure (F '' sector s t) :=
    image_closure_subset_closure_image F.continuous ⟨w, hcl, rfl⟩
  exact (W.patch.closed.closure_subset_iff.mpr (by
    rintro _ ⟨u, hu, rfl⟩
    exact hin u hu)) hmem

theorem a_inter_carrier_subset_frontier (hJ : JordanSchoenflies) {a b : Arc}
    (hab : FiniteCrossings a b) (W : EmptyBigon a b) : a.1 ∩ W.carrier ⊆ frontier W.carrier := by
  intro x hx
  rw [a_inter_carrier hJ hab W] at hx
  rw [W.boundary]
  exact Or.inl hx

theorem b_inter_carrier_subset_frontier (hJ : JordanSchoenflies) {a b : Arc}
    (hab : FiniteCrossings a b) (W : EmptyBigon a b) : b.1 ∩ W.carrier ⊆ frontier W.carrier := by
  intro x hx
  rw [b_inter_carrier hJ hab W] at hx
  rw [W.boundary]
  exact Or.inr hx

/-- A point of the imaginary axis of the unit disk, at height `t / 2` for `t = ±1`. -/
def imagPoint (t : ℝ) (ht : t = 1 ∨ t = -1) : GenusTwo.Disk :=
  ⟨((t / 2 : ℝ) : ℂ) * Complex.I, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    rcases ht with rfl | rfl <;> norm_num⟩

theorem imagPoint_re (t : ℝ) (ht : t = 1 ∨ t = -1) : (imagPoint t ht).1.re = 0 := by
  simp [imagPoint]

theorem imagPoint_norm (t : ℝ) (ht : t = 1 ∨ t = -1) : ‖(imagPoint t ht).1‖ < 1 := by
  change ‖((t / 2 : ℝ) : ℂ) * Complex.I‖ < 1
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rcases ht with rfl | rfl <;> norm_num

theorem imagPoint_im_mul (t : ℝ) (ht : t = 1 ∨ t = -1) : 0 < (imagPoint t ht).1.im * t := by
  simp only [imagPoint, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
    Complex.I_re, mul_one, mul_zero, add_zero]
  rcases ht with rfl | rfl <;> norm_num

/-- A point of the real axis of the unit disk, at `s / 2` for `s = ±1`. -/
def realPoint (s : ℝ) (hs : s = 1 ∨ s = -1) : GenusTwo.Disk :=
  ⟨((s / 2 : ℝ) : ℂ), by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    rcases hs with rfl | rfl <;> norm_num⟩

theorem realPoint_im (s : ℝ) (hs : s = 1 ∨ s = -1) : (realPoint s hs).1.im = 0 := by
  simp [realPoint]

theorem realPoint_norm (s : ℝ) (hs : s = 1 ∨ s = -1) : ‖(realPoint s hs).1‖ < 1 := by
  change ‖((s / 2 : ℝ) : ℂ)‖ < 1
  rw [Complex.norm_real, Real.norm_eq_abs]
  rcases hs with rfl | rfl <;> norm_num

theorem realPoint_re_mul (s : ℝ) (hs : s = 1 ∨ s = -1) : 0 < (realPoint s hs).1.re * s := by
  simp only [realPoint, Complex.ofReal_re]
  rcases hs with rfl | rfl <;> norm_num

/-- Two interior quadrants that share a half of the `b`-axis cannot both lie in the bigon. -/
theorem not_adjacent_across_b (hJ : JordanSchoenflies) {a b : Arc} (hab : FiniteCrossings a b)
    (W : EmptyBigon a b) {F : C(GenusTwo.Disk, Space)} (hFi : Function.Injective F)
    (hFb : ∀ z, F z ∈ b.1 ↔ z.1.re = 0) {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (h1 : ∀ w ∈ sector s t, F w ∈ W.carrier) (h2 : ∀ w ∈ sector (-s) t, F w ∈ W.carrier) :
    False := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have ht0 : t ≠ 0 := by rcases ht with rfl | rfl <;> norm_num
  let H : Set GenusTwo.Disk := {w | ‖w.1‖ < 1 ∧ 0 < w.1.im * t}
  have hHo : IsOpen H := by
    have : H = {w : GenusTwo.Disk | ‖w.1‖ < 1} ∩ {w : GenusTwo.Disk | 0 < w.1.im * t} := rfl
    rw [this]
    exact (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const).inter
      (isOpen_lt continuous_const
        ((Complex.continuous_im.comp continuous_subtype_val).mul continuous_const))
  have hHd : H ⊆ SurfaceCurves.diskInterior := fun w hw ↦ hw.1
  have hFH : ∀ w ∈ H, F w ∈ W.carrier := by
    intro w hw
    rcases lt_trichotomy (w.1.re * s) 0 with hl | he | hg
    · exact h2 w ⟨hw.1, by rw [mul_neg]; linarith, hw.2⟩
    · exact image_closedSector_subset W hs0 ht0 h1 hw.1 he.ge hw.2.le
    · exact h1 w ⟨hw.1, hg, hw.2⟩
  have hopen : IsOpen (F '' H) := corner_image_open hJ hFi hHo hHd
  have hsub : F '' H ⊆ interior W.carrier :=
    interior_maximal (by
      rintro _ ⟨w, hw, rfl⟩
      exact hFH w hw) hopen
  have huH : imagPoint t ht ∈ H := ⟨imagPoint_norm t ht, imagPoint_im_mul t ht⟩
  have hFu : F (imagPoint t ht) ∈ interior W.carrier := hsub ⟨_, huH, rfl⟩
  have hfr : F (imagPoint t ht) ∈ frontier W.carrier :=
    b_inter_carrier_subset_frontier hJ hab W
      ⟨(hFb _).mpr (imagPoint_re t ht), interior_subset hFu⟩
  exact hfr.2 hFu

/-- Two interior quadrants that share a half of the `a`-axis cannot both lie in the bigon. -/
theorem not_adjacent_across_a (hJ : JordanSchoenflies) {a b : Arc} (hab : FiniteCrossings a b)
    (W : EmptyBigon a b) {F : C(GenusTwo.Disk, Space)} (hFi : Function.Injective F)
    (hFa : ∀ z, F z ∈ a.1 ↔ z.1.im = 0) {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (h1 : ∀ w ∈ sector s t, F w ∈ W.carrier) (h2 : ∀ w ∈ sector s (-t), F w ∈ W.carrier) :
    False := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have ht0 : t ≠ 0 := by rcases ht with rfl | rfl <;> norm_num
  let H : Set GenusTwo.Disk := {w | ‖w.1‖ < 1 ∧ 0 < w.1.re * s}
  have hHo : IsOpen H := by
    have : H = {w : GenusTwo.Disk | ‖w.1‖ < 1} ∩ {w : GenusTwo.Disk | 0 < w.1.re * s} := rfl
    rw [this]
    exact (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const).inter
      (isOpen_lt continuous_const
        ((Complex.continuous_re.comp continuous_subtype_val).mul continuous_const))
  have hHd : H ⊆ SurfaceCurves.diskInterior := fun w hw ↦ hw.1
  have hFH : ∀ w ∈ H, F w ∈ W.carrier := by
    intro w hw
    rcases lt_trichotomy (w.1.im * t) 0 with hl | he | hg
    · exact h2 w ⟨hw.1, hw.2, by rw [mul_neg]; linarith⟩
    · exact image_closedSector_subset W hs0 ht0 h1 hw.1 hw.2.le he.ge
    · exact h1 w ⟨hw.1, hw.2, hg⟩
  have hopen : IsOpen (F '' H) := corner_image_open hJ hFi hHo hHd
  have hsub : F '' H ⊆ interior W.carrier :=
    interior_maximal (by
      rintro _ ⟨w, hw, rfl⟩
      exact hFH w hw) hopen
  have huH : realPoint s hs ∈ H := ⟨realPoint_norm s hs, realPoint_re_mul s hs⟩
  have hFu : F (realPoint s hs) ∈ interior W.carrier := hsub ⟨_, huH, rfl⟩
  have hfr : F (realPoint s hs) ∈ frontier W.carrier :=
    a_inter_carrier_subset_frontier hJ hab W
      ⟨(hFa _).mpr (realPoint_im s hs), interior_subset hFu⟩
  exact hfr.2 hFu

end Topo.PLBigonSurgery
