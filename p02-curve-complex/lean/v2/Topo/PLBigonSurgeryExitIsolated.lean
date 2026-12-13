import Topo.PLBigonSurgerySubArcEnds

/-!
# Isolation of the exit points of `a` from `E = W ∪ K_p ∪ K_q`

`a ∩ E` is the sub-arc `a [the integration,the integration]`; the exit points `a the integration`, `a the integration` lie on the frontier of `E` and
`a t` lies in the interior of `E` immediately inside `(the integration,the integration)`.
-/

noncomputable section
open Set Topology Real

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

theorem exit_isolated_three {Z E : Set Space} (w : SegmentWitness Z) {t0 t1 : unitInterval}
    (hZE : Z ∩ E = w.param '' Set.Icc t0 t1) (ht01 : t0 ≤ t1)
    (hfr0 : w.param t0 ∈ frontier E) (hfr1 : w.param t1 ∈ frontier E)
    (x1 y1 x2 y2 x3 y3 : unitInterval)
    (hcov : ∀ t ∈ Set.Icc t0 t1, t ∈ Set.Icc x1 y1 ∨ t ∈ Set.Icc x2 y2 ∨ t ∈ Set.Icc x3 y3)
    (hsub1 : w.param '' Set.Icc x1 y1 ⊆ Z ∩ E) (hsub2 : w.param '' Set.Icc x2 y2 ⊆ Z ∩ E)
    (hsub3 : w.param '' Set.Icc x3 y3 ⊆ Z ∩ E)
    (hg1 : (x1 < y1 ∧ w.param '' Set.Ioo x1 y1 ⊆ interior E) ∨
      (w.param x1 ∈ interior E ∧ w.param y1 ∈ interior E))
    (hg2 : (x2 < y2 ∧ w.param '' Set.Ioo x2 y2 ⊆ interior E) ∨
      (w.param x2 ∈ interior E ∧ w.param y2 ∈ interior E))
    (hg3 : (x3 < y3 ∧ w.param '' Set.Ioo x3 y3 ⊆ interior E) ∨
      (w.param x3 ∈ interior E ∧ w.param y3 ∈ interior E)) :
    (∃ ε : unitInterval, t0 < ε ∧ ∀ t, t0 < t → t < ε → w.param t ∈ interior E) ∧
    (∃ ε : unitInterval, ε < t1 ∧ ∀ t, ε < t → t < t1 → w.param t ∈ interior E) := by
  refine exit_isolated_abstract w hZE ht01 hfr0 hfr1 (ι := Fin 3) ![x1, x2, x3] ![y1, y2, y3]
    ?_ ?_ ?_
  · intro t ht
    rcases hcov t ht with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  · intro i
    fin_cases i
    · exact hsub1
    · exact hsub2
    · exact hsub3
  · intro i
    fin_cases i
    · exact hg1
    · exact hg2
    · exact hg3

/-- Parameter of the real segment `[-pmR, pmR]`, in disk coordinates. -/
def realSegPt (s : unitInterval) : GenusTwo.Disk :=
  dpt ((-pmR + 2 * pmR * (s : ℝ) : ℝ) : ℂ) (by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hp := pmR_pos
    have hp1 := pmR_lt_one
    have h0 := s.2.1
    have h1 := s.2.2
    rw [abs_le]
    constructor <;> nlinarith)

theorem realSegPt_val (s : unitInterval) : (realSegPt s).1 = ((-pmR + 2 * pmR * (s : ℝ) : ℝ) : ℂ) :=
  rfl

theorem realSegPt_continuous : Continuous realSegPt := by
  apply Continuous.subtype_mk
  exact Complex.continuous_ofReal.comp (by fun_prop)

theorem realSegPt_injective : Function.Injective realSegPt := by
  intro s t h
  have h1 := congrArg Subtype.val h
  rw [realSegPt_val, realSegPt_val] at h1
  have h2 : (-pmR + 2 * pmR * (s : ℝ) : ℝ) = (-pmR + 2 * pmR * (t : ℝ) : ℝ) :=
    Complex.ofReal_injective h1
  have hp := pmR_pos
  apply Subtype.ext
  nlinarith

theorem realSegPt_mem (s : unitInterval) : realSegPt s ∈ realSeg := by
  refine ⟨?_, ?_⟩
  · rw [realSegPt_val]
    exact Complex.ofReal_im _
  · rw [realSegPt_val, Complex.norm_real, Real.norm_eq_abs]
    have hp := pmR_pos
    have h0 := s.2.1
    have h1 := s.2.2
    rw [abs_le]
    constructor <;> nlinarith

theorem exists_realSegPt {z : GenusTwo.Disk} (hz : z ∈ realSeg) : ∃ s, realSegPt s = z := by
  obtain ⟨him, hn⟩ := hz
  have hp := pmR_pos
  have hzre : z.1 = (z.1.re : ℂ) := by
    apply Complex.ext <;> simp [him]
  have hre : |z.1.re| ≤ pmR := by
    have : ‖z.1‖ = |z.1.re| := by
      rw [hzre, Complex.norm_real, Real.norm_eq_abs]
      simp
    rw [← this]
    exact hn
  rw [abs_le] at hre
  refine ⟨⟨(z.1.re + pmR) / (2 * pmR), ?_, ?_⟩, ?_⟩
  · apply div_nonneg <;> linarith [hre.1]
  · rw [div_le_one (by positivity)]
    linarith [hre.2]
  · apply Subtype.ext
    have hre2 : (-pmR + 2 * pmR * ((z.1.re + pmR) / (2 * pmR)) : ℝ) = z.1.re := by
      field_simp
      ring
    rw [realSegPt_val, hre2]
    exact hzre.symm

theorem realSegPt_norm_lt {s : unitInterval} (h0 : 0 < s) (h1 : s < 1) :
    ‖(realSegPt s).1‖ < pmR := by
  rw [realSegPt_val, Complex.norm_real, Real.norm_eq_abs]
  have hp := pmR_pos
  have h0' : (0 : ℝ) < s := h0
  have h1' : (s : ℝ) < 1 := h1
  rw [abs_lt]
  constructor <;> nlinarith

/-- The real segment of a corner chart as an embedded interval. -/
def realSegArc (F : C(GenusTwo.Disk, Space)) : C(unitInterval, Space) :=
  ⟨fun s ↦ F (realSegPt s), F.continuous.comp realSegPt_continuous⟩

theorem realSegArc_injective {F : C(GenusTwo.Disk, Space)} (hF : Function.Injective F) :
    Function.Injective (realSegArc F) :=
  fun _ _ h ↦ realSegPt_injective (hF h)

theorem realSegArc_range (F : C(GenusTwo.Disk, Space)) :
    Set.range (realSegArc F) = F '' realSeg := by
  apply Set.Subset.antisymm
  · rintro _ ⟨s, rfl⟩
    exact ⟨realSegPt s, realSegPt_mem s, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨s, hs⟩ := exists_realSegPt hz
    exact ⟨s, by simp [realSegArc, hs]⟩

end Topo.PLBigonSurgery
