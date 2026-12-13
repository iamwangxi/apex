import Topo.DiskPatchCoordinates

/-! The boundary-collar obligation is proved here: an ordinary punctured-disc
path homotopy is pushed off the boundary away from its boundary endpoint.
The target endpoint stays filled in, as required by the mixed input C4m. -/

noncomputable section
open Set Topology Classical

namespace Topo.DiskArc.Patch
open Geometry

def linearDiskHomotopy (a b : C(unitInterval, ClosedDisk)) :
    C(unitInterval × unitInterval, ClosedDisk) where
  toFun p := ⟨(1 - (p.2 : ℝ)) • (a p.1).1 + (p.2 : ℝ) • (b p.1).1,
    (convex_closedBall (0 : ℂ) 1) (a p.1).2 (b p.1).2
      (by linarith [p.2.2.2]) p.2.2.1 (by ring)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_const.sub continuous_snd.subtype_val).smul
      (continuous_subtype_val.comp (a.continuous.comp continuous_fst))).add
      (continuous_snd.subtype_val.smul
        (continuous_subtype_val.comp (b.continuous.comp continuous_fst)))

@[simp] theorem linearDiskHomotopy_zero (a b : C(unitInterval, ClosedDisk))
    (s : unitInterval) : linearDiskHomotopy a b (s, 0) = a s := by
  apply Subtype.ext
  simp [linearDiskHomotopy]

@[simp] theorem linearDiskHomotopy_one (a b : C(unitInterval, ClosedDisk))
    (s : unitInterval) : linearDiskHomotopy a b (s, 1) = b s := by
  apply Subtype.ext
  simp [linearDiskHomotopy]

theorem linearDiskHomotopy_fixed (a b : C(unitInterval, ClosedDisk))
    {s : unitInterval} (he : a s = b s) (t : unitInterval) :
    linearDiskHomotopy a b (s, t) = a s := by
  apply Subtype.ext
  simp only [linearDiskHomotopy, ContinuousMap.coe_mk, he]
  rw [← add_smul]
  simp

theorem linearDiskHomotopy_inside (a b : C(unitInterval, ClosedDisk))
    (s t : unitInterval) (ha : ‖(a s).1‖ < 1) (hb : ‖(b s).1‖ < 1) :
    ‖(linearDiskHomotopy a b (s, t)).1‖ < 1 := by
  have hmem := (convex_ball (0 : ℂ) 1)
    (x := (a s).1) (y := (b s).1) (a := 1 - (t : ℝ)) (b := (t : ℝ))
    (by simpa only [Metric.mem_ball, dist_zero_right] using ha)
    (by simpa only [Metric.mem_ball, dist_zero_right] using hb)
    (by linarith [t.2.2]) t.2.1 (by ring)
  simpa only [Metric.mem_ball, dist_zero_right, linearDiskHomotopy,
    ContinuousMap.coe_mk] using hmem

def collarFactor (s t : unitInterval) : ℝ :=
  1 - (s : ℝ) * (1 - s) * (t : ℝ) * (1 - t) / 2

theorem collarFactor_bounds (s t : unitInterval) :
    0 < collarFactor s t ∧ collarFactor s t ≤ 1 := by
  have hs0 := s.2.1
  have hs1 := s.2.2
  have ht0 := t.2.1
  have ht1 := t.2.2
  have hs : 0 ≤ (s : ℝ) * (1 - s) := mul_nonneg hs0 (by linarith)
  have hs' : (s : ℝ) * (1 - s) ≤ 1 := by nlinarith [sq_nonneg (s : ℝ)]
  have ht : 0 ≤ (t : ℝ) * (1 - t) := mul_nonneg ht0 (by linarith)
  have ht' : (t : ℝ) * (1 - t) ≤ 1 := by nlinarith [sq_nonneg (t : ℝ)]
  have hp := mul_nonneg hs ht
  have hp' : (s : ℝ) * (1 - s) * ((t : ℝ) * (1 - t)) ≤ 1 :=
    (mul_le_mul hs' ht' ht (by norm_num)).trans (by norm_num)
  dsimp [collarFactor]
  constructor <;> nlinarith

theorem collarFactor_lt (s t : unitInterval) (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) : collarFactor s t < 1 := by
  have hs0' : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1
    (fun h ↦ hs0 (Subtype.ext h.symm))
  have hs1' : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2
    (fun h ↦ hs1 (Subtype.ext h))
  have ht0' : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1
    (fun h ↦ ht0 (Subtype.ext h.symm))
  have ht1' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2
    (fun h ↦ ht1 (Subtype.ext h))
  have hp : 0 < (s : ℝ) * (1 - s) * (t : ℝ) * (1 - t) := by positivity
  dsimp [collarFactor]
  linarith

def collarHomotopy {a b : Path diskBoundaryPoint diskTargetPoint}
    (H : a.Homotopy b) : C(unitInterval × unitInterval, PuncturedDisk) where
  toFun p := ⟨(collarFactor p.1 p.2 : ℂ) * (H (p.2, p.1)).1, by
    refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (collarFactor_bounds _ _).1.ne') (H _).2.1, ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (collarFactor_bounds _ _).1]
    exact (mul_le_mul (collarFactor_bounds _ _).2 (H _).2.2
      (norm_nonneg _) zero_le_one).trans (by norm_num)⟩
  continuous_toFun := by
    have hc : Continuous (fun p : unitInterval × unitInterval ↦
        (collarFactor p.1 p.2 : ℂ)) := by unfold collarFactor; fun_prop
    exact (hc.mul (continuous_subtype_val.comp (H.continuous.comp
      (continuous_snd.prodMk continuous_fst)))).subtype_mk _

@[simp] theorem collarHomotopy_zero {a b : Path diskBoundaryPoint diskTargetPoint}
    (H : a.Homotopy b) (s : unitInterval) : collarHomotopy H (s, 0) = a s := by
  apply Subtype.ext
  simp [collarHomotopy, collarFactor]

@[simp] theorem collarHomotopy_one {a b : Path diskBoundaryPoint diskTargetPoint}
    (H : a.Homotopy b) (s : unitInterval) : collarHomotopy H (s, 1) = b s := by
  apply Subtype.ext
  simp [collarHomotopy, collarFactor]

@[simp] theorem collarHomotopy_source {a b : Path diskBoundaryPoint diskTargetPoint}
    (H : a.Homotopy b) (t : unitInterval) : collarHomotopy H (0, t) = diskBoundaryPoint := by
  apply Subtype.ext
  simp [collarHomotopy, collarFactor]

@[simp] theorem collarHomotopy_target {a b : Path diskBoundaryPoint diskTargetPoint}
    (H : a.Homotopy b) (t : unitInterval) : collarHomotopy H (1, t) = diskTargetPoint := by
  apply Subtype.ext
  simp [collarHomotopy, collarFactor]

theorem collarHomotopy_inside {a b : SimpleSpoke} (H : a.path.Homotopy b.path)
    (s t : unitInterval) (hs : s ≠ 0) : ‖(collarHomotopy H (s, t)).1‖ < 1 := by
  have hs' : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1
    (fun h ↦ hs (Subtype.ext h.symm))
  by_cases ht0 : t = 0
  · subst t
    simpa using a.interior s hs'
  by_cases ht1 : t = 1
  · subst t
    simpa using b.interior s hs'
  by_cases hs1 : s = 1
  · subst s
    norm_num [diskTargetPoint]
  change ‖(collarFactor s t : ℂ) * (H (t, s)).1‖ < 1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (collarFactor_bounds _ _).1]
  exact (mul_le_mul_of_nonneg_left (H _).2.2
    (collarFactor_bounds _ _).1.le).trans_lt
      (by simpa using collarFactor_lt s t hs hs1 ht0 ht1)

end Topo.DiskArc.Patch
