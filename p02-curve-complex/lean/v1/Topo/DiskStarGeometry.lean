import Topo.DiskSimpleArcClasses

/-! # The simultaneous one-mark star for one or two boundary leaves -/

noncomputable section

namespace Topo.DiskArc.Geometry

def starSpoke (x : Bool) (t : unitInterval) : ℂ :=
  (((1 - (t : ℝ)) * boundaryX x : ℝ) : ℂ)

theorem continuous_starSpoke (x : Bool) : Continuous (starSpoke x) := by
  unfold starSpoke
  fun_prop

theorem starSpoke_embedding (x : Bool) : Topology.IsClosedEmbedding (starSpoke x) := by
  apply (continuous_starSpoke x).isClosedEmbedding
  intro t s he
  apply Subtype.ext
  have hr := congrArg Complex.re he
  cases x <;> dsimp [starSpoke, boundaryX] at hr <;> linarith

def starPath (x : Bool) : Path (boundaryX x : ℂ) 0 where
  toFun := starSpoke x
  continuous_toFun := continuous_starSpoke x
  source' := by simp [starSpoke]
  target' := by simp [starSpoke]

theorem starSpoke_in_open_disc (x : Bool) {t : unitInterval} (ht0 : 0 < (t : ℝ)) :
    ‖starSpoke x t‖ < 1 := by
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  simp only [starSpoke, Complex.norm_real, Real.norm_eq_abs]
  cases x <;> simp only [boundaryX, Bool.false_eq_true, ↓reduceIte, mul_neg_one, mul_one]
  · rw [abs_neg, abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith)]
    linarith

/-- The entire standard star is realized simultaneously: different spokes
meet only at the marked centre, not in their interiors. -/
theorem starSpokes_disjoint {x y : Bool} (hxy : x ≠ y) (s t : unitInterval)
    (hs1 : (s : ℝ) < 1) (ht1 : (t : ℝ) < 1) : starSpoke x s ≠ starSpoke y t := by
  intro he
  have hr := congrArg Complex.re he
  cases x <;> cases y
  · exact hxy rfl
  · dsimp [starSpoke, boundaryX] at hr
    linarith
  · dsimp [starSpoke, boundaryX] at hr
    linarith
  · exact hxy rfl

end Topo.DiskArc.Geometry
