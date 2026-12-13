import Topo.PolygonVertexSectors

/-! A rational piecewise-linear model for the eight-sector vertex star. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwo

def cornerTriangle : Set (CornerDepth × CornerDepth) :=
  {p | p.1.1 + p.2.1 ≤ 1 / 4}

instance cornerTriangleCompact : CompactSpace cornerTriangle :=
  isCompact_iff_compactSpace.mp ((isClosed_le
    ((continuous_subtype_val.comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd)) continuous_const).isCompact)

def triangleMk (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1 / 4) :
    cornerTriangle :=
  ⟨(⟨a, ha, by linarith⟩, ⟨b, hb, by linarith⟩), hab⟩

theorem positiveParts_sum (u : ℝ) : max u 0 + max (-u) 0 = |u| := by
  by_cases h : 0 ≤ u
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]
    ring
  · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith), abs_of_neg (lt_of_not_ge h)]
    ring

def diamondToTriangle (p : halfDiamond) : cornerTriangle :=
  triangleMk (max p.1.1.1 0 + p.1.2.1 / 2) (max (-p.1.1.1) 0 + p.1.2.1 / 2)
    (add_nonneg (le_max_right _ _) (div_nonneg p.1.2.2.1 (by norm_num)))
    (add_nonneg (le_max_right _ _) (div_nonneg p.1.2.2.1 (by norm_num))) (by
      have hv := p.1.2.2.1
      have hp := p.2
      change |p.1.1.1| + p.1.2.1 ≤ 1 / 4 at hp
      have hs := positiveParts_sum p.1.1.1
      linarith)

theorem abs_sub_add_min (a b : ℝ) : |a - b| + 2 * min a b = a + b := by
  by_cases h : a ≤ b
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]
    ring
  · rw [min_eq_right (le_of_not_ge h), abs_of_nonneg (by linarith)]
    ring

def triangleToDiamond (p : cornerTriangle) : halfDiamond :=
  ⟨(⟨p.1.1.1 - p.1.2.1, by constructor <;> linarith [p.1.1.2.1, p.1.1.2.2,
      p.1.2.2.1, p.1.2.2.2]⟩,
    ⟨2 * min p.1.1.1 p.1.2.1, by
      constructor
      · exact mul_nonneg (by norm_num) (le_min p.1.1.2.1 p.1.2.2.1)
      · have h₁ := min_le_left p.1.1.1 p.1.2.1
        have h₂ := min_le_right p.1.1.1 p.1.2.1
        have hp := p.2
        change p.1.1.1 + p.1.2.1 ≤ 1 / 4 at hp
        linarith⟩), by
    change |p.1.1.1 - p.1.2.1| + 2 * min p.1.1.1 p.1.2.1 ≤ 1 / 4
    rw [abs_sub_add_min]
    exact p.2⟩

theorem diamond_triangle_left (p : halfDiamond) : triangleToDiamond (diamondToTriangle p) = p := by
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext
  · change max p.1.1.1 0 + p.1.2.1 / 2 - (max (-p.1.1.1) 0 + p.1.2.1 / 2) = p.1.1.1
    by_cases h : 0 ≤ p.1.1.1
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith)]; ring
  · change 2 * min (max p.1.1.1 0 + p.1.2.1 / 2)
        (max (-p.1.1.1) 0 + p.1.2.1 / 2) = p.1.2.1
    by_cases h : 0 ≤ p.1.1.1
    · rw [max_eq_left h, max_eq_right (by linarith), min_eq_right (by linarith)]; ring
    · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith),
        min_eq_left (by linarith)]; ring

theorem diamond_triangle_right (p : cornerTriangle) : diamondToTriangle (triangleToDiamond p) = p := by
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext
  · change max (p.1.1.1 - p.1.2.1) 0 + 2 * min p.1.1.1 p.1.2.1 / 2 = p.1.1.1
    by_cases h : p.1.1.1 ≤ p.1.2.1
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right (le_of_not_ge h), max_eq_left (by linarith)]; ring
  · change max (-(p.1.1.1 - p.1.2.1)) 0 + 2 * min p.1.1.1 p.1.2.1 / 2 = p.1.2.1
    by_cases h : p.1.1.1 ≤ p.1.2.1
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right (le_of_not_ge h), max_eq_right (by linarith)]; ring

def diamondTriangleHomeomorph : halfDiamond ≃ₜ cornerTriangle where
  toFun := diamondToTriangle
  invFun := triangleToDiamond
  left_inv := diamond_triangle_left
  right_inv := diamond_triangle_right
  continuous_toFun := by unfold diamondToTriangle triangleMk; fun_prop
  continuous_invFun := by unfold triangleToDiamond; fun_prop

def vertexRay : Fin 8 → ℝ × ℝ :=
  ![(1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1)]

def trianglePlot (i : Fin 8) (p : cornerTriangle) : ℝ × ℝ :=
  (p.1.1.1 * (vertexRay i).1 + p.1.2.1 * (vertexRay (i + 1)).1,
   p.1.1.1 * (vertexRay i).2 + p.1.2.1 * (vertexRay (i + 1)).2)

theorem trianglePlot_continuous (i : Fin 8) : Continuous (trianglePlot i) := by
  unfold trianglePlot
  fun_prop

def vertexPlot (i : Fin 8) : halfDiamond → ℝ × ℝ := trianglePlot i ∘ diamondToTriangle

theorem vertexPlot_continuous (i : Fin 8) : Continuous (vertexPlot i) :=
  (trianglePlot_continuous i).comp diamondTriangleHomeomorph.continuous

theorem vertexPlot_outgoing (i : Fin 8) (s : CornerDepth) :
    vertexPlot i (outgoingCornerPoint s) = (s.1 * (vertexRay i).1, s.1 * (vertexRay i).2) := by
  simp [vertexPlot, trianglePlot, diamondToTriangle, triangleMk, outgoingCornerPoint,
    max_eq_left s.2.1, max_eq_right (show -s.1 ≤ 0 by linarith [s.2.1])]

theorem vertexPlot_incoming (i : Fin 8) (s : CornerDepth) :
    vertexPlot i (incomingCornerPoint s) =
      (s.1 * (vertexRay (i + 1)).1, s.1 * (vertexRay (i + 1)).2) := by
  simp [vertexPlot, trianglePlot, diamondToTriangle, triangleMk, incomingCornerPoint,
    max_eq_right (show -s.1 ≤ 0 by linarith [s.2.1]), max_eq_left s.2.1]

theorem vertexPlot_seam (i : Fin 8) (s : CornerDepth) :
    vertexPlot i (incomingCornerPoint s) = vertexPlot (i + 1) (outgoingCornerPoint s) := by
  rw [vertexPlot_incoming, vertexPlot_outgoing]

def TriangleNormal (i j : Fin 8) (p q : cornerTriangle) : Prop :=
  (i = j ∧ p = q) ∨
  (i + 1 = j ∧ p.1.1.1 = 0 ∧ q.1.2.1 = 0 ∧ p.1.2.1 = q.1.1.1) ∨
  (j + 1 = i ∧ p.1.2.1 = 0 ∧ q.1.1.1 = 0 ∧ p.1.1.1 = q.1.2.1) ∨
  (p.1.1.1 = 0 ∧ p.1.2.1 = 0 ∧ q.1.1.1 = 0 ∧ q.1.2.1 = 0)

-- The proof checks all 64 pairs of triangular sectors by rational linear arithmetic.
set_option maxHeartbeats 800000 in
theorem trianglePlot_eq_normal (i j : Fin 8) (p q : cornerTriangle)
    (h : trianglePlot i p = trianglePlot j q) : TriangleNormal i j p q := by
  have he := Prod.ext_iff.mp h
  have hp₁ := p.1.1.2.1
  have hp₂ := p.1.2.2.1
  have hq₁ := q.1.1.2.1
  have hq₂ := q.1.2.2.1
  unfold TriangleNormal
  fin_cases i
  · fin_cases j
    · norm_num [trianglePlot, vertexRay] at he
      left
      refine ⟨rfl, ?_⟩
      apply Subtype.ext
      apply Prod.ext <;> apply Subtype.ext <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; left
      refine ⟨by decide, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; left
      refine ⟨by decide, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
  · fin_cases j
    · norm_num [trianglePlot, vertexRay] at he
      right; right; left
      refine ⟨by decide, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      left
      refine ⟨rfl, ?_⟩
      apply Subtype.ext
      apply Prod.ext <;> apply Subtype.ext <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; left
      refine ⟨by decide, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
  · fin_cases j
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; left
      refine ⟨by decide, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      left
      refine ⟨rfl, ?_⟩
      apply Subtype.ext
      apply Prod.ext <;> apply Subtype.ext <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; left
      refine ⟨by decide, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
  · fin_cases j
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; left
      refine ⟨by decide, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      left
      refine ⟨rfl, ?_⟩
      apply Subtype.ext
      apply Prod.ext <;> apply Subtype.ext <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; left
      refine ⟨by decide, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
  · fin_cases j
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; left
      refine ⟨by decide, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      left
      refine ⟨rfl, ?_⟩
      apply Subtype.ext
      apply Prod.ext <;> apply Subtype.ext <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; left
      refine ⟨by decide, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
  · fin_cases j
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; left
      refine ⟨by decide, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      left
      refine ⟨rfl, ?_⟩
      apply Subtype.ext
      apply Prod.ext <;> apply Subtype.ext <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; left
      refine ⟨by decide, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
  · fin_cases j
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; left
      refine ⟨by decide, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      left
      refine ⟨rfl, ?_⟩
      apply Subtype.ext
      apply Prod.ext <;> apply Subtype.ext <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; left
      refine ⟨by decide, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
  · fin_cases j
    · norm_num [trianglePlot, vertexRay] at he
      right; left
      refine ⟨by decide, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; right
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      right; right; left
      refine ⟨by decide, ?_, ?_, ?_⟩ <;> linarith [he.1, he.2]
    · norm_num [trianglePlot, vertexRay] at he
      left
      refine ⟨rfl, ?_⟩
      apply Subtype.ext
      apply Prod.ext <;> apply Subtype.ext <;> linarith [he.1, he.2]

end Topo.GenusTwo
