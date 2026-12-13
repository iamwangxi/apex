import Topo.PolygonVertexPL

/-! Descending the eight triangular sectors to a continuous square-to-surface map. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwo

theorem triangleToDiamond_first_zero (p : cornerTriangle) (h : p.1.1.1 = 0) :
    triangleToDiamond p = incomingCornerPoint p.1.2 := by
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext
  · change p.1.1.1 - p.1.2.1 = -p.1.2.1
    rw [h]; ring
  · change 2 * min p.1.1.1 p.1.2.1 = 0
    rw [h, min_eq_left p.1.2.2.1]; ring

theorem triangleToDiamond_second_zero (p : cornerTriangle) (h : p.1.2.1 = 0) :
    triangleToDiamond p = outgoingCornerPoint p.1.1 := by
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext
  · change p.1.1.1 - p.1.2.1 = p.1.1.1
    rw [h]; ring
  · change 2 * min p.1.1.1 p.1.2.1 = 0
    rw [h, min_eq_right p.1.1.2.1]; ring

def triangleCornerMap (i : Fin 8) (p : cornerTriangle) : Space :=
  cornerMap (cornerOrder i) (triangleToDiamond p)

theorem triangleCornerMap_continuous (i : Fin 8) : Continuous (triangleCornerMap i) :=
  (cornerMap_continuous _).comp diamondTriangleHomeomorph.symm.continuous

theorem triangleCornerMap_normal {i j : Fin 8} {p q : cornerTriangle}
    (h : TriangleNormal i j p q) : triangleCornerMap i p = triangleCornerMap j q := by
  unfold TriangleNormal at h
  rcases h with ⟨rfl, rfl⟩ | ⟨hij, hp, hq, hs⟩ | ⟨hji, hp, hq, hs⟩ | ⟨hp₁, hp₂, hq₁, hq₂⟩
  · rfl
  · subst j
    unfold triangleCornerMap
    rw [triangleToDiamond_first_zero p hp, triangleToDiamond_second_zero q hq]
    have hs' : p.1.2 = q.1.1 := Subtype.ext hs
    rw [← hs']
    exact cornerMap_seam i p.1.2
  · subst i
    unfold triangleCornerMap
    rw [triangleToDiamond_second_zero p hp, triangleToDiamond_first_zero q hq]
    have hs' : p.1.1 = q.1.2 := Subtype.ext hs
    rw [hs']
    exact (cornerMap_seam j q.1.2).symm
  · unfold triangleCornerMap
    rw [triangleToDiamond_second_zero p hp₂, triangleToDiamond_second_zero q hq₂,
      cornerMap_outgoing, cornerMap_outgoing]
    have hp0 : cornerTime p.1.1 = 0 := Subtype.ext hp₁
    have hq0 : cornerTime q.1.1 = 0 := Subtype.ext hq₁
    rw [hp0, hq0]
    exact (vertex_projection (cornerOrder i)).trans (vertex_projection (cornerOrder j)).symm

abbrev VertexSquare := CornerTangent × CornerTangent

theorem trianglePlot_abs_bound (i : Fin 8) (p : cornerTriangle) :
    |(trianglePlot i p).1| ≤ p.1.1.1 + p.1.2.1 ∧
      |(trianglePlot i p).2| ≤ p.1.1.1 + p.1.2.1 := by
  have ha := p.1.1.2.1
  have hb := p.1.2.2.1
  fin_cases i <;> norm_num [trianglePlot, vertexRay] <;>
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith

theorem trianglePlot_mem_square (i : Fin 8) (p : cornerTriangle) :
    (trianglePlot i p).1 ∈ CornerTangent ∧ (trianglePlot i p).2 ∈ CornerTangent := by
  have ha := p.1.1.2.1
  have hb := p.1.2.2.1
  have hs := p.2
  change p.1.1.1 + p.1.2.1 ≤ 1 / 4 at hs
  fin_cases i <;> norm_num [trianglePlot, vertexRay] <;>
    constructor <;> constructor <;> linarith

def triangleSquareMap (p : Fin 8 × cornerTriangle) : VertexSquare :=
  (⟨(trianglePlot p.1 p.2).1, (trianglePlot_mem_square p.1 p.2).1⟩,
   ⟨(trianglePlot p.1 p.2).2, (trianglePlot_mem_square p.1 p.2).2⟩)

theorem triangleSquareMap_continuous : Continuous triangleSquareMap := by
  have hv : Continuous vertexRay := continuous_of_discreteTopology
  have hv' : Continuous (fun i : Fin 8 ↦ vertexRay (i + 1)) := continuous_of_discreteTopology
  unfold triangleSquareMap trianglePlot
  fun_prop

theorem triangleSquareMap_surjective : Function.Surjective triangleSquareMap := by
  rintro ⟨x, y⟩
  by_cases hx : 0 ≤ x.1 <;> by_cases hy : 0 ≤ y.1
  · by_cases hxy : y.1 ≤ x.1
    · refine ⟨(0, triangleMk (x.1 - y.1) y.1 (by linarith) hy (by linarith [x.2.2])), ?_⟩
      apply Prod.ext <;> apply Subtype.ext <;>
        norm_num [triangleSquareMap, trianglePlot, vertexRay, triangleMk] <;> ring
    · refine ⟨(1, triangleMk x.1 (y.1 - x.1) hx (by linarith) (by linarith [y.2.2])), ?_⟩
      apply Prod.ext <;> apply Subtype.ext <;>
        norm_num [triangleSquareMap, trianglePlot, vertexRay, triangleMk] <;> ring
  · by_cases hxy : -y.1 ≤ x.1
    · refine ⟨(7, triangleMk (-y.1) (x.1 + y.1) (by linarith) (by linarith)
        (by linarith [x.2.2])), ?_⟩
      apply Prod.ext <;> apply Subtype.ext <;>
        norm_num [triangleSquareMap, trianglePlot, vertexRay, triangleMk] <;> ring
    · refine ⟨(6, triangleMk (-y.1 - x.1) x.1 (by linarith) hx
        (by linarith [y.2.1])), ?_⟩
      apply Prod.ext <;> apply Subtype.ext <;>
        norm_num [triangleSquareMap, trianglePlot, vertexRay, triangleMk] <;> ring
  · by_cases hxy : -x.1 ≤ y.1
    · refine ⟨(2, triangleMk (y.1 + x.1) (-x.1) (by linarith) (by linarith)
        (by linarith [y.2.2])), ?_⟩
      apply Prod.ext <;> apply Subtype.ext <;>
        norm_num [triangleSquareMap, trianglePlot, vertexRay, triangleMk] <;> ring
    · refine ⟨(3, triangleMk y.1 (-x.1 - y.1) hy (by linarith)
        (by linarith [x.2.1])), ?_⟩
      apply Prod.ext <;> apply Subtype.ext <;>
        norm_num [triangleSquareMap, trianglePlot, vertexRay, triangleMk] <;> ring
  · by_cases hxy : x.1 ≤ y.1
    · refine ⟨(4, triangleMk (y.1 - x.1) (-y.1) (by linarith) (by linarith)
        (by linarith [x.2.1])), ?_⟩
      apply Prod.ext <;> apply Subtype.ext <;>
        norm_num [triangleSquareMap, trianglePlot, vertexRay, triangleMk] <;> ring
    · refine ⟨(5, triangleMk (-x.1) (x.1 - y.1) (by linarith) (by linarith)
        (by linarith [y.2.1])), ?_⟩
      apply Prod.ext <;> apply Subtype.ext <;>
        norm_num [triangleSquareMap, trianglePlot, vertexRay, triangleMk] <;> ring

def vertexSquareMap (z : VertexSquare) : Space :=
  triangleCornerMap (Classical.choose (triangleSquareMap_surjective z)).1
    (Classical.choose (triangleSquareMap_surjective z)).2

theorem vertexSquareMap_squareMap (p : Fin 8 × cornerTriangle) :
    vertexSquareMap (triangleSquareMap p) = triangleCornerMap p.1 p.2 := by
  unfold vertexSquareMap
  let q := Classical.choose (triangleSquareMap_surjective (triangleSquareMap p))
  have hq : triangleSquareMap q = triangleSquareMap p :=
    Classical.choose_spec (triangleSquareMap_surjective (triangleSquareMap p))
  have he : trianglePlot q.1 q.2 = trianglePlot p.1 p.2 := by
    exact congrArg (fun z : VertexSquare ↦ (z.1.1, z.2.1)) hq
  exact triangleCornerMap_normal (trianglePlot_eq_normal q.1 p.1 q.2 p.2 he)

theorem vertexSquareMap_continuous : Continuous vertexSquareMap := by
  have hquot := IsQuotientMap.of_surjective_continuous triangleSquareMap_surjective
    triangleSquareMap_continuous
  apply hquot.continuous_iff.mpr
  have hc : Continuous (fun p : Fin 8 × cornerTriangle ↦ triangleCornerMap p.1 p.2) := by
    apply continuous_prod_of_discrete_left.mpr
    exact triangleCornerMap_continuous
  exact hc.congr (fun p ↦ (vertexSquareMap_squareMap p).symm)

end Topo.GenusTwo
