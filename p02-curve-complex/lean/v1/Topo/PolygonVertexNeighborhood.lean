import Topo.PolygonVertexInjectivity

/-! An open neighborhood of the vertex contained in the interior of the square embedding. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwo

def vertexSquareInterior : Set VertexSquare :=
  {z | |z.1.1| < 1 / 4 ∧ |z.2.1| < 1 / 4}

def vertexInteriorCoordinate (p : vertexSquareInterior) : ℝ × ℝ := (p.1.1.1, p.1.2.1)

theorem vertexInteriorCoordinate_isOpenEmbedding : IsOpenEmbedding vertexInteriorCoordinate := by
  have he : IsEmbedding vertexInteriorCoordinate :=
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal
  refine ⟨he, ?_⟩
  have hr : Set.range vertexInteriorCoordinate =
      {p : ℝ × ℝ | |p.1| < 1 / 4 ∧ |p.2| < 1 / 4} := by
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      exact q.2
    · intro hp
      refine ⟨⟨(⟨p.1, ?_⟩, ⟨p.2, ?_⟩), hp⟩, rfl⟩
      · have h := abs_lt.mp hp.1
        constructor <;> linarith [h.1, h.2]
      · have h := abs_lt.mp hp.2
        constructor <;> linarith [h.1, h.2]
  rw [hr]
  exact (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)

def vertexInteriorMap : vertexSquareInterior → Space := vertexSquareMap ∘ Subtype.val

theorem vertexInteriorMap_isEmbedding : IsEmbedding vertexInteriorMap :=
  vertexSquareMap_isClosedEmbedding.isEmbedding.comp IsEmbedding.subtypeVal

theorem corner_interior_square_range (k : Fin 8) (p : halfDiamond)
    (hp : |p.1.1.1| + p.1.2.1 < 1 / 4) : cornerMap k p ∈ Set.range vertexInteriorMap := by
  obtain ⟨i, hi⟩ := cornerOrder_bijective.surjective k
  let t := diamondToTriangle p
  have ht : t.1.1.1 + t.1.2.1 < 1 / 4 := by
    change (max p.1.1.1 0 + p.1.2.1 / 2) +
      (max (-p.1.1.1) 0 + p.1.2.1 / 2) < 1 / 4
    linarith [positiveParts_sum p.1.1.1]
  let z := triangleSquareMap (i, t)
  have hz : z ∈ vertexSquareInterior :=
    ⟨lt_of_le_of_lt (trianglePlot_abs_bound i t).1 ht,
      lt_of_le_of_lt (trianglePlot_abs_bound i t).2 ht⟩
  refine ⟨⟨z, hz⟩, ?_⟩
  change vertexSquareMap (triangleSquareMap (i, diamondToTriangle p)) = cornerMap k p
  rw [vertexSquareMap_squareMap]
  change cornerMap (cornerOrder i) (triangleToDiamond (diamondToTriangle p)) = cornerMap k p
  rw [diamond_triangle_left, hi]

def vertexNeighborhood : Set Space :=
  (⋃ k : Fin 8, (fun p : unitInterval × unitInterval ↦ projection (sectorPoint k p.1 p.2)) ''
    {p | (1 / 4 : ℝ) ≤ min (p.2 : ℝ) (1 - p.2) + (1 - p.1)})ᶜ

theorem vertexNeighborhood_isOpen : IsOpen vertexNeighborhood := by
  unfold vertexNeighborhood
  rw [isOpen_compl_iff]
  apply isClosed_iUnion_of_finite
  intro k
  have hc : IsClosed {p : unitInterval × unitInterval |
      (1 / 4 : ℝ) ≤ min (p.2 : ℝ) (1 - p.2) + (1 - p.1)} := by
    apply isClosed_le continuous_const
    fun_prop
  exact (hc.isCompact.image (projection_continuous.comp (sectorPoint_continuous k))).isClosed

theorem singularVertex_mem_neighborhood : singularVertex ∈ vertexNeighborhood := by
  intro hbad
  obtain ⟨k, ⟨r, t⟩, hbad, he⟩ := Set.mem_iUnion.mp hbad
  have hn := projection_norm_eq he
  rw [sectorPoint_norm] at hn
  have hv : ‖(vertex 0).1‖ = 1 := edge_on_boundary 0 0
  have hr : r = 1 := Subtype.ext (hn.trans hv)
  subst r
  simp only [sectorPoint_one] at he
  have ht := (edge_mem_vertices_iff k t).mp ((vertex_fiber 0 _).mp he.symm)
  rcases ht with rfl | rfl <;> norm_num at hbad

theorem vertexNeighborhood_subset_range : vertexNeighborhood ⊆ Set.range vertexInteriorMap := by
  intro z hz
  obtain ⟨x, rfl⟩ := projection_surjective z
  have hxall : x ∈ ⋃ k : Fin 8, Set.range
      (fun p : unitInterval × unitInterval ↦ sectorPoint k p.1 p.2) := by
    rw [← disk_eq_sectors]
    trivial
  obtain ⟨k, ⟨r, t⟩, rfl⟩ := Set.mem_iUnion.mp hxall
  have hgood : min (t : ℝ) (1 - t) + (1 - r) < 1 / 4 := by
    apply lt_of_not_ge
    intro hbad
    exact hz (Set.mem_iUnion.mpr ⟨k, (r, t), hbad, rfl⟩)
  have hd : 0 ≤ 1 - (r : ℝ) := by linarith [r.2.2]
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · rw [min_eq_left (by linarith)] at hgood
    let p : halfDiamond := ⟨(⟨t, by constructor <;> linarith [t.2.1]⟩,
      ⟨1 - r, hd, by linarith [t.2.1]⟩), by
        change |(t : ℝ)| + (1 - r) ≤ 1 / 4
        rw [abs_of_nonneg t.2.1]
        exact hgood.le⟩
    have hp : |p.1.1.1| + p.1.2.1 < 1 / 4 := by
      change |(t : ℝ)| + (1 - r) < 1 / 4
      rwa [abs_of_nonneg t.2.1]
    have hr : cornerRadius p = r := Subtype.ext (by change 1 - (1 - (r : ℝ)) = r; ring)
    have htime : cornerPositiveTime p = t := by
      exact Set.projIcc_of_mem _ _
    have he : cornerDiskMap k p = sectorPoint k r t := by
      change (if 0 ≤ (t : ℝ) then _ else _) = _
      rw [ite_eq_left t.2.1, hr, htime]
    have hm := corner_interior_square_range k p hp
    simpa only [cornerMap, Function.comp_apply, he] using hm
  · rw [min_eq_right (by linarith)] at hgood
    let p : halfDiamond := ⟨(⟨(t : ℝ) - 1, by constructor <;> linarith [t.2.2]⟩,
      ⟨1 - r, hd, by linarith [t.2.2]⟩), by
        change |(t : ℝ) - 1| + (1 - r) ≤ 1 / 4
        rw [abs_of_nonpos (by linarith [t.2.2])]
        linarith⟩
    have hp : |p.1.1.1| + p.1.2.1 < 1 / 4 := by
      change |(t : ℝ) - 1| + (1 - r) < 1 / 4
      rw [abs_of_nonpos (by linarith [t.2.2])]
      linarith
    have hr : cornerRadius p = r := Subtype.ext (by change 1 - (1 - (r : ℝ)) = r; ring)
    have htime : cornerNegativeTime p = t := by
      apply Subtype.ext
      change (Set.projIcc 0 1 zero_le_one (1 + ((t : ℝ) - 1)) : ℝ) = t
      rw [show 1 + ((t : ℝ) - 1) = t by ring, Set.coe_projIcc,
        min_eq_right t.2.2, max_eq_right t.2.1]
    have he : cornerDiskMap (k + 1) p = sectorPoint k r t := by
      rw [cornerDiskMap_of_nonpos _ _ (by change (t : ℝ) - 1 ≤ 0; linarith [t.2.2]),
        hr, htime, add_sub_cancel_right]
    have hm := corner_interior_square_range (k + 1) p hp
    simpa only [cornerMap, Function.comp_apply, he] using hm

end Topo.GenusTwo
