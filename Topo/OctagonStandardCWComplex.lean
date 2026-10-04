import Topo.OctagonCWCharacteristicMaps

/-! The standard finite Mathlib CW structure on the fixed octagon quotient. -/
noncomputable section
open Set Topology
namespace Topo.GenusTwo.CWCertification
open OctagonCells

abbrev Cell : ℕ → Type
  | 0 => Unit
  | 1 => Fin 4
  | 2 => Unit
  | _ + 3 => Empty

def cellMap : (n : ℕ) → Cell n → PartialEquiv (Fin n → ℝ) Space
  | 0, _ => vertexPartial
  | 1, j => edgePartial j
  | 2, _ => facePartial
  | _ + 3, i => nomatch i

def cellIndex : (n : ℕ) → Cell n → CellIndex
  | 0, _ => .vertex
  | 1, j => .seam j
  | 2, _ => .face
  | _ + 3, i => nomatch i

def indexCell : CellIndex → Sigma Cell
  | .vertex => ⟨0, ()⟩
  | .seam j => ⟨1, j⟩
  | .face => ⟨2, ()⟩

theorem indexCell_left_inverse : Function.LeftInverse indexCell (fun p : Sigma Cell ↦ cellIndex p.1 p.2) := by
  rintro ⟨n, i⟩
  rcases n with _ | _ | _ | n
  · cases i; rfl
  · rfl
  · cases i; rfl
  · exact isEmptyElim i

instance cellFinite (n : ℕ) : Finite (Cell n) := by
  rcases n with _ | _ | _ | n <;> dsimp [Cell] <;> infer_instance

theorem cell_eventually_empty : ∀ᶠ n in Filter.atTop, IsEmpty (Cell n) := by
  filter_upwards [Filter.eventually_ge_atTop (3 : ℕ)] with n hn
  rcases n with _ | _ | _ | n <;> try omega
  change IsEmpty Empty
  infer_instance

theorem cellMap_source (n : ℕ) (i : Cell n) : (cellMap n i).source = Metric.ball 0 1 := by
  rcases n with _ | _ | _ | n
  · rfl
  · rfl
  · rfl
  · exact isEmptyElim i

theorem cellMap_continuousOn (n : ℕ) (i : Cell n) :
    ContinuousOn (cellMap n i) (Metric.closedBall 0 1) := by
  rcases n with _ | _ | _ | n
  · exact characteristicPartial_continuousOn vertexClosedMap vertexBallHomeomorph
      vertexClosedMap_restriction continuous_const
  · exact characteristicPartial_continuousOn (edgeClosedMap i) (edgeBallHomeomorph i)
      (edgeClosedMap_restriction i) (edgeClosedMap_continuous i)
  · exact characteristicPartial_continuousOn faceClosedMap faceBallHomeomorph
      faceClosedMap_restriction faceClosedMap_continuous
  · exact isEmptyElim i

theorem cellMap_inverse_continuousOn (n : ℕ) (i : Cell n) :
    ContinuousOn (cellMap n i).symm (cellMap n i).target := by
  rcases n with _ | _ | _ | n
  · exact characteristicPartial_continuousOn_symm vertexClosedMap vertexBallHomeomorph
      vertexClosedMap_restriction
  · exact characteristicPartial_continuousOn_symm (edgeClosedMap i) (edgeBallHomeomorph i)
      (edgeClosedMap_restriction i)
  · exact characteristicPartial_continuousOn_symm faceClosedMap faceBallHomeomorph
      faceClosedMap_restriction
  · exact isEmptyElim i

theorem cellMap_openImage (n : ℕ) (i : Cell n) :
    cellMap n i '' Metric.ball 0 1 = openCell (cellIndex n i) := by
  rw [← cellMap_source n i]
  rcases n with _ | _ | _ | n
  · exact (cellMap 0 i).image_source_eq_target
  · exact (cellMap 1 i).image_source_eq_target
  · exact (cellMap 2 i).image_source_eq_target
  · exact isEmptyElim i

theorem cellMap_pairwiseDisjoint :
    (Set.univ : Set (Sigma Cell)).PairwiseDisjoint
      (fun p ↦ cellMap p.1 p.2 '' Metric.ball 0 1) := by
  intro p hp q hq hpq
  change Disjoint (cellMap p.1 p.2 '' Metric.ball 0 1)
    (cellMap q.1 q.2 '' Metric.ball 0 1)
  rw [cellMap_openImage, cellMap_openImage]
  exact openCells_disjoint (fun h ↦ hpq (indexCell_left_inverse.injective h))

theorem vertex_closed_member : singularVertex ∈ cellMap 0 () '' Metric.closedBall 0 1 := by
  refine ⟨0, by simp, ?_⟩
  change extendCharacteristic vertexClosedMap 0 = singularVertex
  rw [extendCharacteristic_closed vertexClosedMap ⟨0, by simp⟩]
  rfl

theorem edge_sphere_vertex (j : Fin 4) (x : Fin 1 → ℝ) (hx : x ∈ Metric.sphere 0 1) :
    cellMap 1 j x = singularVertex := by
  let y : ClosedBall 1 := ⟨x, Metric.sphere_subset_closedBall hx⟩
  have hn : ‖x‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hx
  let r : ℝ := (closedBallHomeomorph lineLinearEquiv y).1
  have hr : ‖r‖ = 1 := by
    change ‖radialTransport lineLinearEquiv x‖ = 1
    rw [radialTransport_norm, hn]
  have ht : edgeClosedTime y = 0 ∨ edgeClosedTime y = 1 := by
    rw [Real.norm_eq_abs] at hr
    by_cases hr0 : 0 ≤ r
    · right
      apply Subtype.ext
      change (r + 1) / 2 = 1
      rw [abs_of_nonneg hr0] at hr
      linarith
    · left
      apply Subtype.ext
      change (r + 1) / 2 = 0
      rw [abs_of_neg (lt_of_not_ge hr0)] at hr
      linarith
  change extendCharacteristic (edgeClosedMap j) y.1 = singularVertex
  rw [extendCharacteristic_closed]
  change projectedEdge (positiveSide j) (edgeClosedTime y) = singularVertex
  rcases ht with ht | ht
  · rw [ht]; exact (edge_endpoints j).1
  · rw [ht]; exact (edge_endpoints j).2

theorem face_sphere_skeleton (x : Fin 2 → ℝ) (hx : x ∈ Metric.sphere 0 1) :
    cellMap 2 () x ∈ skeleton := by
  let y : ClosedBall 2 := ⟨x, Metric.sphere_subset_closedBall hx⟩
  have hn : ‖x‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hx
  have hb : planeClosedBall y ∈ diskBoundary := by
    change ‖radialTransport planeLinearEquiv x‖ = 1
    rw [radialTransport_norm, hn]
  change extendCharacteristic faceClosedMap y.1 ∈ skeleton
  rw [extendCharacteristic_closed]
  rw [← projection_boundary_eq_skeleton]
  exact ⟨planeClosedBall y, hb, rfl⟩

theorem cellMap_attaching (n : ℕ) (i : Cell n) :
    MapsTo (cellMap n i) (Metric.sphere 0 1)
      (⋃ (m < n) (j : Cell m), cellMap m j '' Metric.closedBall 0 1) := by
  intro x hx
  rcases n with _ | _ | _ | n
  · have hz : x = 0 := Subsingleton.elim _ _
    have hn : ‖x‖ = 0 := by rw [hz, norm_zero]
    have ht : ‖x‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hx
    exfalso
    linarith
  · change cellMap 1 i x ∈ ⋃ (m < 1) (j : Cell m), cellMap m j '' Metric.closedBall 0 1
    rw [edge_sphere_vertex i x hx]
    exact Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨by norm_num,
      Set.mem_iUnion.mpr ⟨(), vertex_closed_member⟩⟩⟩
  · change cellMap 2 () x ∈ ⋃ (m < 2) (j : Cell m), cellMap m j '' Metric.closedBall 0 1
    have hs := face_sphere_skeleton x hx
    rcases hs with hs | hs
    · have he : cellMap 2 () x = singularVertex := Set.mem_singleton_iff.mp hs
      rw [he]
      exact Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨by norm_num,
        Set.mem_iUnion.mpr ⟨(), vertex_closed_member⟩⟩⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hs
      have hm : cellMap 2 () x ∈ cellMap 1 j '' Metric.ball 0 1 := by
        rw [cellMap_openImage]
        exact hj
      exact Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨by norm_num,
        Set.mem_iUnion.mpr ⟨j, Set.image_mono Metric.ball_subset_closedBall hm⟩⟩⟩
  · exact isEmptyElim i

theorem cellMap_union : (⋃ (n : ℕ) (i : Cell n), cellMap n i '' Metric.closedBall 0 1) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact Set.mem_iUnion.mpr ⟨2, Set.mem_iUnion.mpr ⟨(),
    Set.ext_iff.mp facePartial_closedImage x |>.mpr (Set.mem_univ x)⟩⟩

/-- The standard finite CW structure has one zero-cell, four one-cells and one two-cell. -/
def spaceCWComplex : Topology.CWComplex (Set.univ : Set Space) :=
  Topology.CWComplex.mkFinite Set.univ Cell cellMap cell_eventually_empty cellFinite
    cellMap_source cellMap_continuousOn cellMap_inverse_continuousOn
    cellMap_pairwiseDisjoint cellMap_attaching cellMap_union

instance spaceCW : Topology.CWComplex (Set.univ : Set Space) := spaceCWComplex

instance spaceCWFinite : Topology.CWComplex.Finite (Set.univ : Set Space) :=
  Topology.CWComplex.finite_mkFinite Set.univ Cell cellMap cell_eventually_empty cellFinite
    cellMap_source cellMap_continuousOn cellMap_inverse_continuousOn
    cellMap_pairwiseDisjoint cellMap_attaching cellMap_union

theorem standardCW_cell_counts :
    Nat.card (Topology.CWComplex.cell (Set.univ : Set Space) 0) = 1 ∧
    Nat.card (Topology.CWComplex.cell (Set.univ : Set Space) 1) = 4 ∧
    Nat.card (Topology.CWComplex.cell (Set.univ : Set Space) 2) = 1 := by
  change Nat.card (Cell 0) = 1 ∧ Nat.card (Cell 1) = 4 ∧ Nat.card (Cell 2) = 1
  simp [Cell]

theorem standardCW_no_higher_cells (n : ℕ) (hn : 3 ≤ n) :
    IsEmpty (Topology.CWComplex.cell (Set.univ : Set Space) n) := by
  change IsEmpty (Cell n)
  rcases n with _ | _ | _ | n <;> try omega
  infer_instance

theorem standardCW_openCell (n : ℕ) (i : Cell n) :
    Topology.CWComplex.openCell (C := (Set.univ : Set Space)) n i = openCell (cellIndex n i) :=
  cellMap_openImage n i

theorem standardCW_face_characteristic (x : ClosedBall 2) :
    Topology.CWComplex.map (C := (Set.univ : Set Space)) 2 () x.1 = projection (planeClosedBall x) :=
  extendCharacteristic_closed faceClosedMap x

end Topo.GenusTwo.CWCertification
