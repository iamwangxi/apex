import Topo.PolygonVertexChart
import Mathlib.Topology.LocalAtTarget

/-! The six actual open cells and their characteristic maps in the octagon quotient. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwo.OctagonCells

abbrev OpenEdge := Ioo (0 : ℝ) 1

def openTime (t : OpenEdge) : unitInterval := ⟨t.1, t.2.1.le, t.2.2.le⟩
def projectedEdge (k : Fin 8) : unitInterval → Space := projection ∘ edge k

theorem projectedEdge_continuous (k : Fin 8) : Continuous (projectedEdge k) :=
  projection_continuous.comp (edge_continuous k)

theorem projectedEdge_eq_vertex_iff (k : Fin 8) (t : unitInterval) :
    projectedEdge k t = singularVertex ↔ t = 0 ∨ t = 1 := by
  change projection (edge k t) = projection (vertex 0) ↔ _
  rw [eq_comm, vertex_fiber, edge_mem_vertices_iff]

theorem projectedEdge_ne_vertex_iff (k : Fin 8) (t : unitInterval) :
    projectedEdge k t ≠ singularVertex ↔ (0 : ℝ) < t ∧ (t : ℝ) < 1 := by
  rw [ne_eq, projectedEdge_eq_vertex_iff, not_or]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨lt_of_le_of_ne t.2.1 (fun he ↦ h0 (Subtype.ext he.symm)),
      lt_of_le_of_ne t.2.2 (fun he ↦ h1 (Subtype.ext he))⟩
  · rintro ⟨h0, h1⟩
    constructor <;> intro he <;> subst t <;> norm_num at *

/-- Removing the only vertex removes exactly the endpoints of a characteristic edge. -/
def strictIntervalHomeomorph (k : Fin 8) :
    OpenEdge ≃ₜ (projectedEdge k ⁻¹' {x | x ≠ singularVertex}) where
  toFun t := ⟨openTime t, (projectedEdge_ne_vertex_iff k _).mpr t.2⟩
  invFun t := ⟨t.1.1, (projectedEdge_ne_vertex_iff k _).mp t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

def openEdgeMap (k : Fin 8) : OpenEdge → Space := projectedEdge k ∘ openTime

theorem openEdgeMap_injective (k : Fin 8) : Function.Injective (openEdgeMap k) := by
  intro t s h
  rcases (edge_interior_fiber k (openTime t) t.2 (edge k (openTime s))).mp h with he | he
  · exact Subtype.ext (congrArg (fun u : unitInterval ↦ u.1)
      (edge_interior_unique (t := openTime t) t.2 he.symm).2)
  · have he' := (edge_interior_unique (t := openTime s) s.2 he).1
    exact (mate_ne k he'.symm).elim

/-- Compactness of the closed interval gives the inverse continuity on the open edge. -/
theorem openEdgeMap_isEmbedding (k : Fin 8) : IsEmbedding (openEdgeMap k) := by
  let S : Set Space := {x | x ≠ singularVertex}
  let f := S.restrictPreimage (projectedEdge k)
  have hf : Continuous f := (projectedEdge_continuous k).restrictPreimage
  have hi : Function.Injective f := by
    intro t s h
    have ht := (projectedEdge_ne_vertex_iff k t.1).mp t.2
    have hs := (projectedEdge_ne_vertex_iff k s.1).mp s.2
    apply Subtype.ext
    apply Subtype.ext
    rcases (edge_interior_fiber k t.1 ht (edge k s.1)).mp
      (congrArg Subtype.val h) with he | he
    · exact congrArg (fun u : unitInterval ↦ u.1) (edge_interior_unique ht he.symm).2
    · exact (mate_ne k (edge_interior_unique hs he).1.symm).elim
  have hc : IsClosedMap f := (projectedEdge_continuous k).isClosedMap.restrictPreimage S
  have he : IsEmbedding f :=
    (IsClosedEmbedding.of_continuous_injective_isClosedMap hf hi hc).isEmbedding
  exact (IsEmbedding.subtypeVal.comp he).comp (strictIntervalHomeomorph k).isEmbedding

def edgeMap (j : Fin 4) : OpenEdge → Space := openEdgeMap (positiveSide j)
def edgeCell (j : Fin 4) : Set Space := Set.range (edgeMap j)
def faceCell : Set Space := Set.range interiorMap
def skeleton : Set Space := {singularVertex} ∪ ⋃ j : Fin 4, edgeCell j

def edgeHomeomorph (j : Fin 4) : OpenEdge ≃ₜ edgeCell j :=
  (openEdgeMap_isEmbedding (positiveSide j)).toHomeomorph

theorem edgeCharacteristic_interior (j : Fin 4) (t : OpenEdge) :
    projectedEdge (positiveSide j) (openTime t) = (edgeHomeomorph j t).1 := rfl

def faceHomeomorph : InteriorDisk ≃ₜ faceCell :=
  interiorMap_isOpenEmbedding.isEmbedding.toHomeomorph

theorem positiveSide_injective : Function.Injective positiveSide := by decide

theorem positiveSide_ne_mate (j l : Fin 4) : positiveSide l ≠ mate (positiveSide j) := by
  fin_cases j <;> fin_cases l <;> decide

theorem edgeMap_eq_iff (j l : Fin 4) (t s : OpenEdge) :
    edgeMap j t = edgeMap l s ↔ j = l ∧ t = s := by
  constructor
  · intro h
    rcases (edge_interior_fiber (positiveSide j) (openTime t) t.2
      (edge (positiveSide l) (openTime s))).mp h with he | he
    · obtain ⟨hjl, hts⟩ := edge_interior_unique (t := openTime t) t.2 he.symm
      exact ⟨positiveSide_injective hjl, Subtype.ext (congrArg (fun u : unitInterval ↦ u.1) hts)⟩
    · exact (positiveSide_ne_mate j l
        (edge_interior_unique (t := openTime s) s.2 he).1).elim
  · rintro ⟨rfl, rfl⟩; rfl

theorem edgeCell_ne_vertex (j : Fin 4) {x : Space} (hx : x ∈ edgeCell j) :
    x ≠ singularVertex := by
  obtain ⟨t, rfl⟩ := hx
  exact (projectedEdge_ne_vertex_iff _ _).mpr t.2

theorem edgeCells_disjoint (j l : Fin 4) (hjl : j ≠ l) : Disjoint (edgeCell j) (edgeCell l) := by
  rw [Set.disjoint_left]
  rintro x ⟨t, ht⟩ ⟨s, hs⟩
  exact hjl ((edgeMap_eq_iff j l t s).mp (ht.trans hs.symm)).1

theorem faceCell_disjoint_boundary : Disjoint faceCell (projection '' diskBoundary) := by
  rw [Set.disjoint_left]
  rintro x ⟨z, hz⟩ ⟨y, hy, hxy⟩
  have he := (interior_fiber (interior_norm z)).mp (hz.trans hxy.symm)
  have hy' : ‖(interiorInclusion z).1‖ = 1 := he.symm ▸ hy
  exact (ne_of_lt (interior_norm z)) hy'

theorem skeleton_subset_boundary : skeleton ⊆ projection '' diskBoundary := by
  rintro x (hx | hx)
  · obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨vertex 0, edge_on_boundary 0 0, rfl⟩
  · obtain ⟨j, t, rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨edge (positiveSide j) (openTime t), edge_on_boundary _ _, rfl⟩

theorem projectedEdge_mem_skeleton (k : Fin 8) (t : unitInterval) :
    projectedEdge k t ∈ skeleton := by
  by_cases ht : t = 0 ∨ t = 1
  · left; exact (projectedEdge_eq_vertex_iff k t).mpr ht
  · have ht' : (0 : ℝ) < t ∧ (t : ℝ) < 1 :=
      (projectedEdge_ne_vertex_iff k t).mp (fun he ↦ ht ((projectedEdge_eq_vertex_iff k t).mp he))
    let T : OpenEdge := ⟨t, ht'⟩
    let R : OpenEdge := ⟨unitInterval.symm t, by
      rw [unitInterval.coe_symm_eq]
      constructor <;> linarith [ht'.1, ht'.2]⟩
    right
    fin_cases k
    · exact Set.mem_iUnion.mpr ⟨0, T, rfl⟩
    · exact Set.mem_iUnion.mpr ⟨1, T, rfl⟩
    · exact Set.mem_iUnion.mpr ⟨0, R, (paired_edges 0 (unitInterval.symm t)).trans
        (by simp [negativeSide, projectedEdge])⟩
    · exact Set.mem_iUnion.mpr ⟨1, R, (paired_edges 1 (unitInterval.symm t)).trans
        (by simp [negativeSide, projectedEdge])⟩
    · exact Set.mem_iUnion.mpr ⟨2, T, rfl⟩
    · exact Set.mem_iUnion.mpr ⟨3, T, rfl⟩
    · exact Set.mem_iUnion.mpr ⟨2, R, (paired_edges 2 (unitInterval.symm t)).trans
        (by simp [negativeSide, projectedEdge])⟩
    · exact Set.mem_iUnion.mpr ⟨3, R, (paired_edges 3 (unitInterval.symm t)).trans
        (by simp [negativeSide, projectedEdge])⟩

/-- The attaching image of the two-dimensional characteristic map is exactly the one-skeleton. -/
theorem projection_boundary_eq_skeleton : projection '' diskBoundary = skeleton := by
  apply Set.Subset.antisymm
  · rintro x ⟨y, hy, rfl⟩
    rw [boundary_eq_edges] at hy
    obtain ⟨k, t, rfl⟩ := Set.mem_iUnion.mp hy
    exact projectedEdge_mem_skeleton k t
  · exact skeleton_subset_boundary

theorem cells_cover : skeleton ∪ faceCell = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨y, rfl⟩ := projection_surjective x
  by_cases hy : ‖y.1‖ < 1
  · right
    exact ⟨⟨y.1, by simpa only [Metric.mem_ball, dist_zero_right] using hy⟩, rfl⟩
  · left
    rw [← projection_boundary_eq_skeleton]
    refine ⟨y, ?_, rfl⟩
    have hyle : ‖y.1‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using y.2
    exact le_antisymm hyle (le_of_not_gt hy)

theorem skeleton_disjoint_face : Disjoint skeleton faceCell :=
  (faceCell_disjoint_boundary.mono_right skeleton_subset_boundary).symm

theorem edge_endpoints (j : Fin 4) :
    projectedEdge (positiveSide j) 0 = singularVertex ∧
      projectedEdge (positiveSide j) 1 = singularVertex := by
  constructor <;> apply (projectedEdge_eq_vertex_iff _ _).mpr <;> simp

/-- The characteristic map of the face is literally the defining projection. -/
def faceCharacteristic : Disk → Space := projection

theorem faceCharacteristic_continuous : Continuous faceCharacteristic := projection_continuous

theorem faceCharacteristic_interior (z : InteriorDisk) :
    faceCharacteristic (interiorInclusion z) = (faceHomeomorph z).1 := rfl

theorem faceCharacteristic_boundary : faceCharacteristic '' diskBoundary = skeleton :=
  projection_boundary_eq_skeleton

/-- The quotient topology supplies the weak topology for the characteristic maps. -/
theorem characteristic_weakTopology (A : Set Space) :
    IsClosed A ↔ IsClosed (faceCharacteristic ⁻¹' A) :=
  isQuotientMap_quotient_mk'.isCoinducing.isClosed_preimage.symm

/-- An index for each actual open cell; the four edge indices are distinct. -/
inductive CellIndex
  | vertex
  | seam (j : Fin 4)
  | face
  deriving DecidableEq, Fintype

def dimension : CellIndex → ℕ
  | .vertex => 0
  | .seam _ => 1
  | .face => 2

def openCell : CellIndex → Set Space
  | .vertex => {singularVertex}
  | .seam j => edgeCell j
  | .face => faceCell

theorem openCells_disjoint : Pairwise (fun i j ↦ Disjoint (openCell i) (openCell j)) := by
  intro i j hij
  cases i with
  | vertex =>
    cases j with
    | vertex => exact (hij rfl).elim
    | seam l =>
      change Disjoint {singularVertex} (edgeCell l)
      rw [Set.disjoint_singleton_left]
      exact fun h ↦ edgeCell_ne_vertex l h rfl
    | face => exact skeleton_disjoint_face.mono_left (by intro x hx; exact Or.inl hx)
  | seam k =>
    cases j with
    | vertex =>
      change Disjoint (edgeCell k) {singularVertex}
      rw [Set.disjoint_singleton_right]
      exact fun h ↦ edgeCell_ne_vertex k h rfl
    | seam l => exact edgeCells_disjoint k l (fun h ↦ hij (congrArg CellIndex.seam h))
    | face => exact skeleton_disjoint_face.mono_left (by
        intro x hx; exact Or.inr (Set.mem_iUnion.mpr ⟨k, hx⟩))
  | face =>
    cases j with
    | vertex => exact (skeleton_disjoint_face.mono_left
        (by intro x hx; exact Or.inl hx)).symm
    | seam l => exact (skeleton_disjoint_face.mono_left
        (by intro x hx; exact Or.inr (Set.mem_iUnion.mpr ⟨l, hx⟩))).symm
    | face => exact (hij rfl).elim

theorem openCells_cover : (⋃ i : CellIndex, openCell i) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  have hx : x ∈ skeleton ∪ faceCell := cells_cover ▸ Set.mem_univ x
  rcases hx with (hx | hx) | hx
  · exact Set.mem_iUnion.mpr ⟨.vertex, hx⟩
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨.seam j, hj⟩
  · exact Set.mem_iUnion.mpr ⟨.face, hx⟩

/-- Alternating count of the proved open-cell decomposition. -/
def eulerCharacteristic : ℤ := ∑ i : CellIndex, (-1 : ℤ) ^ dimension i

theorem eulerCharacteristic_eq : eulerCharacteristic = -2 := by
  decide

theorem openCell_nonempty (i : CellIndex) : (openCell i).Nonempty := by
  cases i with
  | vertex => exact ⟨singularVertex, rfl⟩
  | seam j => exact ⟨edgeMap j ⟨1 / 2, by norm_num⟩, Set.mem_range_self _⟩
  | face => exact ⟨interiorMap ⟨0, by simp⟩, Set.mem_range_self _⟩

theorem openCell_injective : Function.Injective openCell := by
  intro i j he
  by_contra hij
  obtain ⟨x, hx⟩ := openCell_nonempty i
  exact Set.disjoint_left.mp (openCells_disjoint hij) hx (he ▸ hx)

theorem cell_counts :
    Fintype.card {i : CellIndex // dimension i = 0} = 1 ∧
    Fintype.card {i : CellIndex // dimension i = 1} = 4 ∧
    Fintype.card {i : CellIndex // dimension i = 2} = 1 ∧
    Fintype.card CellIndex = 6 := by decide

theorem characteristic_weakTopology_all (A : Set Space) :
    IsClosed A ↔ IsClosed (faceCharacteristic ⁻¹' A) ∧
      ∀ j : Fin 4, IsClosed (projectedEdge (positiveSide j) ⁻¹' A) := by
  constructor
  · intro hA
    exact ⟨hA.preimage faceCharacteristic_continuous,
      fun j ↦ hA.preimage (projectedEdge_continuous _)⟩
  · intro hA
    exact (characteristic_weakTopology A).mpr hA.1

/-- A concrete finite CW certificate using intervals and the complex unit disk.
Its fields include inverse continuity, attaching maps and weak topology. -/
structure FiniteCellCertificate where
  edges : ∀ j : Fin 4, OpenEdge ≃ₜ edgeCell j
  face : InteriorDisk ≃ₜ faceCell
  pairwise_disjoint : Pairwise (fun i j ↦ Disjoint (openCell i) (openCell j))
  cover : (⋃ i : CellIndex, openCell i) = Set.univ
  nonempty : ∀ i : CellIndex, (openCell i).Nonempty
  edge_continuity : ∀ j : Fin 4, Continuous (projectedEdge (positiveSide j))
  edge_restriction : ∀ (j : Fin 4) (t : OpenEdge),
    projectedEdge (positiveSide j) (openTime t) = (edges j t).1
  edge_attaching : ∀ j : Fin 4,
    projectedEdge (positiveSide j) 0 = singularVertex ∧
      projectedEdge (positiveSide j) 1 = singularVertex
  face_continuity : Continuous faceCharacteristic
  face_restriction : ∀ z : InteriorDisk,
    faceCharacteristic (interiorInclusion z) = (face z).1
  face_attaching : faceCharacteristic '' diskBoundary = skeleton
  weak_topology : ∀ A : Set Space,
    IsClosed A ↔ IsClosed (faceCharacteristic ⁻¹' A) ∧
      ∀ j : Fin 4, IsClosed (projectedEdge (positiveSide j) ⁻¹' A)

/-- The characteristic map in this certificate is the original quotient projection. -/
def finiteCellDecomposition : FiniteCellCertificate where
  edges := edgeHomeomorph
  face := faceHomeomorph
  pairwise_disjoint := openCells_disjoint
  cover := openCells_cover
  nonempty := openCell_nonempty
  edge_continuity j := projectedEdge_continuous (positiveSide j)
  edge_restriction := edgeCharacteristic_interior
  edge_attaching := edge_endpoints
  face_continuity := faceCharacteristic_continuous
  face_restriction := faceCharacteristic_interior
  face_attaching := faceCharacteristic_boundary
  weak_topology := characteristic_weakTopology_all

end Topo.GenusTwo.OctagonCells
