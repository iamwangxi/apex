import Topo.ArcFaceSmallRegions

/-! The twelve-vertex bound for the actual six-marked-sphere arc complex,
including loops, parallel arcs and disconnected representative systems. -/

noncomputable section
open Set Topology

namespace Topo.ArcFaceSharpBound
open MarkedSphere ClassicalInputs RealRibbon ArcFaceSmallRegions
attribute [local instance] Classical.propDecidable

variable {E F : Type} [Fintype E] [Fintype F] [Nonempty F]
    {G : ArcSystem E} {N : RegularNeighborhood G} (P : PlanarComplement N F)

omit [Nonempty F] in
/-- The boundary darts count each edge twice, also for loops and bridges. -/
theorem total_face_darts : ∑ f : F, (faceDarts P f).card = 2 * Fintype.card E := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (E × Bool))) (t := (Finset.univ : Finset F))
    (f := P.side) (by intro d _; exact Finset.mem_univ _)
  simpa only [faceDarts, Finset.sum_filter, Finset.card_univ, Fintype.card_prod,
    Fintype.card_bool, Nat.mul_comm] using h.symm

/-- A genus-zero complementary piece with b boundary circles contributes
3(2-b) to the Euler count. Unused marks pay for monogons and bigons. -/
theorem face_degree_budget [Nonempty E]
    (hG : G.vertices = usedMarks G Finset.univ) (hm : 2 ≤ Fintype.card E)
    (hl : P.ribbon.Legal) (f : F) :
    3 * (2 - (P.boundaryCount f : ℤ)) ≤
      ((faceDarts P f).card : ℤ) + 3 * (Budget.Map.k (P.ribbon.faceAtoms f) : ℤ) := by
  by_cases hc : P.boundaryCount f = 1
  · by_cases hs : (faceDarts P f).card ≤ 2
    · have hk := small_disk_face_positive P hG hm hl f hc hs
      omega
    · omega
  · have hp := P.boundaryCount_pos f
    omega

/-- Euler and the six-mark budget give the sharp uniform upper bound.
The representative graph need not be connected or maximal. -/
theorem edge_card_le_twelve
    (hG : G.vertices = usedMarks G Finset.univ) (hl : P.ribbon.Legal) :
    Fintype.card E ≤ 12 := by
  by_cases hm : 2 ≤ Fintype.card E
  swap
  · omega
  let : Nonempty E := Fintype.card_pos_iff.mp (by omega)
  have hsum := Finset.sum_le_sum (fun f (_ : f ∈ Finset.univ) ↦
    face_degree_budget P hG hm hl f)
  have hlen := total_face_darts P
  have hk := P.ribbon.total_face_budget
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum, hlen, hk] at hsum
  have he := P.euler
  have hv := P.ribbon.marks_partition
  rw [P.ribbon_used, ← hG] at hv
  omega

/-- At twelve edges the Euler estimate is an equality: all six marks are
used, and the eight complementary pieces have one triangular boundary walk.
Three darts are counted with multiplicity, as required for folded triangles. -/
theorem twelve_edges_triangle_regions
    (hG : G.vertices = usedMarks G Finset.univ) (hl : P.ribbon.Legal)
    (h12 : Fintype.card E = 12) :
    G.vertices.card = 6 ∧ Fintype.card F = 8 ∧
      ∀ f, P.boundaryCount f = 1 ∧ (faceDarts P f).card = 3 ∧
        Budget.Map.k (P.ribbon.faceAtoms f) = 0 := by
  let : Nonempty E := Fintype.card_pos_iff.mp (by omega)
  have hm : 2 ≤ Fintype.card E := by omega
  have hlen := total_face_darts P
  have hk := P.ribbon.total_face_budget
  have hv := P.ribbon.marks_partition
  rw [P.ribbon_used, ← hG] at hv
  have hsumeq : (∑ f : F, 3 * (2 - (P.boundaryCount f : ℤ))) =
      ∑ f : F, (((faceDarts P f).card : ℤ) +
        3 * (Budget.Map.k (P.ribbon.faceAtoms f) : ℤ)) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum, hlen, hk]
    have he := P.euler
    omega
  have heq (f : F) : 3 * (2 - (P.boundaryCount f : ℤ)) =
      ((faceDarts P f).card : ℤ) + 3 * (Budget.Map.k (P.ribbon.faceAtoms f) : ℤ) :=
    (Finset.sum_eq_sum_iff_of_le (fun f (_ : f ∈ Finset.univ) ↦
      face_degree_budget P hG hm hl f)).mp hsumeq f (Finset.mem_univ _)
  have hfaces (f : F) : P.boundaryCount f = 1 ∧ (faceDarts P f).card = 3 ∧
      Budget.Map.k (P.ribbon.faceAtoms f) = 0 := by
    have hpositive : 0 < (faceDarts P f).card := by
      apply Finset.card_pos.mpr
      rcases P.ribbon_face_incident hG f with hzero | ⟨d, hd⟩
      · omega
      · exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
    have hb := P.boundaryCount_pos f
    have hf := heq f
    have hbc : P.boundaryCount f = 1 := by omega
    have hk0 : Budget.Map.k (P.ribbon.faceAtoms f) = 0 := by omega
    exact ⟨hbc, by omega, hk0⟩
  have hk0 : ∑ f : F, Budget.Map.k (P.ribbon.faceAtoms f) = 0 := by
    apply Finset.sum_eq_zero
    intro f _
    exact (hfaces f).2.2
  have hV : G.vertices.card = 6 := by omega
  have hF : Fintype.card F = 8 := by
    have he := P.euler
    simp_rw [fun f ↦ (hfaces f).1] at he
    simp only [h12, hV, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
    omega
  exact ⟨hV, hF, hfaces⟩

/-- Every face of A has at most twelve vertices, using only inputs already
present in CurveComplexClassical. Open-edge local flatness is the proved OpenEdgeFlatness theorem. -/
theorem face_card_le_twelve
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c2a : JordanSchoenflies)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (s : Finset MarkedSphere.Vertex) (hs : s ∈ A.faces) : s.card ≤ 12 := by
  let D := CurveComplexContractibility.legalFaceData c1 c1r c3 OpenEdgeFlatness.openEdgeLocalFlatness c2a c4i c4ls s hs
  have h := edge_card_le_twelve D.certificate.complement D.certificate.tamed_tight
    (by convert D.legal using 1; rfl)
  simpa only [Fintype.card_coe] using h

theorem bad_card_le_twelve
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c2a : JordanSchoenflies)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (s : Finset MarkedSphere.Vertex) (hs : s ∈ A.faces) : (badFiltration.bv s).card ≤ 12 :=
  (Finset.card_le_card (badFiltration.bv_subset s)).trans
    (face_card_le_twelve c1 c1r c3 c2a c4i c4ls s hs)

/-- The usual dimension of a nonempty simplex is its cardinality minus one. -/
theorem simplex_dimension_le_eleven
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c2a : JordanSchoenflies)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (s : Finset MarkedSphere.Vertex) (hs : s ∈ A.faces) : (s.card : ℤ) - 1 ≤ 11 := by
  have h := face_card_le_twelve c1 c1r c3 c2a c4i c4ls s hs
  omega

/-- Lemma 8.5(iv): the filtration reaches A at twelve. -/
theorem stage_twelve_eq_arcComplex
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c2a : JordanSchoenflies)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit) :
    badFiltration.stage 12 = A :=
  badFiltration.stage_eq_of_bound 12 (bad_card_le_twelve c1 c1r c3 c2a c4i c4ls)

/-- Lemma 8.5(iv): there are no pure bad faces of cardinality greater than twelve. -/
theorem stratum_eq_empty_of_twelve_lt
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c2a : JordanSchoenflies)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (p : ℕ) (hp : 12 < p) : badFiltration.stratum p = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro s hs
  have h := face_card_le_twelve c1 c1r c3 c2a c4i c4ls s hs.1
  have he := hs.2.1
  omega

end Topo.ArcFaceSharpBound
