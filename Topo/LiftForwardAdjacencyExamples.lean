import Topo.LiftForwardAdjacencyClassAdjacency

/-! A concrete nonzero-label shared-terminal pair on the actual sphere.
These checks do not assert that the classical input package is inhabited. -/
noncomputable section
open Set Topology
namespace Topo.LiftForwardAdjacency
open MarkedSphere ClassicalInputs GenusTwoCoverInputs BranchRadialNormalization

def secondQuarter : Arc :=
  ⟨sphereSymmetry 2 '' Set.range quarterParam, Or.inl ⟨symmetrySegment 2 quarterWitness⟩⟩

theorem terminal_pair_intersection : quarterArc.1 ∩ secondQuarter.1 = {mark 1} := by
  ext x
  constructor
  · rintro ⟨⟨s, rfl⟩, y, ⟨t, rfl⟩, he⟩
    have hc := congrArg (fun x : Space ↦ x.1 0) he
    change linearSymmetry 2 (quarterParam t).1 0 = (quarterParam s).1 0 at hc
    rw [linearSymmetry_apply] at hc
    change 1 * (quarterParam t).1 2 = (quarterParam s).1 0 at hc
    rw [one_mul] at hc
    have hn : ‖quarterVector s‖⁻¹ ≠ 0 :=
      inv_ne_zero (norm_ne_zero_iff.mpr (quarterVector_nonzero s))
    have hz : (quarterParam t).1 2 = 0 := by
      simp [quarterParam, quarterVector, PiLp.smul_apply]
    rw [hz] at hc
    simp only [quarterParam, PiLp.smul_apply, smul_eq_mul, quarterVector_coord0] at hc
    have hs : s = 1 := Subtype.ext (by
      have hh : 1 - (s : ℝ) = 0 := (mul_eq_zero.mp hc.symm).resolve_left hn
      change (s : ℝ) = 1
      linarith)
    subst s
    exact quarterWitness.finish
  · intro hx
    have he : x = mark 1 := hx
    subst x
    refine ⟨⟨1, quarterWitness.finish⟩, mark 1, ⟨1, quarterWitness.finish⟩, ?_⟩
    simpa only [sphereSymmetry_mark] using (show mark (label 2 1) = mark 1 from rfl)

theorem terminal_pair_disjoint_interiors :
    Disjoint quarterArc.interior secondQuarter.interior := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hm : x ∈ quarterArc.1 ∩ secondQuarter.1 := ⟨hx.1, hy.1⟩
  rw [terminal_pair_intersection] at hm
  have he : x = mark 1 := hm
  exact hx.2 ⟨1, he.symm⟩

theorem terminal_pair_nonloop : ¬ quarterArc.Loop ∧ ¬ secondQuarter.Loop :=
  ⟨quarterArc.nonloop_iff_segment.mpr ⟨quarterWitness⟩,
    secondQuarter.nonloop_iff_segment.mpr ⟨symmetrySegment 2 quarterWitness⟩⟩

theorem terminal_pair_distinct_endpoints : quarterArc.ends ≠ secondQuarter.ends := by
  change endpoints (Set.range quarterParam) ≠
    endpoints (sphereSymmetry 2 '' Set.range quarterParam)
  rw [quarterWitness.endpoints, (symmetrySegment 2 quarterWitness).endpoints]
  norm_num [quarterWitness, symmetrySegment, label]
  decide

/-- Both parameter endpoints in this example are FINISH endpoints at mark 1.
The radial data is derived for the preselected chart, without taming. -/
theorem terminal_pair_square_data (C : Cover) (D : CompatibleSquare C 1) :
    ∃ R : ℝ, 0 < R ∧ ∃ α β : ℝ,
      (∀ z, ‖z‖ ≤ R → D.chart.downMap z ∈ marks → z = 0) ∧
      quarterArc.1 ∩ carrier D.chart.downMap R =
        D.chart.downMap '' graph (fun _ ↦ α) R ∧
      secondQuarter.1 ∩ carrier D.chart.downMap R =
        D.chart.downMap '' graph (fun _ ↦ β) R ∧
      0 < α - β ∧ α - β < 2 * Real.pi :=
  PL_pair_radial_data C D quarterArc secondQuarter
    terminal_pair_nonloop.1 terminal_pair_nonloop.2 quarter_PL
    (PL_symmetry 2 quarter_PL) terminal_pair_intersection

/-- Concrete check at every positive AND negative vertex. -/
theorem six_vertex_radial_sanity (k : Mark) :
    ∃ R : ℝ, 0 < R ∧ ∃ α : ℝ,
      (sphereSymmetry k '' Set.range quarterParam) ∩ carrier (coneAt k) R =
        coneAt k '' graph (fun _ ↦ α) R := by
  apply PL_radial_graph (symmetrySegment k quarterWitness)
  · refine ⟨mark 0, ⟨0, quarterWitness.start⟩, ?_⟩
    simp
  · exact PL_symmetry k quarter_PL

end Topo.LiftForwardAdjacency
