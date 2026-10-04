import Topo.ConeCompatibleCoverInputs
import Topo.LiftForwardAdjacencyEndpoints

/-! Deriving the radial data and angular gap, then applying BranchRadialNormalization.
No radial-germ or normalization conclusion is assumed as a classical input. -/
noncomputable section
open Set Topology
namespace Topo.LiftForwardAdjacency
open MarkedSphere ClassicalInputs GenusTwoCoverInputs BranchRadialNormalization

theorem graph_eq_of_phase_eq {a b : ℝ} (he : phase a = phase b) (R : ℝ) :
    graph (fun _ ↦ a) R = graph (fun _ ↦ b) R := by
  unfold graph polar
  simp only [he]

theorem PL_pair_radial_data (C : Cover) {k : Mark} (D : CompatibleSquare C k)
    (a b : Arc) (hna : ¬ a.Loop) (hnb : ¬ b.Loop)
    (hpa : OctahedralPL a.1) (hpb : OctahedralPL b.1)
    (hi : a.1 ∩ b.1 = {mark k}) :
    ∃ R : ℝ, 0 < R ∧ ∃ α β : ℝ,
      (∀ z, ‖z‖ ≤ R → D.chart.downMap z ∈ marks → z = 0) ∧
      a.1 ∩ carrier D.chart.downMap R = D.chart.downMap '' graph (fun _ ↦ α) R ∧
      b.1 ∩ carrier D.chart.downMap R = D.chart.downMap '' graph (fun _ ↦ β) R ∧
      0 < α - β ∧ α - β < 2 * Real.pi := by
  have hkm : mark k ∈ a.1 ∩ b.1 := by rw [hi]; exact Set.mem_singleton _
  obtain ⟨wa⟩ := a.nonloop_iff_segment.mp hna
  obtain ⟨wb⟩ := b.nonloop_iff_segment.mp hnb
  obtain ⟨Ra, hRa, α, hα⟩ := PL_radial_graph wa hkm.1 hpa
  obtain ⟨Rb, hRb, β, hβ⟩ := PL_radial_graph wb hkm.2 hpb
  let R := min Ra (min Rb (D.radius / 2))
  have hR : 0 < R := lt_min hRa (lt_min hRb (by linarith [D.radius_pos]))
  have hRRa : R ≤ Ra := min_le_left _ _
  have hRRb : R ≤ Rb := (min_le_right _ _).trans (min_le_left _ _)
  have hRD : R < D.radius := by
    have hh : R ≤ D.radius / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith [D.radius_pos]
  have ha : a.1 ∩ carrier (coneAt k) R = coneAt k '' graph (fun _ ↦ α) R :=
    representation_restrict (coneAt_openEmbedding k) hα hRRa
  have hb : b.1 ∩ carrier (coneAt k) R = coneAt k '' graph (fun _ ↦ β) R :=
    representation_restrict (coneAt_openEmbedding k) hβ hRRb
  have hne : phase α ≠ phase β := by
    intro he
    let z := polar R α
    have hzα : z ∈ graph (fun _ ↦ α) R := ⟨R, ⟨hR.le, le_rfl⟩, rfl⟩
    have hzβ : z ∈ graph (fun _ ↦ β) R := by
      rw [← graph_eq_of_phase_eq he]; exact hzα
    have hxa : coneAt k z ∈ a.1 := (ha.symm ▸
      (show coneAt k z ∈ coneAt k '' graph (fun _ ↦ α) R from ⟨z, hzα, rfl⟩)).1
    have hxb : coneAt k z ∈ b.1 := (hb.symm ▸
      (show coneAt k z ∈ coneAt k '' graph (fun _ ↦ β) R from ⟨z, hzβ, rfl⟩)).1
    have hxk : coneAt k z = mark k := by
      have hm : coneAt k z ∈ a.1 ∩ b.1 := ⟨hxa, hxb⟩
      rw [hi] at hm
      exact hm
    have hz0 : z = 0 := (coneAt_openEmbedding k).injective
      (hxk.trans (coneAt_center k).symm)
    have hn := congrArg norm hz0
    simp only [z, norm_polar, abs_of_pos hR, norm_zero] at hn
    linarith
  let x : Circle := Circle.exp β
  let y : Circle := Circle.exp α
  have hxy : x ≠ y := fun he ↦ hne (congrArg (fun c : Circle ↦ (c : ℂ)) he.symm)
  let δ := Circle.angleDiff x y
  have hδ : 0 < δ := Circle.angleDiff_pos hxy
  have hδ2 : δ < 2 * Real.pi := Circle.angleDiff_lt_two_pi x y
  have hphase : phase (δ + β) = phase α := by
    exact congrArg (fun c : Circle ↦ (c : ℂ))
      ((Circle.exp_add δ β).trans (Circle.exp_angleDiff_mul (x := x) (y := y)))
  refine ⟨R, hR, δ + β, β, ?_, ?_, ?_, by linarith, by linarith⟩
  · intro z hz hm
    rw [D.agrees z (hz.trans_lt hRD)] at hm
    exact coneAt_marks k z hm
  · rw [D.carrier_eq_cone hRD, D.graph_eq_cone hRD,
      graph_eq_of_phase_eq hphase]
    exact ha
  · rw [D.carrier_eq_cone hRD, D.graph_eq_cone hRD]
    exact hb

/-- A PL pair meeting only at one mark acquires a single transverse lifted
intersection, through the explicit normalization already proved in BranchRadialNormalization. -/
theorem normalize_PL_shared (C : Cover) {k : Mark} (D : CompatibleSquare C k)
    (a b : Arc) (hna : ¬ a.Loop) (hnb : ¬ b.Loop)
    (hpa : OctahedralPL a.1) (hpb : OctahedralPL b.1)
    (hi : a.1 ∩ b.1 = {mark k}) :
    ∃ H K : AmbientIsotopy marks,
      (∀ t, H.slice t '' a.1 ∩ K.slice t '' b.1 = a.1 ∩ b.1) ∧
      SurfaceCurves.CrossesAt (C.p ⁻¹' (H.slice 1 '' a.1))
        (C.p ⁻¹' (K.slice 1 '' b.1)) D.point := by
  obtain ⟨R, hR, α, β, hm, ha, hb, hlo, hhi⟩ :=
    PL_pair_radial_data C D a b hna hnb hpa hpb hi
  obtain ⟨H, K, _, hkeep, _, _, _, _, hcross, _, _⟩ :=
    D.chart.normalization_of_polar_data D.projects_to hR a b (fun _ ↦ α) (fun _ ↦ β)
      continuous_const continuous_const hm ha hb (fun _ _ _ ↦ ⟨hlo, hhi⟩)
  exact ⟨H, K, hkeep, hcross⟩

end Topo.LiftForwardAdjacency
