import Topo.BranchRadialNormalizationPLDirections
import Topo.BranchRadialNormalizationNormalization
import Topo.ClassicalInputExamples

/-! OctahedralPL plus a genuine non-loop interval witness gives a single
radial germ at +e₀ in the explicit cone coordinates. In particular, this
module does not assume a monotone radius or a radial-graph certificate. -/
noncomputable section
open Set Topology
namespace Topo.BranchRadialNormalizationPLRoute
open MarkedSphere ClassicalInputs BranchRadialNormalization

def initialParam (d t : unitInterval) : unitInterval :=
  ⟨(d : ℝ) * (t : ℝ), ⟨mul_nonneg d.2.1 t.2.1, by
    have hd0 := d.2.1
    have hd1 := d.2.2
    have ht0 := t.2.1
    have ht1 := t.2.2
    nlinarith⟩⟩

theorem continuous_prefix (d : unitInterval) : Continuous (initialParam d) :=
  (continuous_const.mul continuous_subtype_val).subtype_mk _

theorem PL_radial_germ_at_zero {Z : Set Space} (w : SegmentWitness Z)
    (hw : w.first = 0) (hPL : OctahedralPL Z) :
    ∃ R : ℝ, 0 < R ∧ ∃ u : ℂ, ‖u‖ = 1 ∧
      Z ∩ carrier conePoint R = conePoint '' {z | ∃ r ∈ Icc 0 R, z = r • u} := by
  obtain ⟨n, p, q, hpq, hZ⟩ := hPL
  obtain ⟨U, hU, hu0, F, hF, hdir⟩ := pl_directions_near_vertex0 n p q hpq
  have hw0 : w.param 0 = mark 0 := by rw [w.start, hw]
  have hh0 : mark 0 ∈ hemisphere := by
    change 0 < (mark 0).1 0
    norm_num [mark, markVector]
  have hn := w.continuous.continuousAt.preimage_mem_nhds
    ((hU.inter hemisphere_open).mem_nhds (show w.param 0 ∈ U ∩ hemisphere by rw [hw0]; exact ⟨hu0, hh0⟩))
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hn
  let d : unitInterval := ⟨min (ε / 2) (1 / 2), by
    constructor
    · exact (lt_min (by linarith) (by norm_num)).le
    · exact (min_le_right _ _).trans (by norm_num)⟩
  have hd : 0 < (d : ℝ) := lt_min (by linarith) (by norm_num)
  have hsmall : ∀ t, w.param (initialParam d t) ∈ U ∩ hemisphere := by
    intro t
    apply hb
    change dist ((d : ℝ) * (t : ℝ)) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg d.2.1 t.2.1)]
    have hde : (d : ℝ) ≤ ε / 2 := min_le_left _ _
    have ht1 := t.2.2
    nlinarith [t.2.1]
  let γ : unitInterval → ℂ := fun t ↦ coneHomeomorph.symm ⟨w.param (initialParam d t), (hsmall t).2⟩
  have hγ : Continuous γ := coneHomeomorph.symm.continuous.comp
    ((w.continuous.comp (continuous_prefix d)).subtype_mk (fun t ↦ (hsmall t).2))
  have hpoint : ∀ t, conePoint (γ t) = w.param (initialParam d t) := fun t ↦
    congrArg Subtype.val (coneHomeomorph.apply_symm_apply _)
  have hγ0 : γ 0 = 0 := by
    apply conePoint_openEmbedding.injective
    rw [hpoint, show initialParam d 0 = 0 by apply Subtype.ext; simp [initialParam], hw0, conePoint_center]
  have hinj : Function.Injective γ := by
    intro s t he
    have he' := w.injective ((hpoint s).symm.trans ((congrArg conePoint he).trans (hpoint t)))
    have hr := congrArg Subtype.val he'
    change (d : ℝ) * (s : ℝ) = (d : ℝ) * (t : ℝ) at hr
    exact Subtype.ext (mul_left_cancel₀ hd.ne' hr)
  have hγdir : ∀ t, t ≠ 0 → direction (γ t) ∈ F := by
    intro t ht
    have hz : γ t ≠ 0 := fun he ↦ ht (hinj (he.trans hγ0.symm))
    apply hdir _ hz
    rw [hpoint, ← hZ]
    exact ⟨w.image.le ⟨initialParam d t, rfl⟩, (hsmall t).1⟩
  obtain ⟨R₀, hR₀, u, hu, hfan⟩ := finite_fan_radial_germ γ hγ hinj hγ0 F hF hγdir
  let T := w.param '' Icc d 1
  have hT : IsClosed T := w.continuous.isClosedMap _ isClosed_Icc
  have hnot : mark 0 ∉ T := by
    rintro ⟨t, ht, he⟩
    have ht0 : t = 0 := w.injective (he.trans hw0.symm)
    subst t
    have hh := ht.1
    change (d : ℝ) ≤ 0 at hh
    linarith
  have hB0 : (0 : ℂ) ∈ conePoint ⁻¹' Tᶜ := by rw [mem_preimage, conePoint_center]; exact hnot
  obtain ⟨ρ, hρ, hρball⟩ := Metric.mem_nhds_iff.mp
    ((hT.isOpen_compl.preimage conePoint_continuous).mem_nhds hB0)
  let R := min R₀ (ρ / 2)
  have hR : 0 < R := lt_min hR₀ (by linarith)
  have hRR : R ≤ R₀ := min_le_left _ _
  have hzmem : ∀ z, ‖z‖ ≤ R → (conePoint z ∈ Z ↔ z ∈ Set.range γ) := by
    intro z hz
    have hzT : conePoint z ∉ T := hρball (by
      rw [Metric.mem_ball, dist_zero_right]
      have := min_le_right R₀ (ρ / 2)
      linarith)
    constructor
    · intro hx
      rw [← w.image] at hx
      obtain ⟨t, ht⟩ := hx
      have htd : t < d := by
        by_contra hn
        exact hzT ⟨t, ⟨le_of_not_gt hn, by exact le_top⟩, ht⟩
      let s : unitInterval := ⟨(t : ℝ) / (d : ℝ), ⟨div_nonneg t.2.1 hd.le,
        (div_le_one hd).mpr (by exact le_of_lt htd)⟩⟩
      have hs : initialParam d s = t := by
        apply Subtype.ext
        change (d : ℝ) * ((t : ℝ) / (d : ℝ)) = (t : ℝ)
        field_simp
      refine ⟨s, conePoint_openEmbedding.injective ?_⟩
      rw [hpoint, hs, ht]
    · rintro ⟨s, rfl⟩
      rw [hpoint]
      exact w.image.le ⟨initialParam d s, rfl⟩
  have hfanR : Set.range γ ∩ Metric.closedBall 0 R = {z | ∃ r ∈ Icc 0 R, z = r • u} := by
    ext z
    constructor
    · rintro ⟨hz, hzR⟩
      have hzR₀ := (Metric.closedBall_subset_closedBall hRR) hzR
      have hm : z ∈ {z | ∃ r ∈ Icc 0 R₀, z = r • u} := hfan ▸ ⟨hz, hzR₀⟩
      obtain ⟨r, hr, rfl⟩ := hm
      refine ⟨r, ⟨hr.1, ?_⟩, rfl⟩
      simpa only [Metric.mem_closedBall, dist_zero_right, norm_smul, hu,
        mul_one, Real.norm_eq_abs, abs_of_nonneg hr.1] using hzR
    · rintro ⟨r, hr, rfl⟩
      refine ⟨?_, ?_⟩
      · have hm : r • u ∈ Set.range γ ∩ Metric.closedBall 0 R₀ :=
          hfan.symm ▸ ⟨r, ⟨hr.1, hr.2.trans hRR⟩, rfl⟩
        exact hm.1
      · simpa only [Metric.mem_closedBall, dist_zero_right, norm_smul, hu,
          mul_one, Real.norm_eq_abs, abs_of_nonneg hr.1] using hr.2
  refine ⟨R, hR, u, hu, ?_⟩
  rw [← hfanR, carrier_eq]
  ext x
  constructor
  · rintro ⟨hx, ⟨z, hz, rfl⟩⟩
    exact ⟨z, ⟨(hzmem z (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz)).mp hx, hz⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hzR⟩, rfl⟩
    exact ⟨(hzmem z (by simpa only [Metric.mem_closedBall, dist_zero_right] using hzR)).mpr hz,
      ⟨z, hzR, rfl⟩⟩

theorem quarter_radial_germ :
    ∃ R : ℝ, 0 < R ∧ ∃ u : ℂ, ‖u‖ = 1 ∧
      Set.range quarterParam ∩ carrier conePoint R =
        conePoint '' {z | ∃ r ∈ Icc 0 R, z = r • u} :=
  PL_radial_germ_at_zero quarterWitness rfl quarter_PL

/-- Exact constant-angle data in the pre-existing BranchRadialNormalization `graph` interface. -/
theorem PL_radial_graph_at_zero {Z : Set Space} (w : SegmentWitness Z)
    (hw : w.first = 0) (hPL : OctahedralPL Z) :
    ∃ R : ℝ, 0 < R ∧ ∃ a : ℝ,
      Z ∩ carrier conePoint R = conePoint '' graph (fun _ ↦ a) R := by
  obtain ⟨R, hR, u, hu, he⟩ := PL_radial_germ_at_zero w hw hPL
  let c : Circle := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
  obtain ⟨a, ha⟩ := Circle.exp_surjective c
  have hp : phase a = u := congrArg (fun z : Circle ↦ (z : ℂ)) ha
  have hv : ∀ r : ℝ, r • u = polar r a := by
    intro r
    simp [polar, hp, Algebra.smul_def]
  refine ⟨R, hR, a, he.trans ?_⟩
  apply congrArg (Set.image conePoint)
  ext z
  constructor <;> rintro ⟨r, hr, hz⟩
  · exact ⟨r, hr, hz.trans (hv r)⟩
  · exact ⟨r, hr, hz.trans (hv r).symm⟩

end Topo.BranchRadialNormalizationPLRoute
