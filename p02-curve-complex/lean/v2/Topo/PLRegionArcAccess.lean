import Topo.ArcSurgeryBoundaryPLCompletion
import Topo.SphereFinitePunctures

/-! Endpoint access into a specified complementary region of a finite PL set. -/

noncomputable section
open Set Topology

namespace Topo.PLRegionArcAccess
open MarkedSphere ClassicalInputs BranchRadialNormalizationPLRoute Topo.OpenEdgeFlatness
open MarkedSphere.ArcSurgeryBoundaryPLCompletion MarkedSphere.ArcSurgeryBoundaryArcTools

theorem direction_mul (u v : ℂ) : direction (u * v) = direction u * direction v := by
  simp only [direction, norm_mul, mul_inv_rev]
  rw [smul_mul_smul]
  rw [mul_comm (‖v‖⁻¹) (‖u‖⁻¹)]

theorem slope_directions_injective (u : ℂ) (hu : u ≠ 0) :
    Function.Injective (fun r : ℝ ↦ direction (u * (⟨1, r⟩ : ℂ))) := by
  intro r s hrs
  simp only [direction_mul] at hrs
  apply direction_slope_injective
  apply mul_left_cancel₀ _ hrs
  exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hu)) hu

/-- A nonempty open plane set contains a direction outside any finite list. -/
theorem open_set_direction_outside (U : Set ℂ) (hU : IsOpen U) (hn : U.Nonempty)
    (F : Set ℂ) (hF : F.Finite) : ∃ z ∈ U, z ≠ 0 ∧ direction z ∉ F := by
  obtain ⟨a, ha⟩ := hn
  have hinfinite := infinite_of_mem_nhds a (hU.mem_nhds ha)
  obtain ⟨u, hu, hu0⟩ := hinfinite.exists_notMem_finite (Set.finite_singleton 0)
  have hu0' : u ≠ 0 := by simpa only [Set.mem_singleton_iff] using hu0
  let f : ℝ → ℂ := fun r ↦ u * (⟨1, r⟩ : ℂ)
  have hf : Continuous f := by
    have hf' : Continuous (fun r : ℝ ↦ u * ((r : ℂ) * Complex.I + 1)) := by fun_prop
    convert hf' using 1
    ext r
    apply Complex.ext <;> simp [f]
  have hf0 : f 0 = u := by simp [f, Complex.ext_iff]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hf) 0
    (by change f 0 ∈ U; rw [hf0]; exact hu)
  have hinf : (f ⁻¹' U ∩ Set.Ioo (-r) r).Infinite := by
    apply (Set.Ioo_infinite (by linarith : -r < r)).mono
    intro x hx
    refine ⟨hball ?_, hx⟩
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt, Set.mem_Ioo] using hx
  have hdinf := hinf.image (slope_directions_injective u hu0').injOn
  obtain ⟨z, ⟨t, ht, rfl⟩, hz⟩ := hdinf.exists_notMem_finite hF
  refine ⟨f t, ht.1, ?_, hz⟩
  exact mul_ne_zero hu0' (slope_ne_zero t)

/-- The positive part of the access interval lies in the specified actual
component, rather than merely in some component of the complement. -/
theorem endpoint_access_in_component {Z U : Set Space} (hPL : OctahedralPL Z)
    (hU : IsOpen U)
    (hcomponent : ∀ y ∈ U, connectedComponentIn Zᶜ y = U)
    (x : Space) (hx : x ∈ closure U) :
    ∃ f : C(unitInterval, Space), Function.Injective f ∧ f 0 = x ∧
      ∀ t, t ≠ 0 → f t ∈ U := by
  obtain ⟨V, hV, hxV, F, hF, hdir⟩ := pl_directions_near Z hPL x
  let j := centralChart x
  have hj := centralChart_openEmbedding x
  have hj0 : j 0 = x := centralChart_zero x
  obtain ⟨R, hR, hRV⟩ := Metric.isOpen_iff.mp (hV.preimage hj.continuous)
    0 (by change j 0 ∈ V; rw [hj0]; exact hxV)
  have hopen : IsOpen (j ⁻¹' U ∩ Metric.ball 0 R) := (hU.preimage hj.continuous).inter Metric.isOpen_ball
  have hnonempty : (j ⁻¹' U ∩ Metric.ball 0 R).Nonempty := by
    obtain ⟨y, hyball, hyU⟩ := mem_closure_iff.mp hx (j '' Metric.ball 0 R)
      (hj.isOpenMap _ Metric.isOpen_ball) ⟨0, by simpa using hR, hj0⟩
    obtain ⟨z, hz, rfl⟩ := hyball
    exact ⟨z, hyU, hz⟩
  obtain ⟨z, hz, hz0, hzF⟩ := open_set_direction_outside _ hopen hnonempty F hF
  let f : C(unitInterval, Space) := ⟨fun t ↦ j ((t : ℝ) • z), hj.continuous.comp (by fun_prop)⟩
  have hinj : Function.Injective f := by
    intro s t hst
    apply Subtype.ext
    exact smul_left_injective ℝ hz0 (hj.injective hst)
  have hmiss (t : unitInterval) (ht : t ≠ 0) : f t ∉ Z := by
    have htpos : 0 < (t : ℝ) := unitInterval.pos_iff_ne_zero.mpr ht
    have hnorm : ‖(t : ℝ) • z‖ < R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
      calc
        (t : ℝ) * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg _)
        _ < R := by simpa only [one_mul, Metric.mem_ball, dist_zero_right] using hz.2
    intro hmem
    have hd := hdir ((t : ℝ) • z) (smul_ne_zero htpos.ne' hz0)
      ⟨hmem, hRV (by simpa only [Metric.mem_ball, dist_zero_right] using hnorm)⟩
    rw [direction_pos_smul htpos] at hd
    exact hzF hd
  have hlast : f 1 ∈ U := by simpa [f] using hz.1
  have hpre : IsPreconnected (f '' Set.Ioi (0 : unitInterval)) :=
    isPreconnected_Ioi.image f f.continuous.continuousOn
  have hsub : f '' Set.Ioi (0 : unitInterval) ⊆ Zᶜ := by
    rintro y ⟨t, ht, rfl⟩
    exact hmiss t (ne_of_gt ht)
  have hcontains : f 1 ∈ f '' Set.Ioi (0 : unitInterval) := ⟨1, by norm_num, rfl⟩
  have hinside := hpre.subset_connectedComponentIn hcontains hsub
  rw [hcomponent (f 1) hlast] at hinside
  refine ⟨f, hinj, by simpa [f] using hj0, ?_⟩
  intro t ht
  exact hinside ⟨t, unitInterval.pos_iff_ne_zero.mpr ht, rfl⟩

/-- Join two endpoint access intervals through the open region. The
last-intersection construction keeps the resulting interval injective. -/
theorem join_access_through_region {U : Set Space} (hU : IsOpen U) (hc : IsConnected U)
    (x y : Space) (hxy : x ≠ y) (hx : x ∉ U) (_hy : y ∉ U)
    (l r : C(unitInterval, Space)) (hl : Function.Injective l) (hr : Function.Injective r)
    (hl0 : l 0 = x) (hr0 : r 0 = y)
    (hlin : ∀ t, t ≠ 0 → l t ∈ U) (hrin : ∀ t, t ≠ 0 → r t ∈ U) :
    ∃ f : C(unitInterval, Space), Function.Injective f ∧ f 0 = x ∧ f 1 = y ∧
      ∀ t, t ≠ 0 → t ≠ 1 → f t ∈ U := by
  have hl1 := hlin 1 (by norm_num)
  have hr1 := hrin 1 (by norm_num)
  obtain ⟨f, hf, hf0, hf1, hfR⟩ :
      ∃ f : C(unitInterval, Space), Function.Injective f ∧ f 0 = x ∧ f 1 = y ∧
        Set.range f ⊆ Set.range l ∪ U ∪ Set.range r := by
    by_cases hends : l 1 = r 1
    · obtain ⟨f, hf, hf0, hf1, hfR⟩ := join_arcs hl (reverseArc_injective hr)
        (by simpa using hends) (by simpa [hl0, hr0] using hxy)
      refine ⟨f, hf, hf0.trans hl0, by simpa [hr0] using hf1, ?_⟩
      rw [reverseArc_range] at hfR
      exact hfR.trans (Set.union_subset_union Set.subset_union_left Set.Subset.rfl)
    · obtain ⟨c, hc', hc0, hc1, hcR⟩ := openArcwiseConnected_proved U hU hc
        (l 1) hl1 (r 1) hr1 hends
      have hne : l 0 ≠ c 1 := by
        rw [hl0, hc1]
        intro h
        exact hx (h.symm ▸ hr1)
      obtain ⟨b, hb, hb0, hb1, hbR⟩ := join_arcs hl hc' hc0.symm hne
      obtain ⟨f, hf, hf0, hf1, hfR⟩ := join_arcs hb (reverseArc_injective hr)
        (by simpa [hc1] using hb1) (by simpa [hb0, hl0, hr0] using hxy)
      refine ⟨f, hf, hf0.trans (hb0.trans hl0), by simpa [hr0] using hf1, ?_⟩
      rw [reverseArc_range] at hfR
      exact hfR.trans (Set.union_subset_union
        (hbR.trans (Set.union_subset_union Set.Subset.rfl hcR)) Set.Subset.rfl)
  refine ⟨f, hf, hf0, hf1, ?_⟩
  intro t ht0 ht1
  rcases hfR (Set.mem_range_self t) with (⟨s, hs⟩ | hU') | ⟨s, hs⟩
  · by_cases hs0 : s = 0
    · exact False.elim (ht0 (hf (hs.symm.trans (by rw [hs0, hl0, hf0]))))
    · exact hs ▸ hlin s hs0
  · exact hU'
  · by_cases hs0 : s = 0
    · exact False.elim (ht1 (hf (hs.symm.trans (by rw [hs0, hr0, hf1]))))
    · exact hs ▸ hrin s hs0

theorem arc_between_component_boundary_points {Z U : Set Space} (hPL : OctahedralPL Z)
    (hU : IsOpen U) (hc : IsConnected U)
    (hcomponent : ∀ z ∈ U, connectedComponentIn Zᶜ z = U)
    (x y : Space) (hxy : x ≠ y) (hx : x ∈ closure U) (hy : y ∈ closure U)
    (hxU : x ∉ U) (hyU : y ∉ U) :
    ∃ f : C(unitInterval, Space), Function.Injective f ∧ f 0 = x ∧ f 1 = y ∧
      ∀ t, t ≠ 0 → t ≠ 1 → f t ∈ U := by
  obtain ⟨l, hl, hl0, hlin⟩ := endpoint_access_in_component hPL hU hcomponent x hx
  obtain ⟨r, hr, hr0, hrin⟩ := endpoint_access_in_component hPL hU hcomponent y hy
  exact join_access_through_region hU hc x y hxy hxU hyU l r hl hr hl0 hr0 hlin hrin

end Topo.PLRegionArcAccess
