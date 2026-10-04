import Topo.ArcSurgeryBoundaryArcTools
import Topo.JointMinimalPositionProperArcs

/-! Completion of a finite octahedral PL interval by an actual returning
embedded interval. Endpoint access uses a direction outside a finite set;
the middle interval is constructed in the connected complement. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryBoundaryPLCompletion
open ClassicalInputs Topo.OpenEdgeFlatness Topo.BranchRadialNormalizationPLRoute ArcSurgeryBoundaryArcTools

theorem slope_ne_zero (r : ℝ) : (⟨1, r⟩ : ℂ) ≠ 0 := by
  intro h
  have h' := congrArg Complex.re h
  simp at h'

theorem direction_slope_injective :
    Function.Injective (fun r : ℝ ↦ direction (⟨1, r⟩ : ℂ)) := by
  intro r s h
  have hre : ‖(⟨1, r⟩ : ℂ)‖⁻¹ = ‖(⟨1, s⟩ : ℂ)‖⁻¹ := by
    simpa [direction] using congrArg Complex.re h
  have him : ‖(⟨1, r⟩ : ℂ)‖⁻¹ * r = ‖(⟨1, s⟩ : ℂ)‖⁻¹ * s := by
    simpa [direction] using congrArg Complex.im h
  rw [← hre] at him
  exact mul_left_cancel₀ (inv_ne_zero (norm_ne_zero_iff.mpr (slope_ne_zero r))) him

theorem exists_direction_outside {F : Set ℂ} (hF : F.Finite) :
    ∃ u : ℂ, u ≠ 0 ∧ direction u ∉ F := by
  obtain ⟨v, ⟨r, rfl⟩, hv⟩ :=
    (Set.infinite_range_of_injective direction_slope_injective).exists_notMem_finite hF
  exact ⟨⟨1, r⟩, slope_ne_zero r, hv⟩

/-- Every point of a finite PL set has an actual access interval whose
positive parameters miss the set. No condition on marked endpoints is used. -/
theorem endpoint_access {Z : Set Space} (hPL : OctahedralPL Z) (x : Space) :
    ∃ f : C(unitInterval, Space), Function.Injective f ∧ f 0 = x ∧
      ∀ t, t ≠ 0 → f t ∉ Z := by
  obtain ⟨U, hU, hxU, F, hF, hdir⟩ := pl_directions_near Z hPL x
  obtain ⟨u, hu, huF⟩ := exists_direction_outside hF
  let j := centralChart x
  have hj := centralChart_openEmbedding x
  have hj0 : j 0 = x := centralChart_zero x
  have hpre : IsOpen (j ⁻¹' U) := hU.preimage hj.continuous
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hpre 0 (by simpa [hj0] using hxU)
  let ε := r / (2 * ‖u‖)
  have hε : 0 < ε := div_pos hr (mul_pos (by norm_num) (norm_pos_iff.mpr hu))
  have hεn : ε * ‖u‖ = r / 2 := by
    dsimp [ε]
    field_simp
  let f : C(unitInterval, Space) :=
    ⟨fun t ↦ j ((ε * (t : ℝ)) • u), hj.continuous.comp (by fun_prop)⟩
  refine ⟨f, ?_, by simpa [f] using hj0, ?_⟩
  · intro s t h
    have h1 := smul_left_injective ℝ hu (hj.injective h)
    exact Subtype.ext (mul_left_cancel₀ hε.ne' h1)
  · intro t ht hz
    have htpos : 0 < (t : ℝ) := unitInterval.pos_iff_ne_zero.mpr ht
    have hscale : 0 < ε * (t : ℝ) := mul_pos hε htpos
    have hn : ‖(ε * (t : ℝ)) • u‖ ≤ r / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hscale]
      calc
        ε * (t : ℝ) * ‖u‖ ≤ ε * 1 * ‖u‖ := by gcongr; exact t.2.2
        _ = r / 2 := by simpa using hεn
    have hmem : j ((ε * (t : ℝ)) • u) ∈ U :=
      hball (mem_ball_zero_iff.mpr (hn.trans_lt (by linarith)))
    have hne : (ε * (t : ℝ)) • u ≠ 0 := smul_ne_zero hscale.ne' hu
    have hd := hdir _ hne ⟨hz, hmem⟩
    rw [direction_pos_smul hscale] at hd
    exact huF hd

/-- The exhibited return interval meets the PL source exactly at its ends. -/
theorem exists_return_arc (hA : ArcNonseparation) {f : C(unitInterval, Space)}
    (hf : Function.Injective f) (hPL : OctahedralPL (Set.range f)) :
    ∃ g : C(unitInterval, Space), Function.Injective g ∧ f 0 = g 0 ∧ f 1 = g 1 ∧
      Set.range f ∩ Set.range g = {f 0, f 1} := by
  obtain ⟨l, hl, hl0, hlmiss⟩ := endpoint_access hPL (f 0)
  obtain ⟨r, hr, hr0, hrmiss⟩ := endpoint_access hPL (f 1)
  have h01 : f 0 ≠ f 1 := fun h ↦ zero_ne_one (congrArg Subtype.val (hf h))
  have hl1 : l 1 ∉ Set.range f := hlmiss 1 (by norm_num)
  have hr1 : r 1 ∉ Set.range f := hrmiss 1 (by norm_num)
  have hleft : Set.range f ∩ Set.range l ⊆ {f 0} := by
    rintro x ⟨hx, t, rfl⟩
    by_cases ht : t = 0
    · simpa [ht, hl0]
    · exact False.elim (hlmiss t ht hx)
  have hright : Set.range f ∩ Set.range r ⊆ {f 1} := by
    rintro x ⟨hx, t, rfl⟩
    by_cases ht : t = 0
    · simpa [ht, hr0]
    · exact False.elim (hrmiss t ht hx)
  have hclosed : IsClosed (Set.range f) := (f.continuous.isClosedEmbedding hf).isClosed_range
  obtain ⟨g, hg, hg0, hg1, hgR⟩ :
      ∃ g : C(unitInterval, Space), Function.Injective g ∧ g 0 = f 0 ∧ g 1 = f 1 ∧
        Set.range g ⊆ Set.range l ∪ (Set.range f)ᶜ ∪ Set.range r := by
    by_cases hends : l 1 = r 1
    · obtain ⟨g, hg, hg0, hg1, hgR⟩ := join_arcs hl (reverseArc_injective hr)
        (by simpa using hends) (by simpa [hl0, hr0] using h01)
      refine ⟨g, hg, hg0.trans hl0, (by simpa [hr0] using hg1), ?_⟩
      rw [reverseArc_range] at hgR
      exact hgR.trans (Set.union_subset_union Set.subset_union_left Set.Subset.rfl)
    · obtain ⟨c, hc, hc0, hc1, hcR⟩ := openArcwiseConnected_proved _ hclosed.isOpen_compl
        (hA f hf) (l 1) hl1 (r 1) hr1 hends
      have hne : l 0 ≠ c 1 := by
        rw [hl0, hc1]
        intro he
        exact hr1 (he ▸ Set.mem_range_self 0)
      obtain ⟨b, hb, hb0, hb1, hbR⟩ := join_arcs hl hc (hc0.symm) hne
      obtain ⟨g, hg, hg0, hg1, hgR⟩ := join_arcs hb (reverseArc_injective hr)
        (by simpa [hc1] using hb1) (by simpa [hb0, hl0, hr0] using h01)
      refine ⟨g, hg, hg0.trans (hb0.trans hl0), (by simpa [hr0] using hg1), ?_⟩
      rw [reverseArc_range] at hgR
      exact hgR.trans (Set.union_subset_union
        (hbR.trans (Set.union_subset_union Set.Subset.rfl hcR)) Set.Subset.rfl)
  refine ⟨g, hg, hg0.symm, hg1.symm, ?_⟩
  apply Set.Subset.antisymm
  · rintro x ⟨hxF, hxG⟩
    rcases hgR hxG with (hxL | hxC) | hxR
    · exact Or.inl (hleft ⟨hxF, hxL⟩)
    · exact False.elim (hxC hxF)
    · exact Or.inr (hright ⟨hxF, hxR⟩)
  · rintro x (rfl | rfl)
    · exact ⟨Set.mem_range_self 0, ⟨0, hg0⟩⟩
    · exact ⟨Set.mem_range_self 1, ⟨1, hg1⟩⟩

end Topo.MarkedSphere.ArcSurgeryBoundaryPLCompletion
