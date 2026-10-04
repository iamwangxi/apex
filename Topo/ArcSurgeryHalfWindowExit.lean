import Topo.ArcSurgeryHalfWindowPatch

/-! A genuine first exit supplies a proper prefix; later returns are allowed. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery.HalfWindow
open ClassicalInputs Topo.PLBigonSurgery

theorem first_exit {D : Set Space} (hD : IsClosed D) (g : C(unitInterval, Space))
    (h0 : g 0 ∈ frontier D) (h1 : g 1 ∉ D)
    (hentry : ∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε → g t ∈ interior D) :
    ∃ τ : unitInterval, 0 < τ ∧ g τ ∈ frontier D ∧
      (∀ t, 0 < t → t < τ → g t ∈ interior D) ∧
      (∀ t, t ≤ τ → g t ∈ D) := by
  obtain ⟨ε, hε, hin⟩ := hentry
  obtain ⟨δ, hδ0, hδε⟩ := exists_between hε
  let T := Set.Ici δ ∩ g ⁻¹' (interior D)ᶜ
  have hTc : IsClosed T := isClosed_Ici.inter (isClosed_compl_iff.mpr isOpen_interior |>.preimage g.continuous)
  have hTne : T.Nonempty := ⟨1, ⟨δ.2.2, fun h ↦ h1 (interior_subset h)⟩⟩
  let τ := sInf T
  have hτT : τ ∈ T := hTc.isCompact.sInf_mem hTne
  have hτ0 : 0 < τ := hδ0.trans_le hτT.1
  have hint : ∀ t, 0 < t → t < τ → g t ∈ interior D := by
    intro t ht0 htτ
    by_contra hn
    by_cases hδt : δ ≤ t
    · have htT : t ∈ T := ⟨hδt, hn⟩
      exact htτ.not_ge (csInf_le hTc.isCompact.bddBelow htT)
    · exact hn (hin t ht0 ((not_le.mp hδt).trans hδε))
  have hpre : Set.Ico (0 : unitInterval) τ ⊆ g ⁻¹' D := by
    intro t ht
    change g t ∈ D
    by_cases he : t = 0
    · exact he ▸ hD.frontier_subset h0
    · exact interior_subset (hint t (lt_of_le_of_ne ht.1 (Ne.symm he)) ht.2)
  have hτcl : τ ∈ closure (Set.Ico (0 : unitInterval) τ) := by
    rw [closure_Ico hτ0.ne]
    exact ⟨τ.2.1, le_rfl⟩
  have hτD : g τ ∈ D := closure_minimal hpre (hD.preimage g.continuous) hτcl
  refine ⟨τ, hτ0, hD.frontier_eq ▸ ⟨hτD, hτT.2⟩, hint, ?_⟩
  intro t ht
  by_cases he0 : t = 0
  · exact he0 ▸ hD.frontier_subset h0
  by_cases heτ : t = τ
  · exact heτ ▸ hτD
  exact interior_subset (hint t (lt_of_le_of_ne t.2.1 (Ne.symm he0)) (lt_of_le_of_ne ht heτ))

def prefixCurve (g : C(unitInterval, Space)) (τ : unitInterval) : C(unitInterval, Space) :=
  ⟨g ∘ affI 0 τ, g.continuous.comp (affI_continuous 0 τ)⟩

theorem prefixCurve_zero (g : C(unitInterval, Space)) (τ : unitInterval) :
    prefixCurve g τ 0 = g 0 := by
  change g (affI 0 τ 0) = _
  rw [affI_zero]

theorem prefixCurve_one (g : C(unitInterval, Space)) (τ : unitInterval) :
    prefixCurve g τ 1 = g τ := by
  change g (affI 0 τ 1) = _
  rw [affI_one]

theorem prefixCurve_range (g : C(unitInterval, Space)) {τ : unitInterval} (hτ : 0 < τ) :
    Set.range (prefixCurve g τ) = g '' Set.Icc (0 : unitInterval) τ := by
  apply Set.Subset.antisymm
  · rintro x ⟨s, rfl⟩
    exact ⟨affI 0 τ s, affI_mem_Icc hτ.le s, rfl⟩
  · rintro x ⟨s, hs, rfl⟩
    obtain ⟨t, ht⟩ := affI_surj hτ hs
    exact ⟨t, by change g (affI 0 τ t) = g s; rw [ht]⟩

theorem proper_prefix_of_entry {D : Set Space} (P : DiskPatch D)
    (g : C(unitInterval, Space)) (hgi : Function.Injective g)
    (h0 : g 0 ∈ frontier D) (h1 : g 1 ∉ D)
    (hentry : ∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε → g t ∈ interior D) :
    ∃ τ : unitInterval, 0 < τ ∧ ∃ e : ProperDiskArc,
      (P.chart (e.param 0)).1 = g 0 ∧ (P.chart (e.param 1)).1 = g τ ∧
      Subtype.val '' (P.chart '' Set.range e.param) = g '' Set.Icc (0 : unitInterval) τ := by
  obtain ⟨τ, hτ, hf, hi, hD⟩ := first_exit P.closed g h0 h1 hentry
  let k := prefixCurve g τ
  have hki : Function.Injective k := hgi.comp (affI_injective hτ)
  have hkD : Set.range k ⊆ D := by
    rintro x ⟨s, rfl⟩
    exact hD _ (affI_mem_Icc hτ.le s).2
  have hk0 : k 0 ∈ frontier D := prefixCurve_zero g τ ▸ h0
  have hk1 : k 1 ∈ frontier D := prefixCurve_one g τ ▸ hf
  have hkint : ∀ s, s ≠ 0 → s ≠ 1 → k s ∈ interior D := by
    intro s hs0 hs1
    have hb := affI_mem_Icc hτ.le s
    apply hi
    · exact lt_of_le_of_ne hb.1 (Ne.symm (fun he ↦ hs0
        (affI_injective hτ (he.trans (affI_zero 0 τ).symm))))
    · exact lt_of_le_of_ne hb.2 (fun he ↦ hs1
        (affI_injective hτ (he.trans (affI_one 0 τ).symm)))
  let e := Connection.properDiskArc_of_curve P k hki hkD hk0 hk1 hkint
  refine ⟨τ, hτ, e, ?_, ?_, ?_⟩
  · change (P.chart (P.chart.symm ⟨k 0, hkD (Set.mem_range_self 0)⟩)).1 = g 0
    rw [Homeomorph.apply_symm_apply]
    exact prefixCurve_zero g τ
  · change (P.chart (P.chart.symm ⟨k 1, hkD (Set.mem_range_self 1)⟩)).1 = g τ
    rw [Homeomorph.apply_symm_apply]
    exact prefixCurve_one g τ
  · exact (Connection.properDiskArc_of_curve_exact P k hki hkD hk0 hk1 hkint).trans
      (prefixCurve_range g hτ)

end Topo.MarkedSphere.HatcherSurgery.HalfWindow
