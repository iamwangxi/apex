import Topo.PLBigonSurgerySpectatorHalfCorner

noncomputable section
open Set Topology Real

namespace Topo.PLBigonSurgery.G2
open MarkedSphere ClassicalInputs

def realPosPt (s : unitInterval) : GenusTwo.Disk :=
  dpt ((pmR * (s : ℝ) : ℝ) : ℂ) (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg pmR_pos.le s.2.1)]
    nlinarith [s.2.2, pmR_pos, pmR_lt_one])

theorem realPosPt_norm (s : unitInterval) : ‖(realPosPt s).1‖ ≤ pmR := by
  change ‖((pmR * (s : ℝ) : ℝ) : ℂ)‖ ≤ pmR
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg pmR_pos.le s.2.1)]
  nlinarith [s.2.2, pmR_pos]

def realPosArc (F : C(GenusTwo.Disk, Space)) : C(unitInterval, Space) :=
  ⟨fun s ↦ F (realPosPt s), F.continuous.comp (by
    apply Continuous.subtype_mk
    exact Complex.continuous_ofReal.comp (by fun_prop))⟩

theorem realPosArc_zero (F : C(GenusTwo.Disk, Space)) : realPosArc F 0 = F ⟨0, by simp⟩ := by
  change F (realPosPt 0) = _
  congr 1
  apply Subtype.ext
  simp [realPosPt, dpt]

theorem realPosArc_one (F : C(GenusTwo.Disk, Space)) : realPosArc F 1 = realSegArc F 1 := by
  change F (realPosPt 1) = F (realSegPt 1)
  congr 1
  apply Subtype.ext
  change ((pmR * ((1 : unitInterval) : ℝ) : ℝ) : ℂ) = (realSegPt 1).1
  rw [realSegPt_val]
  simp only [Set.Icc.coe_one]
  congr 1
  ring

theorem realPosArc_injective {F : C(GenusTwo.Disk, Space)} (hF : Function.Injective F) :
    Function.Injective (realPosArc F) := by
  intro s t h
  have he := congrArg (fun z : GenusTwo.Disk ↦ z.1.re) (hF h)
  change pmR * (s : ℝ) = pmR * (t : ℝ) at he
  exact Subtype.ext (mul_left_cancel₀ pmR_pos.ne' he)

theorem realPosArc_mem_left {a b : Arc} {W : EmptyBigon a b}
    {F : C(GenusTwo.Disk, Space)} (hF : CornerChart W F) (s : unitInterval) :
    realPosArc F s ∈ Set.range W.left := by
  apply ((hF.struct (realPosPt s) ((realPosPt_norm s).trans_lt pmR_lt_one)).2.1).mpr
  exact ⟨Complex.ofReal_im _, mul_nonneg pmR_pos.le s.2.1⟩

theorem realSeg_inter_left {a b : Arc} {W : EmptyBigon a b}
    {F : C(GenusTwo.Disk, Space)} (hF : CornerChart W F) :
    Set.range (realSegArc F) ∩ Set.range W.left = Set.range (realPosArc F) := by
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hxL⟩
    rw [realSegArc_range] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have hn : ‖z.1‖ < 1 := hz.2.trans_lt pmR_lt_one
    have hre := ((hF.struct z hn).2.1).mp hxL
    have hle : z.1.re ≤ pmR := (Complex.re_le_norm _).trans hz.2
    refine ⟨⟨z.1.re / pmR, div_nonneg hre.2 pmR_pos.le,
      (div_le_one pmR_pos).mpr hle⟩, ?_⟩
    change F (realPosPt _) = F z
    congr 1
    apply Subtype.ext
    apply Complex.ext
    · change pmR * (z.1.re / pmR) = z.1.re
      field_simp [pmR_pos.ne']
    · exact hz.1.symm
  · rintro x ⟨s, rfl⟩
    refine ⟨?_, realPosArc_mem_left hF s⟩
    rw [realSegArc_range]
    exact ⟨realPosPt s, ⟨Complex.ofReal_im _, realPosPt_norm s⟩, rfl⟩

theorem left_positive_subarc {a b : Arc} {W : EmptyBigon a b}
    {F : C(GenusTwo.Disk, Space)} (hF : CornerChart W F)
    (hF0 : F ⟨0, by simp⟩ = W.left 0) (hqF : W.left 1 ∉ Set.range F) :
    ∃ r : unitInterval, 0 < r ∧ r < 1 ∧ W.left r = realSegArc F 1 ∧
      Set.range (realPosArc F) = W.left '' Set.Icc 0 r := by
  obtain ⟨x, y, hxy, hr, he, -⟩ := subarc_endpoints W.left_embedding
    (realPosArc_injective hF.inj)
    (fun _ ⟨s, hs⟩ ↦ hs ▸ realPosArc_mem_left hF s)
  have h0 : realPosArc F 0 = W.left 0 := (realPosArc_zero F).trans hF0
  rcases he with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hx0 : x = 0 := W.left_embedding (hx.trans h0)
    have hy1 : y ≠ 1 := by
      intro h
      apply hqF
      rw [← h, hy]
      exact ⟨realPosPt 1, rfl⟩
    refine ⟨y, hx0 ▸ hxy, lt_of_le_of_ne unitInterval.le_one' hy1, ?_, ?_⟩
    · exact hy.trans (realPosArc_one F)
    · rwa [hx0] at hr
  · have hy0 : y = 0 := W.left_embedding (hy.trans h0)
    have hlt : x < 0 := hy0 ▸ hxy
    exact False.elim ((not_lt.mpr unitInterval.nonneg') hlt)

theorem half_source_arc (hJ : JordanSchoenflies) {a b : Arc} (hab : FiniteCrossings a b)
    (W : EmptyBigon a b) {F : C(GenusTwo.Disk, Space)} {E : Set Space}
    (hF : CornerChart W F) (hF0 : F ⟨0, by simp⟩ = W.left 0)
    (hqF : W.left 1 ∉ Set.range F) (hE : E = W.carrier ∪ closure (F '' pacRegion)) :
    ∃ src : C(unitInterval, Space), Function.Injective src ∧
      Set.range src = a.1 ∩ E ∧ src 0 = realSegArc F 0 ∧ src 1 = W.left 1 := by
  obtain ⟨r, hr0, hr1, hrr, hPos⟩ := left_positive_subarc hF hF0 hqF
  let f := realSegArc F
  let g : C(unitInterval, Space) :=
    ⟨fun u ↦ W.left (affI r 1 u), W.left.continuous.comp (affI_continuous r 1)⟩
  have hg0 : g 0 = f 1 := by change W.left (affI r 1 0) = _; rw [affI_zero]; exact hrr
  have hg1 : g 1 = W.left 1 := by change W.left (affI r 1 1) = _; rw [affI_one]
  have hfg : Set.range f ∩ Set.range g = {f 1} := by
    apply Set.Subset.antisymm
    · rintro x ⟨hxF, ⟨u, rfl⟩⟩
      have hx : g u ∈ Set.range f ∩ Set.range W.left := ⟨hxF, ⟨affI r 1 u, rfl⟩⟩
      rw [realSeg_inter_left hF, hPos] at hx
      obtain ⟨v, hv, hve⟩ := hx
      have hvu : v = affI r 1 u := W.left_embedding hve
      have hru : r ≤ affI r 1 u := (affI_mem_Icc hr1.le u).1
      have heu : affI r 1 u = r := le_antisymm (hvu ▸ hv.2) hru
      change W.left (affI r 1 u) = f 1
      rw [heu]; exact hrr
    · rintro x (rfl : x = f 1)
      exact ⟨⟨1, rfl⟩, ⟨0, hg0⟩⟩
  have hgi : Function.Injective g := by
    intro u v huv
    exact affI_injective hr1 (W.left_embedding huv)
  obtain ⟨src, hi, h0, h1, hsrc⟩ := concat_arc (f := f) (g := g)
    (realSegArc_injective hF.inj) hgi hg0.symm hfg
  have hunion : Set.range f ∪ Set.range g = Set.range f ∪ Set.range W.left := by
    apply Set.Subset.antisymm
    · rintro x (hx | ⟨u, rfl⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨affI r 1 u, rfl⟩
    · rintro x (hx | ⟨t, rfl⟩)
      · exact Or.inl hx
      · rcases le_total t r with ht | ht
        · left
          have hx : W.left t ∈ Set.range (realPosArc F) := by
            rw [hPos]; exact ⟨t, ⟨unitInterval.nonneg', ht⟩, rfl⟩
          exact (realSeg_inter_left hF ▸ hx).1
        · obtain ⟨u, hu⟩ := affI_surj hr1 ⟨ht, unitInterval.le_one'⟩
          exact Or.inr ⟨u, congrArg W.left hu⟩
  refine ⟨src, hi, ?_, h0, h1.trans hg1⟩
  rw [hsrc, hunion, hE, Set.inter_union_distrib_left, a_inter_carrier hJ hab W,
    a_inter_pac hF.inj hF.a_axis, ← realSegArc_range]
  exact Set.union_comm _ _

theorem source_closure_legs {a : Arc} {E : Set Space} {src : C(unitInterval, Space)}
    (hi : Function.Injective src) (hr : Set.range src = a.1 ∩ E) :
    closure (a.1 \ E) ∩ E ⊆ {src 0, src 1} := by
  rintro x ⟨hxcl, hxE⟩
  have hxa : x ∈ a.1 := closure_minimal Set.sdiff_subset (arc_isClosed a) hxcl
  obtain ⟨t, rfl⟩ := hr.symm ▸ (show x ∈ a.1 ∩ E from ⟨hxa, hxE⟩)
  by_cases ht0 : t = 0
  · exact Or.inl (congrArg src ht0)
  by_cases ht1 : t = 1
  · exact Or.inr (congrArg src ht1)
  obtain ⟨N, hN, htN, hNa⟩ := local_arc_nbhd a hi
    (fun x hx ↦ (hr ▸ hx).1)
    (lt_of_le_of_ne unitInterval.nonneg' (Ne.symm ht0))
    (lt_of_le_of_ne unitInterval.le_one' ht1)
  exact False.elim (not_mem_closure_of_safe
    ⟨N, hN, htN, fun y hy ↦ (hr ▸ hNa ⟨hy.2, hy.1⟩).2⟩ hxcl)

end Topo.PLBigonSurgery.G2
