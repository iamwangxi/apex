import Topo.PLBigonSurgerySpectatorUnmarkedThin

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery.G2
open MarkedSphere ClassicalInputs

theorem spectator_misses_closed_right {a b d : Arc} (W : EmptyBigon a b)
    (hq : W.left 1 ∉ marks) (hd : Disjoint d.interior b.interior) :
    Disjoint (Set.range W.right) d.1 := by
  apply Set.disjoint_left.mpr
  rintro x ⟨t, rfl⟩ hxd
  have hnotmark : W.right t ∉ marks := by
    by_cases ht0 : t = 0
    · simpa only [ht0, ← W.start] using W.crossing_corner.1.2
    by_cases ht1 : t = 1
    · simpa only [ht1, ← W.finish] using hq
    exact BigonTransport.right_interior_not_marked W t ht0 ht1
  exact Set.disjoint_left.mp hd ⟨hxd, hnotmark⟩
    ⟨W.right_on (Set.mem_range_self t), hnotmark⟩

/-- A uniform positive-width metric tube lies in the requested neighborhood
and avoids all spectators. A tube is not yet a one-sided embedded collar. -/
theorem right_clean_tube {E : Type} [Finite E] {a b : Arc} (W : EmptyBigon a b)
    (hq : W.left 1 ∉ marks) (c : E → Arc)
    (hc : ∀ e, Disjoint (c e).interior b.interior) {U : Set Space}
    (hU : IsOpen U) (hWU : W.carrier ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.cthickening δ (Set.range W.right) ⊆ U ∧
      ∀ e, Disjoint (Metric.cthickening δ (Set.range W.right)) (c e).1 := by
  let V : Set Space := U ∩ (⋃ e, (c e).1)ᶜ
  have hV : IsOpen V := hU.inter
    (isClosed_iUnion_of_finite (fun e ↦ BigonTransport.arc_isClosed (c e))).isOpen_compl
  have hRV : Set.range W.right ⊆ V := by
    intro x hx
    refine ⟨hWU (right_subset_carrier W hx), ?_⟩
    intro hxV
    obtain ⟨e, he⟩ := Set.mem_iUnion.mp hxV
    exact Set.disjoint_left.mp (spectator_misses_closed_right W hq (hc e)) hx he
  obtain ⟨δ, hδ, hsub⟩ :=
    (isCompact_range W.right.continuous).exists_cthickening_subset_open hV hRV
  refine ⟨δ, hδ, fun x hx ↦ (hsub hx).1, ?_⟩
  intro e
  exact Set.disjoint_left.mpr (fun x hx hc ↦ (hsub hx).2 (Set.mem_iUnion.mpr ⟨e, hc⟩))


def UnmarkedBigonSurgeryWithSpectators : Prop :=
  ∀ a b : Arc, FiniteCrossings a b → ∀ W : EmptyBigon a b, W.left 1 ∉ marks →
    ∀ (E : Type) [Fintype E] (c : E → Arc),
      (∀ e, Disjoint (c e).interior b.interior) →
      (∀ e f, e ≠ f → Disjoint (c e).interior (c f).interior) →
      (∀ e, FiniteCrossings a (c e)) →
      ∀ U : Set Space, IsOpen U → W.carrier ⊆ U →
        U ∩ marks ⊆ {W.left 0, W.left 1} →
        ∃ H : AmbientIsotopy marks,
          (∀ t x, x ∉ U → H.slice t x = x) ∧
          FiniteCrossings (a.map (isotopySlice H 1)) b ∧
          crossingCount (a.map (isotopySlice H 1)) b < crossingCount a b ∧
          ∀ e, FiniteCrossings (a.map (isotopySlice H 1)) (c e) ∧
            CrossingEmbeds (a.map (isotopySlice H 1)) a (c e)

theorem bigonSurgery_unmarked (h : ClassicalSurgeryInputs) :
    UnmarkedBigonSurgeryWithSpectators := by
  intro a b hab W hq E _ c hcb _ hac U hU hWU hm
  have hUm : Disjoint U marks := by
    apply Set.disjoint_left.mpr
    intro x hx hxm
    rcases hm ⟨hx, hxm⟩ with h0 | h1
    · exact W.crossing_corner.1.2 (h0 ▸ hxm)
    · exact hq (h1 ▸ hxm)
  obtain ⟨δ, hδ, _, hdisj⟩ := right_clean_tube W hq c hcb hU hWU
  obtain ⟨R⟩ := unmarkedThinDisk h.jordan a b hab W hq U hU hWU hUm
    (Metric.thickening δ (Set.range W.right))
    Metric.isOpen_thickening (Metric.self_subset_thickening hδ _)
  exact surgery_of_cleanDiskReplacement h.properArc h.alexander hab hac
    (R.toClean fun e ↦ (hdisj e).mono_left (Metric.thickening_subset_cthickening _ _))

end Topo.PLBigonSurgery.G2
