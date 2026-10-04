import Topo.PLBigonSurgeryInteriorSurgery

/-! The unmarked, non-loop case does not need disjoint endpoint sets for spectators. -/

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

def NonloopInteriorSurgeryWithSpectators : Prop :=
  ∀ a b : Arc, FiniteCrossings a b → ∀ W : EmptyBigon a b, InteriorBigon W →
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

theorem nonloopInteriorSurgeryWithSpectators_of_classical (h : ClassicalSurgeryInputs) :
    NonloopInteriorSurgeryWithSpectators := by
  intro a b hab W hW E _ c hcb _ hac U hU hWU hm
  have hUm : Disjoint U marks := interiorBigon_neighborhood_unmarked W hW hm
  obtain ⟨δ, hδ, _, hdisj⟩ := right_clean_tube W hW c hcb hU hWU
  obtain ⟨R⟩ := interiorThinDisk h.jordan a b hab W hW U hU hWU hUm
    (Metric.thickening δ (Set.range W.right))
    Metric.isOpen_thickening (Metric.self_subset_thickening hδ _)
  exact surgery_of_cleanDiskReplacement h.properArc h.alexander hab hac
    (R.toClean fun e ↦ (hdisj e).mono_left (Metric.thickening_subset_cthickening _ _))

end Topo.PLBigonSurgery
