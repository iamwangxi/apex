import Topo.PLBigonSurgeryCollar2

/-!
# Closed connected subsets of an arc are subarcs

A closed connected subset of the image of an embedded interval is the image of a closed subinterval.
-/

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

theorem subarc_of_closed_connected {Z : Set Space} (w : SegmentWitness Z) {C : Set Space}
    (hC : IsClosed C) (hconn : IsConnected C) (hCZ : C ⊆ Z) :
    ∃ t0 t1 : unitInterval, t0 ≤ t1 ∧ C = w.param '' Set.Icc t0 t1 := by
  let f : C(unitInterval, Space) := ⟨w.param, w.continuous⟩
  have hemb : Topology.IsClosedEmbedding f := w.continuous.isClosedEmbedding w.injective
  let S : Set unitInterval := f ⁻¹' C
  have hSc : IsClosed S := hC.preimage f.continuous
  have hSimg : f '' S = C := by
    rw [Set.image_preimage_eq_inter_range]
    apply Set.inter_eq_left.mpr
    intro x hx
    rw [← w.image] at hCZ
    exact hCZ hx
  have hSpre : IsPreconnected S := by
    apply hemb.isInducing.isPreconnected_image.mp
    rw [hSimg]
    exact hconn.isPreconnected
  obtain ⟨x, hx⟩ := hconn.nonempty
  have hxS : ∃ t, t ∈ S := by
    have : x ∈ f '' S := by rw [hSimg]; exact hx
    obtain ⟨t, ht, _⟩ := this
    exact ⟨t, ht⟩
  have hSne : S.Nonempty := hxS
  have hScomp : IsCompact S := hSc.isCompact
  have hord : S.OrdConnected := isPreconnected_iff_ordConnected.mp hSpre
  have hmin : sInf S ∈ S := hScomp.sInf_mem hSne
  have hmax : sSup S ∈ S := hScomp.sSup_mem hSne
  have hS : S = Set.Icc (sInf S) (sSup S) := by
    apply Set.Subset.antisymm
    · intro t ht
      exact ⟨csInf_le hScomp.bddBelow ht, le_csSup hScomp.bddAbove ht⟩
    · exact hord.out hmin hmax
  obtain ⟨t0, ht0⟩ : ∃ t0, t0 = sInf S := ⟨_, rfl⟩
  obtain ⟨t1, ht1⟩ : ∃ t1, t1 = sSup S := ⟨_, rfl⟩
  rw [← ht0, ← ht1] at hS
  have hle : t0 ≤ t1 := by
    rw [ht0, ht1]
    exact le_trans (csInf_le hScomp.bddBelow hmax) le_rfl
  refine ⟨t0, t1, hle, ?_⟩
  calc C = f '' S := hSimg.symm
    _ = f '' Set.Icc t0 t1 := by rw [hS]
    _ = w.param '' Set.Icc t0 t1 := rfl

end Topo.PLBigonSurgery
