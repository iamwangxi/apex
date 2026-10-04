import Topo.HatcherSurgeryLoopPush
import Topo.PLBigonSurgeryLocalArc

/-! Every retained crossing has an actual transverse chart for the raw
branch: locally the branch is literally the old half-arc. This does not
assert finite transverse crossings for the whole overlapping raw branch. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery
open ClassicalInputs JointMinimalPosition Topo.PLBigonSurgery

namespace CutData
variable {β : Arc} {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)

theorem back_subset_old : Set.range D.back ⊆ a.carrier := by
  rintro x ⟨s, rfl⟩
  exact Set.mem_range_self (affI D.oldTime 0 s)

theorem back_subset_raw : Set.range D.back ⊆ D.raw.carrier := by
  rw [D.raw_carrier]
  exact Set.subset_union_right

theorem retained_local_eq {x : Space} (hx : x ∈ D.retained) :
    ∃ O : Set Space, IsOpen O ∧ x ∈ O ∧
      D.raw.carrier ∩ O = a.carrier ∩ O := by
  obtain ⟨⟨⟨⟨t, ht⟩, hxm⟩, _⟩, hxcut⟩ := hx
  have ht0 : t ≠ 0 := by
    intro he
    have h0 : D.back 0 = w.param D.time := by
      change a.param (affI D.oldTime 0 0) = _
      rw [affI_zero, ← D.hit]
    exact hxcut (Set.mem_singleton_iff.mpr (ht.symm.trans (he ▸ h0)))
  have ht1 : t ≠ 1 := by
    intro he
    exact hxm (by rw [← ht, he, D.back_finish]; exact Set.mem_range_self _)
  have htp : 0 < t := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
  have htl : t < 1 := lt_of_le_of_ne t.2.2 ht1
  obtain ⟨N0, hN0, hx0, hsub0⟩ := local_arc_nbhd a.toArc D.back_injective
    D.back_subset_old htp htl
  obtain ⟨N1, hN1, hx1, hsub1⟩ := local_arc_nbhd D.raw.toArc D.back_injective
    D.back_subset_raw htp htl
  refine ⟨N0 ∩ N1, hN0.inter hN1, ht ▸ ⟨hx0, hx1⟩, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hyN⟩
    exact ⟨D.back_subset_old (hsub1 ⟨hy, hyN.2⟩), hyN⟩
  · rintro ⟨hy, hyN⟩
    exact ⟨D.back_subset_raw (hsub0 ⟨hy, hyN.1⟩), hyN⟩

theorem retained_crosses (hf : FiniteCrossings a.toArc β) {x : Space}
    (hx : x ∈ D.retained) : CrossesAt D.raw.toArc β x := by
  obtain ⟨O, hO, hxO, he⟩ := D.retained_local_eq hx
  exact crossesAt_of_eqOn_open (hf.2 x (D.retained_subset hx)) hO hxO he

theorem retained_corner (hf : FiniteCrossings a.toArc β) {x : Space}
    (hx : x ∈ D.retained) {O : Set Space} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ C : C(GenusTwo.Disk, Space), Function.Injective C ∧
      C ⟨0, by simp⟩ = x ∧ Set.range C ⊆ O ∧ Disjoint (Set.range C) marks ∧
      (∀ z, C z ∈ D.raw.carrier ↔ z.1.im = 0) ∧
      (∀ z, C z ∈ β.1 ↔ z.1.re = 0) :=
  exists_corner_disc (D.retained_crosses hf hx) hO hxO

end CutData
end Topo.MarkedSphere.HatcherSurgery
