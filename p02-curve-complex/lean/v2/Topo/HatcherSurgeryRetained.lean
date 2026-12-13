import Topo.HatcherSurgeryCrossingBound
import Mathlib.Order.Interval.Set.Infinite

/-! The retained crossing set is finite and omits the cut point. In contrast,
the whole raw branch overlaps beta on an interval and is not transverse. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery
open ClassicalInputs JointMinimalPosition Topo.PLBigonSurgery

namespace CutData
variable {β : Arc} {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)

theorem raw_overlap_infinite :
    ((D.raw.carrier \ marks) ∩ β.interior).Infinite := by
  have hi : (w.param '' Set.Ioo (0 : unitInterval) D.time).Infinite :=
    (Set.Ioo_infinite D.time_pos).image w.injective.injOn
  apply hi.mono
  rintro x ⟨u, hu, rfl⟩
  have hm : w.param u ∉ marks := w.avoids u (ne_of_gt hu.1)
    (ne_of_lt (hu.2.trans D.time_lt_one))
  have hraw : w.param u ∈ D.raw.carrier := by
    rw [D.raw_carrier]
    obtain ⟨s, hs⟩ := affI_surj D.time_pos ⟨hu.1.le, hu.2.le⟩
    exact Or.inl ⟨s, by change w.param (affI 0 D.time s) = w.param u; rw [hs]⟩
  exact ⟨⟨hraw, hm⟩, w.image.subset (Set.mem_range_self u), hm⟩

theorem raw_not_finiteCrossings : ¬ FiniteCrossings D.raw.toArc β :=
  fun h ↦ D.raw_overlap_infinite h.1

def retained : Set Space :=
  ((Set.range D.back \ marks) ∩ β.interior) \ {w.param D.time}

theorem retained_subset : D.retained ⊆ a.toArc.interior ∩ β.interior := by
  rintro x ⟨⟨⟨⟨u, rfl⟩, hm⟩, hb⟩, _⟩
  exact ⟨⟨Set.mem_range_self (affI D.oldTime 0 u), hm⟩, hb⟩

theorem retained_omits : w.param D.time ∉ D.retained := fun h ↦ h.2 (Set.mem_singleton _)

theorem retained_finite (hf : FiniteCrossings a.toArc β) : D.retained.Finite :=
  hf.1.subset D.retained_subset

theorem retained_card_lt (hf : FiniteCrossings a.toArc β) :
    D.retained.ncard < crossingCount a.toArc β := by
  have hx : w.param D.time ∈ a.toArc.interior ∩ β.interior := by
    have hm := w.avoids D.time D.time_zero D.time_one
    exact ⟨⟨⟨D.oldTime, D.hit.symm⟩, hm⟩,
      w.image.subset (Set.mem_range_self _), hm⟩
  apply Set.ncard_lt_ncard _ hf.1
  exact Set.ssubset_iff_subset_ne.mpr ⟨D.retained_subset, fun he ↦
    D.retained_omits (he.symm ▸ hx)⟩

end CutData
end Topo.MarkedSphere.HatcherSurgery
