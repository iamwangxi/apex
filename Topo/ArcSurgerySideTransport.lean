import Topo.ArcSurgerySideSharedWindow

/-! Supported motion of a physical band preserves its entire raw base,
its exact raw contact, and its old obstacle avoidance. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.Transport
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery

variable {β : Arc} {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)

def motion (h : Space ≃ₜ Space) : C(Space, Space) := ⟨h, h.continuous⟩

def band {s t : unitInterval} (B : PositiveBands.Data D s t)
    (h : Space ≃ₜ Space) (hfix : ∀ x ∈ D.raw.carrier ∪ a.toArc.interior, h x = x) :
    PositiveBands.Data D s t where
  map := (motion h).comp B.map
  injective := h.injective.comp B.injective
  base := by
    intro u
    change h (B.map (u, 0)) = _
    rw [B.base]
    exact hfix _ (Or.inl (Set.mem_range_self _))
  raw_exact := by
    apply Set.Subset.antisymm
    · rintro y ⟨hyR, p, hp⟩
      have hyfix := hfix y (Or.inl hyR)
      have hpy : B.map p = y := h.injective (hp.trans hyfix.symm)
      exact B.raw_exact ▸ ⟨hyR, p, hpy⟩
    · intro y hy
      have hh : y ∈ D.raw.carrier ∩ Set.range B.map := B.raw_exact.symm ▸ hy
      obtain ⟨p, hp⟩ := hh.2
      refine ⟨hh.1, p, ?_⟩
      change h (B.map p) = y
      rw [hp]
      exact hfix y (Or.inl hh.1)
  raw_bottom := by
    rintro y ⟨hyR, p, hp⟩
    have hyfix := hfix y (Or.inl hyR)
    have hpy : B.map p = y := h.injective (hp.trans hyfix.symm)
    obtain ⟨q, hq, hqy⟩ := B.raw_bottom ⟨hyR, p, hpy⟩
    refine ⟨q, hq, ?_⟩
    change h (B.map q) = y
    rw [hqy]
    exact hyfix
  old_off_bottom := by
    apply Set.disjoint_left.mpr
    rintro y hyA ⟨p, hp, hpy⟩
    have hyfix := hfix y (Or.inr hyA)
    have he : B.map p = y := h.injective (hpy.trans hyfix.symm)
    exact Set.disjoint_left.mp B.old_off_bottom hyA ⟨p, hp, he⟩

theorem band_fiber {s t : unitInterval} (B : PositiveBands.Data D s t)
    (h : Space ≃ₜ Space) (hfix : ∀ x ∈ D.raw.carrier ∪ a.toArc.interior, h x = x)
    (c u : unitInterval) :
    RectSeam.fiber (band D B h hfix).map c u = h (RectSeam.fiber B.map c u) := rfl

end Topo.MarkedSphere.ArcSurgeryTaskSide.Transport
