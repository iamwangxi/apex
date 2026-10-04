import Topo.ArcSurgerySideCornerAssembly

/-! Compact nonincident rectangle edges can be removed from an actual
endpoint neighborhood, leaving precisely the base and transverse normal. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.BoundaryIsolation
open ClassicalInputs Topo.PLBigonSurgery

def top (f : C(Rectangle, Space)) : C(unitInterval, Space) :=
  ⟨fun u ↦ f (u, 1), f.continuous.comp (continuous_id.prodMk continuous_const)⟩

theorem boundary_corners (p : Rectangle) :
    p ∈ Rect.boundary ↔ p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1 := by
  rw [Rect.boundary_eq]
  simp only [Set.mem_union, Rect.mem_lower, Rect.mem_upper]
  tauto

theorem endpoint_window (hJ : JordanSchoenflies) (f : C(Rectangle, Space))
    (hfi : Function.Injective f) (c : unitInterval) (hc : c = 0 ∨ c = 1) :
    ∃ U : Set Space, IsOpen U ∧ f (c, 0) ∈ U ∧
      ∀ y ∈ U, y ∈ frontier (Set.range f) ↔
        y ∈ f '' RectSeam.bottom ∪ Set.range (RectSeam.fiber f c) := by
  let e := unitInterval.symm c
  have hce : c ≠ e := by
    rcases hc with rfl | rfl <;> norm_num [e]
  let K : Set Space := Set.range (RectSeam.fiber f e) ∪ Set.range (top f)
  have hK : IsClosed K := (isCompact_range (RectSeam.fiber f e).continuous).isClosed.union
    (isCompact_range (top f).continuous).isClosed
  have hfoot : f (c, 0) ∉ K := by
    rintro (⟨u, hu⟩ | ⟨u, hu⟩)
    · have he : (e, u) = (c, 0) := hfi hu
      exact hce (congrArg (fun p : Rectangle ↦ p.1) he).symm
    · have he : ((u, 1) : Rectangle) = (c, 0) := hfi hu
      exact one_ne_zero (congrArg (fun p : Rectangle ↦ p.2) he)
  refine ⟨Kᶜ, hK.isOpen_compl, hfoot, ?_⟩
  intro y hy
  rw [(Rect.diskPatch_of_embedding hJ f hfi).2.2]
  constructor
  · rintro ⟨p, hp, hpy⟩
    have hpOther : p.1 ≠ e := by
      intro he
      apply hy
      left
      exact ⟨p.2, (congrArg f (show (e, p.2) = p from Prod.ext he.symm rfl)).trans hpy⟩
    have hpTop : p.2 ≠ 1 := by
      intro he
      apply hy
      right
      exact ⟨p.1, (congrArg f (show (p.1, 1) = p from Prod.ext rfl he.symm)).trans hpy⟩
    rcases (boundary_corners p).mp hp with hp0 | hp1 | hp0 | hp1
    · right
      have he : p.1 = c := by
        rcases hc with hc | hc
        · exact hp0.trans hc.symm
        · exact False.elim (hpOther (by simp [e, hc, hp0]))
      exact ⟨p.2, (congrArg f (show (c, p.2) = p from Prod.ext he.symm rfl)).trans hpy⟩
    · right
      have he : p.1 = c := by
        rcases hc with hc | hc
        · exact False.elim (hpOther (by simp [e, hc, hp1]))
        · exact hp1.trans hc.symm
      exact ⟨p.2, (congrArg f (show (c, p.2) = p from Prod.ext he.symm rfl)).trans hpy⟩
    · exact Or.inl ⟨p, ⟨Set.mem_univ _, hp0⟩, hpy⟩
    · exact False.elim (hpTop hp1)
  · rintro (⟨p, hp, hpy⟩ | ⟨u, huy⟩)
    · exact ⟨p, (boundary_corners p).mpr (Or.inr (Or.inr (Or.inl hp.2))), hpy⟩
    · refine ⟨(c, u), (boundary_corners (c, u)).mpr ?_, huy⟩
      rcases hc with hc | hc
      · exact Or.inl hc
      · exact Or.inr (Or.inl hc)

end Topo.MarkedSphere.ArcSurgeryTaskSide.BoundaryIsolation
