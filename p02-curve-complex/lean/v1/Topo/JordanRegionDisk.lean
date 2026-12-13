import Topo.TwoArcJordan

/-! Recognize an open connected region from its exhibited Jordan frontier.
In particular the CLOSED region, not merely the open region, is a disk. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.ClassicalInputs.JordanSides
open MarkedSphere RealRibbon
variable {Z : Set Space} (J : JordanSides Z)

theorem side_subset_complement (b : Bool) : J.side b ⊆ Zᶜ := by
  cases b
  · exact J.cover ▸ Set.subset_union_left
  · exact J.cover ▸ Set.subset_union_right

theorem side_disjoint_other (b : Bool) : Disjoint (J.side b) (J.side (!b)) := by
  cases b
  · exact J.disjoint
  · exact J.disjoint.symm

theorem interior_closure_side (b : Bool) : interior (closure (J.side b)) = J.side b := by
  apply Set.Subset.antisymm
  · intro x hx
    have hcl : x ∈ J.side b ∪ Z := by
      have h := interior_subset hx
      simpa only [closure_eq_self_union_frontier, J.boundary] using h
    rcases hcl with h | h
    · exact h
    · have hother : x ∈ closure (J.side (!b)) := by
        rw [← J.boundary (!b)] at h
        exact h.1
      obtain ⟨y, hy, hyo⟩ := mem_closure_iff.mp hother _ isOpen_interior hx
      have hdis : closure (J.side b) ⊆ (J.side (!b))ᶜ :=
        closure_minimal (J.side_disjoint_other b).subset_compl_right
          (J.open_side (!b)).isClosed_compl
      exact False.elim (hdis (interior_subset hy) hyo)
  · exact interior_maximal subset_closure (J.open_side b)

theorem frontier_closure_side (b : Bool) : frontier (closure (J.side b)) = Z := by
  rw [frontier, closure_closure, J.interior_closure_side]
  simpa only [frontier, (J.open_side b).interior_eq] using J.boundary b

def diskPatch (b : Bool) : DiskPatch (closure (J.side b)) where
  closed := isClosed_closure
  chart := J.closedSide b
  inside := (J.inside b).trans (J.interior_closure_side b).symm
  boundary := (J.circle b).trans (J.frontier_closure_side b).symm

theorem region_eq_side {U : Set Space} (hU : IsOpen U) (hc : IsConnected U)
    (hfront : frontier U = Z) : ∃ b, U = J.side b := by
  have hUZ : U ⊆ Zᶜ := by
    intro x hx hZ
    rw [← hfront] at hZ
    exact hZ.2 (hU.interior_eq.symm ▸ hx)
  obtain ⟨x, hx⟩ := hc.nonempty
  have hxcover : x ∈ J.side false ∪ J.side true := J.cover.symm ▸ hUZ hx
  obtain ⟨b, hxb⟩ : ∃ b, x ∈ J.side b := by
    rcases hxcover with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have hsub : U ⊆ J.side b := by
    have h := hc.isPreconnected.subset_connectedComponentIn hx hUZ
    rwa [J.component b hxb] at h
  have hcover : J.side b ⊆ U ∪ (closure U)ᶜ := by
    intro y hy
    by_cases hyU : y ∈ U
    · exact Or.inl hyU
    · right
      intro hcl
      have hfr : y ∈ frontier U := ⟨hcl, by simpa only [hU.interior_eq] using hyU⟩
      exact J.side_subset_complement b hy (hfront ▸ hfr)
  have hd : Disjoint U (closure U)ᶜ :=
    Set.disjoint_left.mpr (fun _ hu hc ↦ hc (subset_closure hu))
  rcases (J.connected_side b).isPreconnected.subset_or_subset hU
    isClosed_closure.isOpen_compl hd hcover with h | h
  · exact ⟨b, Set.Subset.antisymm hsub h⟩
  · exact False.elim (h hxb (subset_closure hx))

end Topo.ClassicalInputs.JordanSides

namespace Topo.RealRibbon
open MarkedSphere ClassicalInputs

structure JordanRegionWitness (U : Set Space) where
  circle : C(Circle, Space)
  injective : Function.Injective circle
  frontier_eq : Set.range circle = frontier U
  disk : DiskPatch (closure U)
  interior_eq : interior (closure U) = U

theorem JordanRegionWitness.open_region {U : Set Space} (W : JordanRegionWitness U) :
    IsOpen U := W.interior_eq ▸ isOpen_interior

theorem JordanRegionWitness.frontier_closed {U : Set Space} (W : JordanRegionWitness U) :
    frontier (closure U) = frontier U := by
  simp only [frontier, closure_closure, W.interior_eq, W.open_region.interior_eq]

theorem JordanRegionWitness.mark_once {U : Set Space} (W : JordanRegionWitness U)
    (v : Mark) (hv : mark v ∈ frontier U) : ∃! z : Circle, W.circle z = mark v := by
  rw [← W.frontier_eq] at hv
  obtain ⟨z, hz⟩ := hv
  exact ⟨z, hz, fun w hw ↦ W.injective (hw.trans hz.symm)⟩

theorem jordan_region_witness (c2 : JordanSchoenflies) {U : Set Space}
    (hU : IsOpen U) (hc : IsConnected U) (c : C(Circle, Space))
    (hi : Function.Injective c) (hr : Set.range c = frontier U) :
    Nonempty (JordanRegionWitness U) := by
  obtain ⟨J⟩ := c2 c hi
  obtain ⟨b, hb⟩ := J.region_eq_side hU hc hr.symm
  subst U
  exact ⟨⟨c, hi, hr, J.diskPatch b, J.interior_closure_side b⟩⟩

end Topo.RealRibbon
