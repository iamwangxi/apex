import Topo.PLBigonSurgeryArcInCircle

/-!
# Region recognition with a one-sided frontier condition

For an open connected set `U` that avoids an explicit Jordan curve `Z` and whose closure lies in
`U ∪ Z`, `U` is one Jordan side of `Z`.  Only one inclusion of the frontier needs to be computed.
-/

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

theorem diskPatch_of_region' (hJ : JordanSchoenflies) {f g : C(unitInterval, Space)}
    (hf : Function.Injective f) (hg : Function.Injective g) (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (hm : Set.range f ∩ Set.range g = {f 0, f 1}) {U : Set Space} (hU : IsOpen U)
    (hc : IsConnected U) (hdis : Disjoint U (Set.range f ∪ Set.range g))
    (hcl : closure U ⊆ U ∪ (Set.range f ∪ Set.range g)) :
    Nonempty (DiskPatch (closure U)) ∧ interior (closure U) = U ∧
      frontier (closure U) = Set.range f ∪ Set.range g := by
  obtain ⟨J⟩ := twoArcs_jordanSides hJ hf hg h0 h1 hm
  have hUZ : U ⊆ (Set.range f ∪ Set.range g)ᶜ := fun x hx hxZ ↦
    Set.disjoint_left.mp hdis hx hxZ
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
      intro hcl'
      rcases hcl hcl' with h | h
      · exact hyU h
      · exact J.side_subset_complement b hy h
  have hd : Disjoint U (closure U)ᶜ :=
    Set.disjoint_left.mpr (fun _ hu hc ↦ hc (subset_closure hu))
  rcases (J.connected_side b).isPreconnected.subset_or_subset hU
    isClosed_closure.isOpen_compl hd hcover with h | h
  · have hUeq : U = J.side b := Set.Subset.antisymm hsub h
    subst hUeq
    exact ⟨⟨J.diskPatch b⟩, J.interior_closure_side b, J.frontier_closure_side b⟩
  · exact False.elim (h hxb (subset_closure hx))

end Topo.PLBigonSurgery
