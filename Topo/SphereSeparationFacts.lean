import Topo.SphereEssential

/-! The separation witness really consists of complementary connected components. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere

theorem component_of_two_regions {F U V : Set Space} (hu : IsOpen U) (hv : IsOpen V)
    (hU : IsConnected U) (hd : Disjoint U V) (hcover : U ∪ V = F)
    {x : Space} (hx : x ∈ U) : connectedComponentIn F x = U := by
  have hUF : U ⊆ F := by rw [← hcover]; exact Set.subset_union_left
  have hFC : connectedComponentIn F x ⊆ U ∪ V := by
    rw [hcover]
    exact connectedComponentIn_subset F x
  apply Set.Subset.antisymm
  · rcases isPreconnected_connectedComponentIn.subset_or_subset hu hv hd hFC with h | h
    · exact h
    · exact False.elim (Set.disjoint_left.mp hd hx (h (mem_connectedComponentIn (hUF hx))))
  · exact hU.isPreconnected.subset_connectedComponentIn hx hUF

theorem DiscSeparation.component_U {Z : Set Space} (w : DiscSeparation Z)
    {x : Space} (hx : x ∈ w.U) : connectedComponentIn Zᶜ x = w.U :=
  component_of_two_regions w.open_U w.open_V w.connected_U w.disjoint w.complement hx

theorem DiscSeparation.component_V {Z : Set Space} (w : DiscSeparation Z)
    {x : Space} (hx : x ∈ w.V) : connectedComponentIn Zᶜ x = w.V :=
  component_of_two_regions w.open_V w.open_U w.connected_V w.disjoint.symm
    ((Set.union_comm w.V w.U).trans w.complement) hx

end Topo.MarkedSphere
