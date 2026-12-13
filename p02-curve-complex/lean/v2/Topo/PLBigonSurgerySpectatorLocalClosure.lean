import Topo.PLBigonSurgerySpectatorIntervals

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery.G2
open MarkedSphere ClassicalInputs

theorem closure_legs_local {Z A E V : Set Space} (hV : IsOpen V) (hEV : E ⊆ V)
    (hZA : Z ∩ V ⊆ A) : closure (Z \ E) ∩ E ⊆ closure (A \ E) ∩ E := by
  rintro x ⟨hxcl, hxE⟩
  refine ⟨mem_closure_iff.mpr ?_, hxE⟩
  intro O hO hxO
  obtain ⟨y, ⟨hyO, hyV⟩, hyZ, hyE⟩ :=
    mem_closure_iff.mp hxcl (O ∩ V) (hO.inter hV) ⟨hxO, hEV hxE⟩
  exact ⟨y, hyO, hZA ⟨hyZ, hyV⟩, hyE⟩

theorem inter_region_eq_of_window {Z A E V : Set Space} (hEV : E ⊆ V)
    (hZA : Z ∩ V ⊆ A) (hAZ : A ⊆ Z) : Z ∩ E = A ∩ E := by
  apply Set.Subset.antisymm
  · exact fun _ hx ↦ ⟨hZA ⟨hx.1, hEV hx.2⟩, hx.2⟩
  · exact fun _ hx ↦ ⟨hAZ hx.1, hx.2⟩

end Topo.PLBigonSurgery.G2
