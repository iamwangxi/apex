import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Separation.Basic

/-! Removing finitely many points from an open connected set, under an
explicit local punctured-neighborhood hypothesis. -/

noncomputable section
open Set Topology

namespace Topo.FinitePunctures
variable {X : Type*} [TopologicalSpace X] [T1Space X] [LocallyConnectedSpace X]

def PuncturedNeighborhoods (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (p : X) (U : Set X), IsOpen U → p ∈ U →
    ∃ V : Set X, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ IsConnected (V \ {p})

theorem connected_sdiff_singleton (H : PuncturedNeighborhoods X)
    {U : Set X} (ho : IsOpen U) (hc : IsConnected U) (p : X) :
    IsConnected (U \ {p}) := by
  by_cases hp : p ∈ U
  · obtain ⟨V, hVo, hpV, hVU, hVc⟩ := H p U ho hp
    obtain ⟨q, hqV, hqp⟩ := hVc.nonempty
    let S := U \ {p}
    have hqS : q ∈ S := ⟨hVU hqV, hqp⟩
    let K := connectedComponentIn S q
    have hKS : K ⊆ S := connectedComponentIn_subset S q
    have hVK : V \ {p} ⊆ K :=
      hVc.isPreconnected.subset_connectedComponentIn ⟨hqV, hqp⟩
        (fun _ h ↦ ⟨hVU h.1, h.2⟩)
    have hKo : IsOpen K := (ho.sdiff isClosed_singleton).connectedComponentIn
    have hKclosed : IsClosed ((Subtype.val : S → X) ⁻¹' K) := by
      change IsClosed ((Subtype.val : S → X) ⁻¹' connectedComponentIn S q)
      rw [connectedComponentIn_eq_image hqS, Set.preimage_image_eq _ Subtype.val_injective]
      exact isClosed_connectedComponent
    obtain ⟨Z, hZ, hZeq⟩ := isClosed_induced_iff.mp hKclosed
    have hKeq : K = S ∩ Z := by
      ext x
      constructor
      · intro hx
        refine ⟨hKS hx, ?_⟩
        have he := Set.ext_iff.mp hZeq (⟨x, hKS hx⟩ : S)
        exact he.mpr hx
      · intro hx
        have he := Set.ext_iff.mp hZeq (⟨x, hx.1⟩ : S)
        exact he.mp hx.2
    have hTV : K ∪ {p} = K ∪ V := by
      ext x
      constructor
      · rintro (hx | hx)
        · exact Or.inl hx
        · exact Or.inr ((Set.mem_singleton_iff.mp hx).symm ▸ hpV)
      · rintro (hx | hx)
        · exact Or.inl hx
        · by_cases hxp : x = p
          · exact Or.inr hxp
          · exact Or.inl (hVK ⟨hx, hxp⟩)
    let T := (Subtype.val : U → X) ⁻¹' (K ∪ {p})
    have hTo : IsOpen T := by
      rw [show T = (Subtype.val : U → X) ⁻¹' (K ∪ V) from congrArg (_ ⁻¹' ·) hTV]
      exact (hKo.union hVo).preimage continuous_subtype_val
    have hTeq : T = (Subtype.val : U → X) ⁻¹' (Z ∪ {p}) := by
      ext x
      change (x.1 ∈ K ∨ x.1 = p) ↔ (x.1 ∈ Z ∨ x.1 = p)
      rw [hKeq]
      constructor
      · rintro (hx | hx)
        · exact Or.inl hx.2
        · exact Or.inr hx
      · rintro (hx | hx)
        · by_cases hxp : x.1 = p
          · exact Or.inr hxp
          · exact Or.inl ⟨⟨x.2, hxp⟩, hx⟩
        · exact Or.inr hx
    have hTc : IsClosed T := hTeq ▸ (hZ.union isClosed_singleton).preimage continuous_subtype_val
    letI : ConnectedSpace U := isConnected_iff_connectedSpace.mp hc
    have hTuniv : T = Set.univ := (show IsClopen T from ⟨hTc, hTo⟩).eq_univ
      ⟨⟨p, hp⟩, Or.inr rfl⟩
    have hSK : S ⊆ K := by
      intro x hx
      have hm : (⟨x, hx.1⟩ : U) ∈ T := hTuniv.symm ▸ Set.mem_univ _
      exact hm.resolve_right hx.2
    have hEq : S = K := Set.Subset.antisymm hSK hKS
    rw [show U \ {p} = S from rfl, hEq]
    exact isConnected_connectedComponentIn_iff.mpr hqS
  · have hEq : U \ {p} = U := by
      ext x
      simp only [Set.mem_diff, Set.mem_singleton_iff]
      exact ⟨And.left, fun hx ↦ ⟨hx, fun h ↦ hp (h ▸ hx)⟩⟩
    rwa [hEq]

theorem connected_sdiff_finset (H : PuncturedNeighborhoods X)
    {U : Set X} (ho : IsOpen U) (hc : IsConnected U) (s : Finset X) :
    IsConnected (U \ (s : Set X)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert p s hp ih =>
      rw [Finset.coe_insert, ← Set.union_singleton, ← Set.sdiff_sdiff]
      exact connected_sdiff_singleton H (ho.sdiff s.finite_toSet.isClosed) ih p

theorem connected_sdiff_finite (H : PuncturedNeighborhoods X)
    {U s : Set X} (ho : IsOpen U) (hc : IsConnected U) (hs : s.Finite) :
    IsConnected (U \ s) := by
  simpa only [hs.coe_toFinset] using connected_sdiff_finset H ho hc hs.toFinset

end Topo.FinitePunctures
