import Topo.MarkedSphere
import Mathlib.Topology.Separation.Connected

/-! Remark 2.2: finite setwise preservation forces pointwise preservation. -/

noncomputable section
open Set Topology

namespace Topo.AmbientIsotopy
universe u
variable {X : Type u} [TopologicalSpace X] [T1Space X] {B : Set X}

theorem fixed_of_setwise (hB : B.Finite) (h : unitInterval → X ≃ₜ X)
    (hc : Continuous (fun p : X × unitInterval ↦ h p.2 p.1))
    (h0 : ∀ x, h 0 x = x) (hB' : ∀ t, h t '' B = B) :
    ∀ t x, x ∈ B → h t x = x := by
  intro t x hx
  let f : unitInterval → X := fun s ↦ h s x
  have hf : Continuous f := hc.comp (continuous_const.prodMk continuous_id)
  have hr : (Set.range f).Finite := hB.subset (by
    rintro y ⟨s, rfl⟩
    rw [← hB' s]
    exact ⟨x, hx, rfl⟩)
  have hp : IsPreconnected (Set.range f) := isPreconnected_range hf
  by_contra hn
  have hnt : f 0 ≠ f t := by simpa [f, h0] using Ne.symm hn
  exact hr.not_infinite (hp.infinite_of_nontrivial
    ⟨f 0, ⟨0, rfl⟩, f t, ⟨t, rfl⟩, hnt⟩)

def ofSetwise (hB : B.Finite) (h : unitInterval → X ≃ₜ X)
    (hc : Continuous (fun p : X × unitInterval ↦ h p.2 p.1))
    (h0 : ∀ x, h 0 x = x) (hB' : ∀ t, h t '' B = B) : AmbientIsotopy B where
  slice := h
  continuous := hc
  at_zero := h0
  fixed := fixed_of_setwise hB h hc h0 hB'

end Topo.AmbientIsotopy
