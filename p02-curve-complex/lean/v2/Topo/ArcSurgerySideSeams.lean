import Topo.ArcSurgerySidePanels
import Topo.PLBigonSurgeryGlueStep

/-! Exact gluing preserves raw on the outer frontier and old avoidance.
The common transverse edge remains a physical proof obligation. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.Seams
open ClassicalInputs Topo.PLBigonSurgery

theorem glue_sides (hJ : JordanSchoenflies) {R A D₁ D₂ : Set Space}
    (P₁ : DiskPatch D₁) (P₂ : DiskPatch D₂) {ℓ o : C(unitInterval, Space)}
    (hℓ : Function.Injective ℓ) (ho : Function.Injective o)
    (h0 : ℓ 0 = o 0) (h1 : ℓ 1 = o 1)
    (hmeet : Set.range ℓ ∩ Set.range o = {ℓ 0, ℓ 1})
    (hfront₂ : frontier D₂ = Set.range ℓ ∪ Set.range o)
    (hseam₁ : Set.range ℓ ⊆ frontier D₁) (hD : D₁ ∩ D₂ = Set.range ℓ)
    (hR₁ : R ∩ D₁ ⊆ frontier D₁) (hR₂ : R ∩ D₂ ⊆ frontier D₂)
    (hRseam : R ∩ Set.range ℓ ⊆ {ℓ 0, ℓ 1})
    (hA₁ : Disjoint A (interior D₁)) (hA₂ : Disjoint A (interior D₂))
    (hAseam : Disjoint A (Set.range ℓ \ {ℓ 0, ℓ 1})) :
    Nonempty (DiskPatch (D₁ ∪ D₂)) ∧
      R ∩ (D₁ ∪ D₂) ⊆ frontier (D₁ ∪ D₂) ∧ Disjoint A (interior (D₁ ∪ D₂)) := by
  obtain ⟨_, _, _, _, _, _, hP, _, hint⟩ :=
    glue_step hJ P₁ P₂ hℓ ho h0 h1 hmeet hfront₂ hseam₁ hD
  obtain ⟨P⟩ := hP
  refine ⟨⟨P⟩, ?_, ?_⟩
  · rintro x ⟨hxR, hxD⟩
    rw [P.closed.frontier_eq]
    refine ⟨hxD, ?_⟩
    rw [hint]
    rintro ((hi₁ | hi₂) | hiseam)
    · exact (hR₁ ⟨hxR, interior_subset hi₁⟩).2 hi₁
    · exact (hR₂ ⟨hxR, interior_subset hi₂⟩).2 hi₂
    · exact hiseam.2 (hRseam ⟨hxR, hiseam.1⟩)
  · rw [hint]
    apply Set.disjoint_left.mpr
    rintro x hxA ((hi₁ | hi₂) | hiseam)
    · exact Set.disjoint_left.mp hA₁ hxA hi₁
    · exact Set.disjoint_left.mp hA₂ hxA hi₂
    · exact Set.disjoint_left.mp hAseam hxA hiseam

end Topo.MarkedSphere.ArcSurgeryTaskSide.Seams
