import Topo.PLBigonSurgeryComplementary

/-!
# One gluing step along a boundary arc

If `K` is a disk patch whose boundary circle is `ℓ ∪ o`, and `ℓ` is an arc of the boundary of another
disk patch `D1` with `D1 ∩ K = range ℓ`, then `D1 ∪ K` is a disk patch.  The complementary arc of
`ℓ` in `∂D1` is produced automatically.
-/

noncomputable section
open Set Topology Real

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

theorem glue_step (hJ : JordanSchoenflies) {D1 K : Set Space} (P1 : DiskPatch D1)
    (P2 : DiskPatch K) {ℓ o : C(unitInterval, Space)} (hℓ : Function.Injective ℓ)
    (ho : Function.Injective o) (h0 : ℓ 0 = o 0) (h1 : ℓ 1 = o 1)
    (hℓo : Set.range ℓ ∩ Set.range o = {ℓ 0, ℓ 1})
    (hK : frontier K = Set.range ℓ ∪ Set.range o) (hsub : Set.range ℓ ⊆ frontier D1)
    (hD : D1 ∩ K = Set.range ℓ) :
    ∃ μ : C(unitInterval, Space), Function.Injective μ ∧ μ 0 = ℓ 0 ∧ μ 1 = ℓ 1 ∧
      Set.range ℓ ∩ Set.range μ = {ℓ 0, ℓ 1} ∧ frontier D1 = Set.range ℓ ∪ Set.range μ ∧
      Nonempty (DiskPatch (D1 ∪ K)) ∧ frontier (D1 ∪ K) = Set.range μ ∪ Set.range o ∧
      interior (D1 ∪ K) = interior D1 ∪ interior K ∪ (Set.range ℓ \ {ℓ 0, ℓ 1}) := by
  obtain ⟨μ, hμ, hμ0, hμ1, hℓμ, hF1⟩ := exists_complementary_arc P1 hℓ hsub
  have hμo : Set.range μ ∩ Set.range o = {ℓ 0, ℓ 1} := by
    apply Set.Subset.antisymm
    · rintro x ⟨hxμ, hxo⟩
      have hxD1 : x ∈ D1 := P1.closed.frontier_subset (by rw [hF1]; exact Or.inr hxμ)
      have hxK : x ∈ K := P2.closed.frontier_subset (by rw [hK]; exact Or.inr hxo)
      have hxℓ : x ∈ Set.range ℓ := hD ▸ ⟨hxD1, hxK⟩
      rw [← hℓμ]
      exact ⟨hxℓ, hxμ⟩
    · rintro x (rfl | rfl)
      · exact ⟨⟨0, hμ0⟩, ⟨0, h0.symm⟩⟩
      · exact ⟨⟨1, hμ1⟩, ⟨1, h1.symm⟩⟩
  obtain ⟨hP, hfr, hint⟩ := glue_diskPatch hJ P1 P2 hℓ hμ ho (hμ0.symm) h0 (hμ1.symm) h1 hℓμ hℓo
    hμo hF1 hK hD
  exact ⟨μ, hμ, hμ0, hμ1, hℓμ, hF1, hP, hfr, hint⟩

end Topo.PLBigonSurgery
