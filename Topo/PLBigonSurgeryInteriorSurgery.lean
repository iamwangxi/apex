import Topo.PLBigonSurgeryRSideArcCore

/-!
# Controlled surgery for an ordinary interior bigon

The only inputs are the three classical disk theorems frozen in `ClassicalSurgeryInputs`.
The boundary arc datum and the thin disk are now derived, rather than supplied as assumptions.
-/

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

theorem rsideArcDatum (hJ : JordanSchoenflies) : RSideArcDatum := by
  intro a b hab W _ Fp Fq E hFp hFq hdisj hE w t0 t1 ht01 hZE hf0 hf1 T _ hRT hpT hqT
  have hEint := corner_data_interior hJ W hFp hFq hdisj hE
  obtain ⟨θ, hθi, hθE, hθ0, hθ1, hθT, hθB⟩ :=
    rside_arc_core hJ W hFp hFq hdisj hE hRT hpT hqT
  have hpb := realSegArc_zero_not_mem_b hFp
  have hqb := realSegArc_zero_not_mem_b hFq
  rcases exits_identified hJ hab W hFp hFq hdisj hE hEint w ht01 hZE hf0 hf1 with
    ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨θ, hθi, hθE, hθ0.trans h0.symm, hθ1.trans h1.symm, hθT, hθB,
      h0 ▸ hpb, h1 ▸ hqb⟩
  · let θ' : C(unitInterval, Space) :=
      ⟨fun t ↦ θ (unitInterval.symm t), θ.continuous.comp unitInterval.continuous_symm⟩
    have hsymmi : Function.Injective unitInterval.symm := by
      intro s t h
      simpa only [unitInterval.symm_symm] using congrArg unitInterval.symm h
    have hrange : Set.range θ' = Set.range θ := by
      apply Set.Subset.antisymm
      · rintro x ⟨t, rfl⟩; exact ⟨unitInterval.symm t, rfl⟩
      · rintro x ⟨t, rfl⟩
        exact ⟨unitInterval.symm t, congrArg θ (unitInterval.symm_symm t)⟩
    refine ⟨θ', hθi.comp hsymmi, ?_, ?_, ?_, ?_, ?_, h0 ▸ hqb, h1 ▸ hpb⟩
    · rw [hrange]; exact hθE
    · change θ (unitInterval.symm 0) = _
      rw [unitInterval.symm_zero]; exact hθ1.trans h0.symm
    · change θ (unitInterval.symm 1) = _
      rw [unitInterval.symm_one]; exact hθ0.trans h1.symm
    · rw [hrange]; exact hθT
    · rw [hrange]; exact hθB

theorem interiorThinDisk (hJ : JordanSchoenflies) : InteriorThinDisk :=
  interiorThinDisk_of_rsideArc hJ (rsideArcDatum hJ)

/-- Ordinary interior bigon surgery, with support and all crossing controls in the frozen goal. -/
theorem bigonSurgery_interior (h : ClassicalSurgeryInputs) : InteriorBigonSurgery :=
  bigonSurgery_interior_of_thinDisk h (interiorThinDisk h.jordan)

end Topo.PLBigonSurgery
