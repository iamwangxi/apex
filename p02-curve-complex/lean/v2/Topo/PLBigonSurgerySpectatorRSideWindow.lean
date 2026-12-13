import Topo.PLBigonSurgerySpectatorExitsId

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery.G2
open MarkedSphere ClassicalInputs

theorem rsideArc_for_window (hJ : JordanSchoenflies) {a b : Arc}
    (hab : FiniteCrossings a b) (W : EmptyBigon a b)
    {Fp Fq : C(GenusTwo.Disk, Space)} {E : Set Space}
    (hFp : CornerChart W Fp) (hFq : CornerChart W Fq)
    (hdisj : Disjoint (Set.range Fp) (Set.range Fq))
    (hE : E = W.carrier ∪ closure (Fp '' pacRegion) ∪ closure (Fq '' pacRegion))
    {A : Set Space} (w : IntervalWitness A) {t0 t1 : unitInterval} (ht01 : t0 < t1)
    (hZE : a.1 ∩ E = w.param '' Set.Icc t0 t1)
    (hf0 : w.param t0 ∈ frontier E) (hf1 : w.param t1 ∈ frontier E)
    {T : Set Space} (hRT : Set.range W.right ⊆ T)
    (hpT : Set.range Fp ⊆ T) (hqT : Set.range Fq ⊆ T) :
    RSideArc E b T (w.param t0) (w.param t1) := by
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


end Topo.PLBigonSurgery.G2
