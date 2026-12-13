import Topo.ArcSurgerySideSelection

/-! A merged actual disk supplies a fresh band on the whole combined raw
interval. No glued-chart reparameterization is required. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.Reband
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery

variable {β : Arc} {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)

theorem of_disk (hne : D.raw.first ≠ D.raw.last) {s t : unitInterval} (hst : s < t)
    {E : Set Space} (P : DiskPatch E)
    (hraw : D.raw.carrier ∩ E = D.raw.param '' Set.Icc s t)
    (hfront : D.raw.param '' Set.Icc s t ⊆ frontier E)
    (hfree : Disjoint a.toArc.interior (interior E))
    {O : Set Space} (hO : IsOpen O) (hsource : D.raw.param '' Set.Icc s t ⊆ O) :
    ∃ B : PositiveBands.Data D s t, Set.range B.map ⊆ E ∩ O := by
  let ψ : C(unitInterval, Space) :=
    ⟨fun u ↦ D.raw.param (affI s t u), D.raw.param.continuous.comp (affI_continuous s t)⟩
  have hψ : Function.Injective ψ := (D.raw.segment hne).injective.comp (affI_injective hst)
  have hψimage : Set.range ψ = D.raw.param '' Set.Icc s t := by
    apply Set.Subset.antisymm
    · rintro y ⟨u, rfl⟩
      exact ⟨affI s t u, affI_mem_Icc hst.le u, rfl⟩
    · rintro y ⟨u, hu, rfl⟩
      obtain ⟨v, hv⟩ := affI_surj hst hu
      exact ⟨v, by change D.raw.param (affI s t v) = D.raw.param u; rw [hv]⟩
  have hψR : Set.range ψ ⊆ D.raw.carrier := by
    rintro y ⟨u, rfl⟩
    exact Set.mem_range_self (affI s t u)
  have hRaw : (D.raw.carrier ∩ E) ∩ O ⊆ frontier E := fun y hy ↦ hfront (hraw ▸ hy.1)
  obtain ⟨f, hfi, hbase, hFO, hR, hA, hrawF⟩ := Band.exists_free_band P hψ
    (hψimage ▸ hfront) hψR hO (hψimage ▸ hsource) hRaw
      (hfree.mono_right Set.inter_subset_left)
  rw [hψimage] at hrawF
  exact ⟨⟨f, hfi, hbase, hrawF, hR, hA⟩, hFO⟩

end Topo.MarkedSphere.ArcSurgeryTaskSide.Reband
