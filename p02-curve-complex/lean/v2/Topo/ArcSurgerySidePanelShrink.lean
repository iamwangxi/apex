import Topo.ArcSurgerySideSeams

/-! Shrink a complete already-exhibited raw panel, preserving its exact
raw intersection and all return-edge exclusions. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.PanelShrink
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery

variable {β : Arc} {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)

theorem shrink (hJ : JordanSchoenflies) (hne : D.raw.first ≠ D.raw.last)
    {s t : unitInterval} (hst : s < t) (P : Panels.Panel D s t)
    {O : Set Space} (hO : IsOpen O) (hsource : D.raw.param '' Set.Icc s t ⊆ O) :
    ∃ Q : Panels.Panel D s t, Q.disk ⊆ P.disk ∧ Q.disk ⊆ O := by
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
  have hψ0 : ψ 0 = D.raw.param s := by change D.raw.param (affI s t 0) = _; rw [affI_zero]
  have hψ1 : ψ 1 = D.raw.param t := by change D.raw.param (affI s t 1) = _; rw [affI_one]
  have hψfront : Set.range ψ ⊆ frontier P.disk := by
    rw [hψimage, P.frontier]
    exact Set.subset_union_left
  obtain ⟨K, PK, μ, hKP, hKO, hKI, hψK, _, hμ, hμ0, hμ1, hmeet, hfront, hμi⟩ :=
    BoundaryStrip.exists_panel hJ P.patch hψ hψfront hO (hψimage ▸ hsource)
  rw [hψimage, hψ0, hψ1] at hmeet
  rw [hψ0, hψ1] at hμi
  rw [hψimage] at hfront
  have hrawK : D.raw.carrier ∩ K = D.raw.param '' Set.Icc s t := by
    apply Set.Subset.antisymm
    · rintro y ⟨hyr, hyK⟩
      exact P.raw_meet ▸ ⟨hyr, hKP hyK⟩
    · intro y hy
      have hyψ : y ∈ Set.range ψ := hψimage.symm ▸ hy
      obtain ⟨u, _, hu⟩ := hy
      exact ⟨⟨u, hu⟩, PK.closed.frontier_subset (hψK hyψ)⟩
  have hedgeRaw : Disjoint (Set.range μ \ {D.raw.param s, D.raw.param t}) D.raw.carrier := by
    apply Set.disjoint_left.mpr
    rintro y ⟨hyμ, hn⟩ hyr
    have hyK : y ∈ K := PK.closed.frontier_subset (by rw [hfront]; exact Or.inr hyμ)
    exact hn (hmeet ▸ ⟨hrawK ▸ ⟨hyr, hyK⟩, hyμ⟩)
  let Q : Panels.Panel D s t := {
    disk := K
    patch := PK
    edge := μ
    edge_injective := hμ
    start := hμ0.trans hψ0
    finish := hμ1.trans hψ1
    raw_meet := hrawK
    frontier := hfront
    meet := hmeet
    free := P.free.mono_right hKI
    edge_raw_free := hedgeRaw
    edge_old_free := P.free.symm.mono_left hμi }
  exact ⟨Q, hKP, hKO⟩

end Topo.MarkedSphere.ArcSurgeryTaskSide.PanelShrink
