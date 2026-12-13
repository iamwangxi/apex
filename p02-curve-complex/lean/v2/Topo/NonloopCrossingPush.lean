import Topo.SurgerySpecifications
import Topo.ArcSurgeryNonloopWindows
import Topo.ArcSurgeryNonloopControl

/-! Non-loop boundary-subarc control. The geometric statements below keep
the original proper parameterization and its individually fixed end labels. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.SurgerySpecifications
open ClassicalInputs Topo.PLBigonSurgery JointMinimalPosition HatcherSurgery

/-- Adaptive avoidance with a proper homotopy, localizing all beta crossings
to an arbitrary open neighborhood of the actual retained physical points. -/
theorem exists_proper_retained_guard (hJ : JordanSchoenflies) {β : Arc}
    {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)
    (hf : FiniteCrossings a.toArc β) (hne : D.raw.first ≠ D.raw.last)
    {E : Set Space} (P : DiskPatch E) (hfront : D.raw.carrier ⊆ frontier E)
    (hfree : Disjoint a.toArc.interior (interior E))
    {S : Set Space} (hS : IsClosed S) (hmS : marks ⊆ S)
    (hrawS : Disjoint (D.raw.carrier \ marks) S)
    {U : Set Space} (hU : IsOpen U) (hcover : D.retained ⊆ U) :
    ∃ b : ProperArc, Nonempty (ProperHomotopy D.raw b) ∧
      b.toArc.interior ⊆ interior E ∧ Disjoint b.toArc.interior S ∧
      b.toArc.interior ∩ β.interior ⊆ U := by
  let S' := S ∪ (closure (β.interior ∩ interior E) ∩ Uᶜ)
  have hS' : IsClosed S' := hS.union (isClosed_closure.inter hU.isClosed_compl)
  have hmS' : marks ⊆ S' := hmS.trans Set.subset_union_left
  have hrawS' : Disjoint (D.raw.carrier \ marks) S' := by
    apply Set.disjoint_left.mpr
    intro x hx hxS
    rcases hxS with hxS | ⟨hxc, hxn⟩
    · exact Set.disjoint_left.mp hrawS hx hxS
    · exact hxn (hcover (HatcherSurgery.Nonloop.residual_supported_retained
        hJ D hf hne P hfront hfree ⟨hx, hxc⟩))
  obtain ⟨b, hH, hbi, hbS⟩ := exists_adaptive_boundary_push P D.raw hfront hS' hmS' hrawS'
  refine ⟨b, hH, hbi, hbS.mono_right Set.subset_union_left, ?_⟩
  rintro x ⟨hxb, hxβ⟩
  by_contra hxU
  exact Set.disjoint_left.mp hbS hxb (Or.inr ⟨subset_closure ⟨hxβ, hbi hxb⟩, hxU⟩)

/-- The full frozen certificate when the actual retained set is empty. -/
theorem nonloop_push_of_retained_empty (hJ : JordanSchoenflies) {β : Arc}
    {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)
    (hf : FiniteCrossings a.toArc β) (hne : D.raw.first ≠ D.raw.last)
    {E : Set Space} (P : DiskPatch E) (hfront : D.raw.carrier ⊆ frontier E)
    (hfree : Disjoint a.toArc.interior (interior E))
    {S : Set Space} (hS : IsClosed S) (hmS : marks ⊆ S)
    (hrawS : Disjoint (D.raw.carrier \ marks) S) (hempty : D.retained = ∅) :
    Nonempty (PushData D E S) := by
  obtain ⟨b, ⟨H⟩, hbi, hbS, hcross⟩ := exists_proper_retained_guard hJ D hf hne P hfront
    hfree hS hmS hrawS isOpen_empty (by rw [hempty])
  have hd : Disjoint b.toArc.interior β.interior := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Set.notMem_empty x (hcross ⟨hx, hy⟩)
  let e : {x : Space // x ∈ b.toArc.interior ∩ β.interior} ↪
      {x : Space // x ∈ D.retained (β := β)} := {
    toFun x := False.elim (Set.disjoint_left.mp hd x.2.1 x.2.2)
    inj' := fun x _ _ ↦ False.elim (Set.disjoint_left.mp hd x.2.1 x.2.2) }
  exact ⟨⟨b, H, hbi, hbS, FiniteSurgeryChain.FiniteCrossings.of_disjoint hd, e⟩⟩

/-- The existing global normalization now applies under boundary inclusion. -/
theorem exists_nonloop_retained_normalization (hJ : JordanSchoenflies)
    (hS : ProperDiskArcSchoenflies) (hA : DiskAlexander) {β : Arc}
    {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)
    (hf : FiniteCrossings a.toArc β) (hne : D.raw.first ≠ D.raw.last)
    {E : Set Space} (P : DiskPatch E) (hfront : D.raw.carrier ⊆ frontier E) :
    ∃ W : HalfWindow.DisjointFiberWindows P β D.retained ({w.param D.time}ᶜ),
    ∃ K : AmbientIsotopy marks, ∃ τ : D.retained → unitInterval,
      (∀ i, 0 < τ i ∧ (τ i = mid ∨ τ i = 1)) ∧
      (∀ t y, y ∉ ⋃ i : D.retained, (W.window i).disk → K.slice t y = y) ∧
      (∀ t y, y ∈ frontier E → K.slice t y = y) ∧
      ∀ i : D.retained, let V := W.window i
        let j := fun z : ClosedDisc ↦ (V.patch.chart z).1
        j '' (V.beta.param '' Set.Icc (0 : unitInterval) (τ i)) ⊆
          K.slice 1 '' (j '' Set.range V.fiber.param) ∧
        (K.slice 1 '' (j '' Set.range V.fiber.param)) ∩ (β.1 ∩ V.disk) =
          j '' (V.beta.param '' Set.Icc (0 : unitInterval) (τ i)) := by
  obtain ⟨W⟩ := HatcherSurgery.Nonloop.exists_cut_avoiding_retained_windows hJ D hf hne P hfront
  obtain ⟨K, τ, hτ, hsupport, hboundary, hlocal⟩ := W.normalization hS hA
  exact ⟨W, K, τ, hτ, hsupport, hboundary, hlocal⟩

/-- The frozen non-loop work specification, from the existing Jordan and
the two frozen PLBigonSurgery disk inputs. -/
theorem nonloopcrossingpush_proved (hJ : JordanSchoenflies)
    (hPS : ProperDiskArcSchoenflies) (hA : DiskAlexander) : NonloopCrossingPush := by
  intro β w a D hf _he hne E P hfront hfree S hS hmS hrawS
  obtain ⟨W, N, hN⟩ := HatcherSurgery.Nonloop.exists_relative_disjoint_retained_windows hJ D hf hne
    P hfront isOpen_univ (Set.subset_univ _)
  obtain ⟨K, τ, hτ, _, hboundary, _, hE, hprefix⟩ :=
    HatcherSurgery.Nonloop.normalization_preserving_windows W hPS hA
  let h := isotopySlice K 1
  let βn := β.map h.symm
  have hfixraw : ∀ x ∈ D.raw.carrier, h.1 x = x :=
    fun x hx ↦ hboundary 1 x (hfront hx)
  have hpreE : h.1 ⁻¹' E = E := Set.ext (hE 1)
  have hpreI : h.1 ⁻¹' interior E = interior E := by
    rw [h.1.preimage_interior, hpreE]
  have hI : ∀ x, h.1 x ∈ interior E ↔ x ∈ interior E := Set.ext_iff.mp hpreI
  have hlocalex : ∀ i : D.retained, ∃ U : Set Space, IsOpen U ∧ i.1 ∈ U ∧
      (βn.1 ∩ interior E) ∩ U =
        (Set.range (HalfWindow.radialFiber P (W.window i).angle) ∩ interior E) ∩ U := by
    intro i
    exact HatcherSurgery.Nonloop.normalized_beta_fiber_neighborhood (W.window i) (N i)
      (hN i).1 (hN i).2.1 (hN i).2.2.2.1 h
      (hfixraw i.1 (D.back_subset_raw i.2.1.1.1)) (hE 1) (τ i) (hτ i).1 (hprefix i).1
  choose U hU hxU hlocal using hlocalex
  let V : Set Space := ⋃ i : D.retained, U i
  have hV : IsOpen V := isOpen_iUnion hU
  have hretV : D.retained ⊆ V := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  let S₀ := h.1 ⁻¹' S
  let R := h.1 ⁻¹' closure (β.interior ∩ interior E)
  let S' := S₀ ∪ (R ∩ Vᶜ)
  have hS' : IsClosed S' := (hS.preimage h.1.continuous).union
    ((isClosed_closure.preimage h.1.continuous).inter hV.isClosed_compl)
  have hmS' : marks ⊆ S' := by
    rintro x ⟨i, rfl⟩
    left
    change h.1 (mark i) ∈ S
    rw [h.2 i]
    exact hmS (Set.mem_range_self i)
  have hrawS' : Disjoint (D.raw.carrier \ marks) S' := by
    apply Set.disjoint_left.mpr
    intro x hx hxS
    rcases hxS with hxS | ⟨hxR, hxn⟩
    · have hxS₀ : x ∈ S := by
        change h.1 x ∈ S at hxS
        rwa [hfixraw x hx.1] at hxS
      exact Set.disjoint_left.mp hrawS hx hxS₀
    · have hxcl : x ∈ closure (β.interior ∩ interior E) := by
        change h.1 x ∈ closure (β.interior ∩ interior E) at hxR
        rwa [hfixraw x hx.1] at hxR
      exact hxn (hretV (HatcherSurgery.Nonloop.residual_supported_retained hJ D hf hne P hfront hfree
        ⟨hx, hxcl⟩))
  obtain ⟨b, ⟨H⟩, hbi, hbS, δ, hδ0, hδh, hδpos, hparam⟩ :=
    HatcherSurgery.Nonloop.exists_adaptive_radial_push P D.raw hfront hS' hmS' hrawS'
  have hcover : b.toArc.interior ∩ βn.interior ⊆ V := by
    rintro x ⟨hxb, hxβ⟩
    by_contra hn
    have hxβ₀ : h.1 x ∈ β.interior := by
      rw [← β.map_interior h.symm] at hxβ
      obtain ⟨y, hy, hyx⟩ := hxβ
      have he : h.1 x = y := by rw [← hyx]; exact h.1.apply_symm_apply y
      exact he ▸ hy
    have hxR : x ∈ R := subset_closure ⟨hxβ₀, (hI x).mpr (hbi hxb)⟩
    exact Set.disjoint_left.mp hbS hxb (Or.inr ⟨hxR, hn⟩)
  let := (D.retained_finite (β := β) hf).to_subtype
  obtain ⟨hbf, ⟨e⟩⟩ := HatcherSurgery.Nonloop.radial_graph_control P
    (HatcherSurgery.Nonloop.boundaryAngles P D.raw hfront)
    (HatcherSurgery.Nonloop.boundaryAngles_injective P D.raw hne hfront) δ hδ0 hδh hδpos
    b βn hparam hbi U hU (fun i ↦ (W.window i).angle) hlocal hcover
  let c := b.map h
  have hcArc : c.toArc = b.toArc.map h := by
    apply Subtype.ext
    exact b.map_carrier h
  have hβmap : βn.map h = β := by
    apply Subtype.ext
    change h.1 '' (h.1.symm '' β.1) = β.1
    rw [Set.image_image]
    apply Set.Subset.antisymm
    · rintro x ⟨y, hy, rfl⟩
      simpa only [Homeomorph.apply_symm_apply] using hy
    · intro x hx
      exact ⟨x, hx, h.1.apply_symm_apply x⟩
  have hcf : FiniteCrossings c.toArc β := by
    have hh := hbf.map h
    rwa [← hcArc, hβmap] at hh
  have hci : c.toArc.interior ⊆ interior E := by
    rw [hcArc, ← b.toArc.map_interior h]
    rintro x ⟨y, hy, rfl⟩
    exact (hI y).mpr (hbi hy)
  have hcS : Disjoint c.toArc.interior S := by
    apply Set.disjoint_left.mpr
    intro x hx hxS
    rw [hcArc, ← b.toArc.map_interior h] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    exact Set.disjoint_left.mp hbS hy (Or.inl (by
      change h.1 y ∈ S
      exact hyx.symm ▸ hxS))
  let pull : {x : Space // x ∈ c.toArc.interior ∩ β.interior} ↪
      {x : Space // x ∈ b.toArc.interior ∩ βn.interior} := {
    toFun x := ⟨h.1.symm x.1, by
      constructor
      · have hx : x.1 ∈ h.1 '' b.toArc.interior := by
          simpa only [hcArc, ← b.toArc.map_interior h] using x.2.1
        obtain ⟨y, hy, hyx⟩ := hx
        simpa only [← hyx, Homeomorph.symm_apply_apply] using hy
      · rw [← β.map_interior h.symm]
        exact Set.mem_image_of_mem h.1.symm x.2.2⟩
    inj' := by
      intro x y he
      exact Subtype.ext (h.1.symm.injective (congrArg Subtype.val he)) }
  let Hc : ProperHomotopy D.raw c := {
    first_eq := H.first_eq
    last_eq := H.last_eq
    map := ⟨fun st ↦ h.1 (H.map st), h.1.continuous.comp H.map.continuous⟩
    source s := by
      change h.1 (H.map (s, 0)) = D.raw.param s
      rw [H.source]
      exact hfixraw _ (Set.mem_range_self s)
    target s := congrArg h.1 (H.target s)
    start t := by
      change h.1 (H.map (0, t)) = mark D.raw.first
      rw [H.start, h.2]
    finish t := by
      change h.1 (H.map (1, t)) = mark D.raw.last
      rw [H.finish, h.2]
    avoids s t hs0 hs1 hm := H.avoids s t hs0 hs1 ((h.mem_marks _).mp hm) }
  exact ⟨⟨c, Hc, hci, hcS, hcf, pull.trans e⟩⟩

end Topo.MarkedSphere.SurgerySpecifications
