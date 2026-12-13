import Topo.PLBigonSurgeryArcGlue

/-!
# Gluing two disk patches along one common boundary arc

Plan step 2.  If `D1`, `D2` are closed disk patches whose boundary circles are `ℓ ∪ μ1` and `ℓ ∪ μ2`
(three embedded intervals with common endpoints, otherwise disjoint) and `D1 ∩ D2 = range ℓ`, then
`D1 ∪ D2` is a closed disk patch with boundary circle `μ1 ∪ μ2`, and its interior is
`int D1 ∪ int D2 ∪ (range ℓ minus the two endpoints)`.  Only the frozen Jordan--Schoenflies input
is used.
-/

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

theorem glue_diskPatch (hJ : JordanSchoenflies) {D1 D2 : Set Space} (P1 : DiskPatch D1)
    (P2 : DiskPatch D2) {ℓ μ1 μ2 : C(unitInterval, Space)}
    (hℓ : Function.Injective ℓ) (hμ1 : Function.Injective μ1) (hμ2 : Function.Injective μ2)
    (h01 : ℓ 0 = μ1 0) (h02 : ℓ 0 = μ2 0) (h11 : ℓ 1 = μ1 1) (h12 : ℓ 1 = μ2 1)
    (hℓμ1 : Set.range ℓ ∩ Set.range μ1 = {ℓ 0, ℓ 1})
    (hℓμ2 : Set.range ℓ ∩ Set.range μ2 = {ℓ 0, ℓ 1})
    (hμμ : Set.range μ1 ∩ Set.range μ2 = {ℓ 0, ℓ 1})
    (hF1 : frontier D1 = Set.range ℓ ∪ Set.range μ1)
    (hF2 : frontier D2 = Set.range ℓ ∪ Set.range μ2) (hD : D1 ∩ D2 = Set.range ℓ) :
    Nonempty (DiskPatch (D1 ∪ D2)) ∧
      frontier (D1 ∪ D2) = Set.range μ1 ∪ Set.range μ2 ∧
      interior (D1 ∪ D2) = interior D1 ∪ interior D2 ∪ (Set.range ℓ \ {ℓ 0, ℓ 1}) := by
  have hM1 : IsClosed (Set.range μ1) :=
    (μ1.continuous.isClosedEmbedding hμ1).isClosed_range
  have hM2 : IsClosed (Set.range μ2) :=
    (μ2.continuous.isClosedEmbedding hμ2).isClosed_range
  have e0μ1 : ℓ 0 ∈ Set.range μ1 := ⟨0, h01.symm⟩
  have e1μ1 : ℓ 1 ∈ Set.range μ1 := ⟨1, h11.symm⟩
  have e0μ2 : ℓ 0 ∈ Set.range μ2 := ⟨0, h02.symm⟩
  have e1μ2 : ℓ 1 ∈ Set.range μ2 := ⟨1, h12.symm⟩
  set Γ : Set Space := Set.range μ1 ∪ Set.range μ2 with hΓ
  set Λ' : Set Space := Set.range ℓ \ {ℓ 0, ℓ 1} with hΛ'
  have hΓc : IsClosed Γ := hM1.union hM2
  have hΛ1 : Set.range ℓ ⊆ frontier D1 := by
    rw [hF1]
    exact Set.subset_union_left
  have hΛ2 : Set.range ℓ ⊆ frontier D2 := by
    rw [hF2]
    exact Set.subset_union_left
  have hμ1fr : Set.range μ1 ⊆ frontier D1 := by
    rw [hF1]
    exact Set.subset_union_right
  have hμ2fr : Set.range μ2 ⊆ frontier D2 := by
    rw [hF2]
    exact Set.subset_union_right
  have hD1sub : D1 ⊆ D1 ∪ D2 := Set.subset_union_left
  have hD2sub : D2 ⊆ D1 ∪ D2 := Set.subset_union_right
  have hΛ'1 : ∀ x ∈ Λ', x ∉ Set.range μ1 ∧ x ∉ Set.range μ2 := by
    intro x hx
    refine ⟨fun h ↦ hx.2 ?_, fun h ↦ hx.2 ?_⟩
    · rw [← hℓμ1]
      exact ⟨hx.1, h⟩
    · rw [← hℓμ2]
      exact ⟨hx.1, h⟩
  -- Ω is the complement of Γ in D1 ∪ D2
  have hΩeq : interior D1 ∪ interior D2 ∪ Λ' = (D1 ∪ D2) \ Γ := by
    ext x
    constructor
    · rintro ((hx | hx) | hx)
      · refine ⟨Or.inl (interior_subset hx), ?_⟩
        rintro (h | h)
        · exact (P1.closed.frontier_eq ▸ hμ1fr h).2 hx
        · have hxD2 : x ∈ D2 := P2.closed.frontier_subset (hμ2fr h)
          have hxΛ : x ∈ Set.range ℓ := hD ▸ ⟨interior_subset hx, hxD2⟩
          exact (P1.closed.frontier_eq ▸ hΛ1 hxΛ).2 hx
      · refine ⟨Or.inr (interior_subset hx), ?_⟩
        rintro (h | h)
        · have hxD1 : x ∈ D1 := P1.closed.frontier_subset (hμ1fr h)
          have hxΛ : x ∈ Set.range ℓ := hD ▸ ⟨hxD1, interior_subset hx⟩
          exact (P2.closed.frontier_eq ▸ hΛ2 hxΛ).2 hx
        · exact (P2.closed.frontier_eq ▸ hμ2fr h).2 hx
      · refine ⟨Or.inl (P1.closed.frontier_subset (hΛ1 hx.1)), ?_⟩
        rintro (h | h)
        · exact (hΛ'1 x hx).1 h
        · exact (hΛ'1 x hx).2 h
    · rintro ⟨hxD, hxΓ⟩
      rcases hxD with hx | hx
      · by_cases hi : x ∈ interior D1
        · exact Or.inl (Or.inl hi)
        · right
          have hfr : x ∈ frontier D1 := by
            rw [P1.closed.frontier_eq]
            exact ⟨hx, hi⟩
          rw [hF1] at hfr
          rcases hfr with h | h
          · refine ⟨h, ?_⟩
            rintro (h' | h')
            · exact hxΓ (Or.inl (by rw [h']; exact e0μ1))
            · exact hxΓ (Or.inl (by rw [h']; exact e1μ1))
          · exact absurd (Or.inl h) hxΓ
      · by_cases hi : x ∈ interior D2
        · exact Or.inl (Or.inr hi)
        · right
          have hfr : x ∈ frontier D2 := by
            rw [P2.closed.frontier_eq]
            exact ⟨hx, hi⟩
          rw [hF2] at hfr
          rcases hfr with h | h
          · refine ⟨h, ?_⟩
            rintro (h' | h')
            · exact hxΓ (Or.inr (by rw [h']; exact e0μ2))
            · exact hxΓ (Or.inr (by rw [h']; exact e1μ2))
          · exact absurd (Or.inr h) hxΓ
  -- Ω is open
  have hΩopen : IsOpen (interior D1 ∪ interior D2 ∪ Λ') := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    rcases hx with (hx | hx) | hx
    · exact ⟨interior D1, fun y hy ↦ Or.inl (Or.inl hy), isOpen_interior, hx⟩
    · exact ⟨interior D2, fun y hy ↦ Or.inl (Or.inr hy), isOpen_interior, hx⟩
    · have hxint : x ∈ interior (D1 ∪ D2) :=
        mem_interior_union_of_common_arc hJ P1 P2 hF1 hF2 hD hM1 hM2 hx.1 (hΛ'1 x hx).1
          (hΛ'1 x hx).2
      refine ⟨interior (D1 ∪ D2) ∩ Γᶜ, ?_, isOpen_interior.inter hΓc.isOpen_compl,
        ⟨hxint, fun h ↦ ?_⟩⟩
      · intro y hy
        rw [hΩeq]
        exact ⟨interior_subset hy.1, hy.2⟩
      · rcases h with h | h
        · exact (hΛ'1 x hx).1 h
        · exact (hΛ'1 x hx).2 h
  -- Ω is connected
  have hmid : ℓ mid ∈ Λ' := by
    refine ⟨⟨mid, rfl⟩, ?_⟩
    rintro (h | h)
    · have := hℓ h
      have h2 := congrArg Subtype.val this
      norm_num [mid] at h2
    · have := hℓ h
      have h2 := congrArg Subtype.val this
      norm_num [mid] at h2
  have hD1reg : closure (interior D1) = D1 := diskPatch_regular P1
  have hD2reg : closure (interior D2) = D2 := diskPatch_regular P2
  have hΛ'D1 : Λ' ⊆ D1 := fun x hx ↦ P1.closed.frontier_subset (hΛ1 hx.1)
  have hΛ'D2 : Λ' ⊆ D2 := fun x hx ↦ P2.closed.frontier_subset (hΛ2 hx.1)
  have hApre : IsPreconnected (interior D1 ∪ Λ') :=
    (diskPatch_isConnected_interior P1).isPreconnected.subset_closure Set.subset_union_left
      (by
        rw [hD1reg]
        exact Set.union_subset interior_subset hΛ'D1)
  have hBpre : IsPreconnected (interior D2 ∪ Λ') :=
    (diskPatch_isConnected_interior P2).isPreconnected.subset_closure Set.subset_union_left
      (by
        rw [hD2reg]
        exact Set.union_subset interior_subset hΛ'D2)
  have hΩconn : IsConnected (interior D1 ∪ interior D2 ∪ Λ') := by
    have hunion : interior D1 ∪ interior D2 ∪ Λ' =
        (interior D1 ∪ Λ') ∪ (interior D2 ∪ Λ') := by
      ext x
      simp only [Set.mem_union]
      tauto
    rw [hunion]
    exact ⟨⟨ℓ mid, Or.inl (Or.inr hmid)⟩,
      hApre.union (ℓ mid) (Or.inr hmid) (Or.inr hmid) hBpre⟩
  -- the frontier of Ω is Γ
  have hΓsub : Γ ⊆ D1 ∪ D2 := by
    rintro x (h | h)
    · exact Or.inl (P1.closed.frontier_subset (hμ1fr h))
    · exact Or.inr (P2.closed.frontier_subset (hμ2fr h))
  have hclΩ : closure (interior D1 ∪ interior D2 ∪ Λ') = D1 ∪ D2 := by
    apply Set.Subset.antisymm
    · apply closure_minimal _ (P1.closed.union P2.closed)
      rw [hΩeq]
      exact Set.sdiff_subset
    · apply Set.union_subset
      · have h := closure_mono (show interior D1 ⊆ interior D1 ∪ interior D2 ∪ Λ' from
          fun y hy ↦ Or.inl (Or.inl hy))
        rwa [hD1reg] at h
      · have h := closure_mono (show interior D2 ⊆ interior D1 ∪ interior D2 ∪ Λ' from
          fun y hy ↦ Or.inl (Or.inr hy))
        rwa [hD2reg] at h
  have hfrΩ : frontier (interior D1 ∪ interior D2 ∪ Λ') = Γ := by
    rw [hΩopen.frontier_eq, hclΩ, hΩeq, Set.sdiff_sdiff_cancel_left hΓsub]
  -- the Jordan curve Γ
  have hμμ' : Set.range μ1 ∩ Set.range μ2 = {μ1 0, μ1 1} := by
    rw [hμμ, h01, h11]
  obtain ⟨J⟩ := twoArcs_jordanSides hJ hμ1 hμ2 (h01.symm.trans h02) (h11.symm.trans h12) hμμ'
  obtain ⟨b, hb⟩ := J.region_eq_side hΩopen hΩconn hfrΩ
  have hcl : closure (J.side b) = D1 ∪ D2 := by
    rw [← hb]
    exact hclΩ
  refine ⟨⟨hcl ▸ J.diskPatch b⟩, ?_, ?_⟩
  · have h := J.frontier_closure_side b
    rw [hcl] at h
    exact h
  · have h := J.interior_closure_side b
    rw [hcl] at h
    rw [h, ← hb]

/-- Region recognition: an open connected region whose frontier is an explicit Jordan curve made of
two embedded intervals has a closed disk patch as closure, with the expected interior and frontier.
This is the mechanism for building every explicit disk piece (corner three-quarter disks, strips). -/
theorem diskPatch_of_region (hJ : JordanSchoenflies) {f g : C(unitInterval, Space)}
    (hf : Function.Injective f) (hg : Function.Injective g) (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (hm : Set.range f ∩ Set.range g = {f 0, f 1}) {U : Set Space} (hU : IsOpen U)
    (hc : IsConnected U) (hfr : frontier U = Set.range f ∪ Set.range g) :
    Nonempty (DiskPatch (closure U)) ∧ interior (closure U) = U ∧
      frontier (closure U) = Set.range f ∪ Set.range g := by
  obtain ⟨J⟩ := twoArcs_jordanSides hJ hf hg h0 h1 hm
  obtain ⟨b, hb⟩ := J.region_eq_side hU hc hfr
  subst hb
  exact ⟨⟨J.diskPatch b⟩, J.interior_closure_side b, J.frontier_closure_side b⟩

end Topo.PLBigonSurgery
