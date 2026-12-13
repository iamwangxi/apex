import Topo.PLBigonSurgerySpectatorBoundaryReplacement

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery.G2
open MarkedSphere ClassicalInputs

theorem exists_half_corner_data (hJ : JordanSchoenflies) {a b : Arc}
    (hab : FiniteCrossings a b) (W : EmptyBigon a b) (hq : W.left 1 ∈ marks)
    {O : Set Space} (hO : IsOpen O) (hpO : W.left 0 ∈ O) :
    ∃ (F : C(GenusTwo.Disk, Space)) (E : Set Space),
      CornerChart W F ∧ F ⟨0, by simp⟩ = W.left 0 ∧ Set.range F ⊆ O ∧
      Disjoint (Set.range F) marks ∧ Nonempty (DiskPatch E) ∧
      E = W.carrier ∪ closure (F '' pacRegion) ∧
      interior E = interior W.carrier ∪ interior (closure (F '' pacRegion)) ∪
        (Set.range (cornerArc F) \ {cornerArc F 0, cornerArc F 1}) ∧
      (∀ τ, outerArc F τ ∈ frontier E) ∧ W.left 1 ∈ frontier E ∧
      E ∩ marks ⊆ {W.left 1} := by
  obtain ⟨F0, h0i, h00, h0O, h0m, h0a, h0b⟩ :=
    exists_corner_disc (hab.2 _ W.crossing_corner) hO hpO
  obtain ⟨F, hFi, hFr, hF0, hFa, hFb, hFs, ⟨PK⟩, hKi, hKf, hKW,
    hci, hoi, hc0, hc1, hco⟩ := corner_threeQuarterDisk hJ hab W h0i h0a h0b (Or.inl h00)
  have hFm : Disjoint (Set.range F) marks := hFr ▸ h0m
  have hCp : CornerChart W F :=
    ⟨hFi, hFa, hFb, Or.inl (hF0.trans h00), hFs, hKi, hKf, hKW⟩
  obtain ⟨μ, -, -, -, -, hFW, ⟨PE⟩, hEf, hEi⟩ :=
    glue_step hJ W.patch PK hci hoi hc0 hc1 hco hKf
      (cornerArc_subset_frontier W (fun z hz ↦ ⟨(hFs z hz).2.1, (hFs z hz).2.2⟩))
      (by rw [Set.inter_comm]; exact hKW)
  have hqF : W.left 1 ∉ Set.range F := fun h ↦ Set.disjoint_left.mp hFm h hq
  have hqμ : W.left 1 ∈ Set.range μ := by
    have hqW : W.left 1 ∈ frontier W.carrier := by
      rw [W.boundary]; exact Or.inl ⟨1, rfl⟩
    rw [hFW] at hqW
    rcases hqW with h | h
    · obtain ⟨t, ht⟩ := h
      exact False.elim (hqF ⟨cornerPt t, ht⟩)
    · exact h
  refine ⟨F, W.carrier ∪ closure (F '' pacRegion), hCp, hF0.trans h00,
    hFr ▸ h0O, hFm, ⟨PE⟩, rfl, hEi, ?_, ?_, ?_⟩
  · intro τ
    rw [hEf]; exact Or.inr ⟨τ, rfl⟩
  · rw [hEf]; exact Or.inl hqμ
  · rintro x ⟨hxW | hxK, hxm⟩
    · rcases W.boundary_marks ⟨hxW, hxm⟩ with h0 | h1
      · exact False.elim (W.crossing_corner.1.2 (h0 ▸ hxm))
      · exact h1
    · exact False.elim (Set.disjoint_left.mp hFm (closure_pac_subset_range F hxK) hxm)

end Topo.PLBigonSurgery.G2
