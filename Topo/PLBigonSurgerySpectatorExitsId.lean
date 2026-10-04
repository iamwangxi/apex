import Topo.PLBigonSurgerySpectatorCornerExits

noncomputable section
open Set Topology Real

namespace Topo.PLBigonSurgery.G2
open MarkedSphere ClassicalInputs

theorem exits_identified (hJ : JordanSchoenflies) {a b : Arc} (hab : FiniteCrossings a b)
    (W : EmptyBigon a b) {Fp Fq : C(GenusTwo.Disk, Space)} {E : Set Space}
    (hFp : CornerChart W Fp) (hFq : CornerChart W Fq)
    (hdisj : Disjoint (Set.range Fp) (Set.range Fq))
    (hE : E = W.carrier ∪ closure (Fp '' pacRegion) ∪ closure (Fq '' pacRegion))
    (hEint : interior E = interior W.carrier ∪ interior (closure (Fp '' pacRegion)) ∪
        interior (closure (Fq '' pacRegion)) ∪
        (Set.range (cornerArc Fp) \ {cornerArc Fp 0, cornerArc Fp 1}) ∪
        (Set.range (cornerArc Fq) \ {cornerArc Fq 0, cornerArc Fq 1}))
    {A : Set Space} (w : IntervalWitness A) {t0 t1 : unitInterval} (ht01 : t0 < t1)
    (hZE : a.1 ∩ E = w.param '' Set.Icc t0 t1)
    (hf0 : w.param t0 ∈ frontier E) (hf1 : w.param t1 ∈ frontier E) :
    (w.param t0 = realSegArc Fp 0 ∧ w.param t1 = realSegArc Fq 0) ∨
    (w.param t0 = realSegArc Fq 0 ∧ w.param t1 = realSegArc Fp 0) := by
  obtain ⟨hpint, hqint⟩ := corners_mem_interior W hFp hFq hdisj hEint
  have hintP1 : interior (closure (Fp '' pacRegion)) ⊆ interior E := by
    rw [hEint]; intro x hx; exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
  have hintP2 : Set.range (cornerArc Fp) \ {cornerArc Fp 0, cornerArc Fp 1} ⊆ interior E := by
    rw [hEint]; intro x hx; exact Or.inl (Or.inr hx)
  have hintQ1 : interior (closure (Fq '' pacRegion)) ⊆ interior E := by
    rw [hEint]; intro x hx; exact Or.inl (Or.inl (Or.inr hx))
  have hintQ2 : Set.range (cornerArc Fq) \ {cornerArc Fq 0, cornerArc Fq 1} ⊆ interior E := by
    rw [hEint]; intro x hx; exact Or.inr hx
  let e : C(unitInterval, Space) := ⟨w.param, w.continuous⟩
  obtain ⟨l0, l1, hl01, hLr, hLe, hLi⟩ := subarc_endpoints (e := e) (ℓ := W.left) w.injective
    W.left_embedding (by
      intro x hx
      have hxAE : x ∈ a.1 ∩ E := ⟨W.left_on hx, by
        rw [hE]; exact Or.inl (Or.inl (left_subset_carrier W hx))⟩
      rw [hZE] at hxAE
      obtain ⟨t, -, ht⟩ := hxAE
      exact ⟨t, ht⟩)
  have hLset : w.param '' Set.Icc l0 l1 = a.1 ∩ W.carrier := by
    rw [a_inter_carrier hJ hab W]
    exact hLr.symm
  have hLsub : Set.Icc l0 l1 ⊆ Set.Icc t0 t1 := by
    intro τ hτ
    have hmem : w.param τ ∈ a.1 ∩ E := by
      have h1 : w.param τ ∈ a.1 ∩ W.carrier := by
        rw [← hLset]
        exact ⟨τ, hτ, rfl⟩
      refine ⟨h1.1, ?_⟩
      rw [hE]
      exact Or.inl (Or.inl h1.2)
    rw [hZE] at hmem
    exact mem_Icc_of_image w hmem
  have hLends : ∀ τ ∈ ({l0, l1} : Set unitInterval), w.param τ ∈ interior E := by
    intro τ hτ
    rcases hLe with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · rcases hτ with rfl | rfl
      · change e τ ∈ _
        rw [h1']; exact hpint
      · change e τ ∈ _
        rw [h2']; exact hqint
    · rcases hτ with rfl | rfl
      · change e τ ∈ _
        rw [h1']; exact hqint
      · change e τ ∈ _
        rw [h2']; exact hpint
  have hnot0 : w.param t0 ∉ Set.range W.left := by
    intro h
    have h1 : w.param t0 ∈ w.param '' Set.Icc l0 l1 := by
      rw [hLr] at h
      exact h
    have h2 : t0 ∈ Set.Icc l0 l1 := mem_Icc_of_image w h1
    have h3 : t0 ≤ l0 := (hLsub ⟨le_rfl, hl01.le⟩).1
    have h4 : t0 = l0 := le_antisymm h3 h2.1
    rw [h4] at hf0
    exact hf0.2 (hLends l0 (Or.inl rfl))
  have hnot1 : w.param t1 ∉ Set.range W.left := by
    intro h
    have h1 : w.param t1 ∈ w.param '' Set.Icc l0 l1 := by
      rw [hLr] at h
      exact h
    have h2 : t1 ∈ Set.Icc l0 l1 := mem_Icc_of_image w h1
    have h3 : l1 ≤ t1 := (hLsub ⟨hl01.le, le_rfl⟩).2
    have h4 : t1 = l1 := le_antisymm h2.2 h3
    rw [h4] at hf1
    exact hf1.2 (hLends l1 (Or.inr rfl))
  have hclass : ∀ x, x ∈ a.1 ∩ E → x ∉ interior E → x ∉ Set.range W.left →
      x = realSegArc Fp 0 ∨ x = realSegArc Fq 0 := by
    intro x hx hxi hxL
    obtain ⟨hxa, hxE⟩ := hx
    rw [hE] at hxE
    rcases hxE with (hxW | hxP) | hxQ
    · exfalso
      apply hxL
      rw [← a_inter_carrier hJ hab W]
      exact ⟨hxa, hxW⟩
    · left
      have h1 : x ∈ a.1 ∩ closure (Fp '' pacRegion) := ⟨hxa, hxP⟩
      rw [a_inter_pac hFp.inj hFp.a_axis, ← realSegArc_range] at h1
      obtain ⟨s, rfl⟩ := h1
      rcases (unitInterval.nonneg' : (0 : unitInterval) ≤ s).lt_or_eq with h0 | h0
      · rcases (unitInterval.le_one' : s ≤ 1).lt_or_eq with h1' | h1'
        · exact absurd (realSegArc_interior hFp hintP1 hintP2 h0 h1') hxi
        · exfalso
          apply hxL
          rw [h1']
          have hn : ‖(realSegPt 1).1‖ < 1 := ((realSegPt_mem 1).2).trans_lt pmR_lt_one
          have hre : 0 ≤ (realSegPt 1).1.re := by
            rw [realSegPt_val]
            simp
            have := pmR_pos
            linarith
          exact ((hFp.struct (realSegPt 1) hn).2.1).mpr ⟨(realSegPt_mem 1).1, hre⟩
      · rw [← h0]
    · right
      have h1 : x ∈ a.1 ∩ closure (Fq '' pacRegion) := ⟨hxa, hxQ⟩
      rw [a_inter_pac hFq.inj hFq.a_axis, ← realSegArc_range] at h1
      obtain ⟨s, rfl⟩ := h1
      rcases (unitInterval.nonneg' : (0 : unitInterval) ≤ s).lt_or_eq with h0 | h0
      · rcases (unitInterval.le_one' : s ≤ 1).lt_or_eq with h1' | h1'
        · exact absurd (realSegArc_interior hFq hintQ1 hintQ2 h0 h1') hxi
        · exfalso
          apply hxL
          rw [h1']
          have hn : ‖(realSegPt 1).1‖ < 1 := ((realSegPt_mem 1).2).trans_lt pmR_lt_one
          have hre : 0 ≤ (realSegPt 1).1.re := by
            rw [realSegPt_val]
            simp
            have := pmR_pos
            linarith
          exact ((hFq.struct (realSegPt 1) hn).2.1).mpr ⟨(realSegPt_mem 1).1, hre⟩
      · rw [← h0]
  have hx0 : w.param t0 ∈ a.1 ∩ E := by
    rw [hZE]
    exact ⟨t0, ⟨le_rfl, ht01.le⟩, rfl⟩
  have hx1 : w.param t1 ∈ a.1 ∩ E := by
    rw [hZE]
    exact ⟨t1, ⟨ht01.le, le_rfl⟩, rfl⟩
  have hne : w.param t0 ≠ w.param t1 := fun h ↦ ht01.ne (w.injective h)
  have hc0 := hclass _ hx0 hf0.2 hnot0
  have hc1 := hclass _ hx1 hf1.2 hnot1
  have hsp : realSegArc Fp 0 ≠ realSegArc Fq 0 := fun h ↦
    Set.disjoint_left.mp hdisj (Set.mem_range_self (realSegPt 0)) (by
      have : Fp (realSegPt 0) = Fq (realSegPt 0) := h
      rw [this]
      exact Set.mem_range_self _)
  rcases hc0 with h0 | h0 <;> rcases hc1 with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · exact Or.inl ⟨h0, h1⟩
  · exact Or.inr ⟨h0, h1⟩
  · exact absurd (h0.trans h1.symm) hne


end Topo.PLBigonSurgery.G2
