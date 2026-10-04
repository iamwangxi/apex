import Topo.PLBigonSurgerySpectatorLoopWindow
import Topo.PLBigonSurgerySpectatorLocalClosure

noncomputable section
open Set Topology Real

namespace Topo.PLBigonSurgery.G2
open MarkedSphere ClassicalInputs

theorem exits_of_corner_window (hJ : JordanSchoenflies) {a b : Arc} (hab : FiniteCrossings a b)
    (W : EmptyBigon a b) (hp : W.left 0 ∉ marks) (hq : W.left 1 ∉ marks) {Fp Fq : C(GenusTwo.Disk, Space)} {E : Set Space}
    (hFp : CornerChart W Fp) (hFq : CornerChart W Fq)
    (hdisj : Disjoint (Set.range Fp) (Set.range Fq))
    (hmp : Disjoint (Set.range Fp) marks) (hmq : Disjoint (Set.range Fq) marks)
    (hE : E = W.carrier ∪ closure (Fp '' pacRegion) ∪ closure (Fq '' pacRegion))
    (hEint : interior E = interior W.carrier ∪ interior (closure (Fp '' pacRegion)) ∪
        interior (closure (Fq '' pacRegion)) ∪
        (Set.range (cornerArc Fp) \ {cornerArc Fp 0, cornerArc Fp 1}) ∪
        (Set.range (cornerArc Fq) \ {cornerArc Fq 0, cornerArc Fq 1})) :
    ∃ (A : Set Space) (w : IntervalWitness A) (t0 t1 : unitInterval), t0 < t1 ∧
      a.1 ∩ E = w.param '' Set.Icc t0 t1 ∧
      closure (a.1 \ E) ∩ E ⊆ {w.param t0, w.param t1} ∧
      w.param t0 ∈ frontier E ∧ w.param t1 ∈ frontier E ∧
      (∃ ε : unitInterval, t0 < ε ∧ ∀ t, t0 < t → t < ε → w.param t ∈ interior E) ∧
      (∃ ε : unitInterval, ε < t1 ∧ ∀ t, ε < t → t < t1 → w.param t ∈ interior E) := by
  have hEc : IsClosed E := by
    rw [hE]
    exact (W.patch.closed.union isClosed_closure).union isClosed_closure
  have hp0 : Fp ⟨0, by simp⟩ ∈ Set.range W.left := by
    rcases hFp.corner with h | h
    · rw [h]; exact ⟨0, rfl⟩
    · rw [h]; exact ⟨1, rfl⟩
  have hq0 : Fq ⟨0, by simp⟩ ∈ Set.range W.left := by
    rcases hFq.corner with h | h
    · rw [h]; exact ⟨0, rfl⟩
    · rw [h]; exact ⟨1, rfl⟩
  have hconn := a_inter_E_isConnected hJ hab W hFp.inj hFp.a_axis hp0 hFq.inj hFq.a_axis hq0
  rw [← hE] at hconn
  have hEm : Disjoint E marks := by
    rw [hE, Set.disjoint_union_left, Set.disjoint_union_left]
    refine ⟨⟨?_, hmp.mono_left (closure_pac_subset_range Fp)⟩,
      hmq.mono_left (closure_pac_subset_range Fq)⟩
    rw [Set.disjoint_left]
    intro x hxW hxm
    rcases W.boundary_marks ⟨hxW, hxm⟩ with rfl | rfl
    · exact hp hxm
    · exact hq hxm
  obtain ⟨A, w, V, hV, hEV, hwin, hAsub, h0, h1⟩ := arc_interval_window a hEc hEm
  have hnear : a.1 ∩ E = A ∩ E := inter_region_eq_of_window hEV hwin hAsub
  have hconnA : IsConnected (A ∩ E) := hnear ▸ hconn
  have hLW : ∀ i : unitInterval, W.left i ∈ a.1 ∩ E := by
    intro i
    refine ⟨W.left_on ⟨i, rfl⟩, ?_⟩
    rw [hE]
    exact Or.inl (Or.inl (left_subset_carrier W ⟨i, rfl⟩))
  have hne : ∃ x ∈ a.1 ∩ E, ∃ y ∈ a.1 ∩ E, x ≠ y :=
    ⟨W.left 0, hLW 0, W.left 1, hLW 1, fun he ↦ zero_ne_one (W.left_embedding he)⟩
  obtain ⟨t0, t1, ht0, ht01, ht1, hZE0, hcl0, hf0, hf1⟩ :=
    arc_exit w hEc hconnA h0 h1 (hnear ▸ hne)
  have hZE : a.1 ∩ E = w.param '' Set.Icc t0 t1 := hnear.trans hZE0
  have hcl : closure (a.1 \ E) ∩ E ⊆ {w.param t0, w.param t1} :=
    fun x hx ↦ hcl0 (closure_legs_local hV hEV hwin hx)
  refine ⟨A, w, t0, t1, ht01, hZE, hcl, hf0, hf1, ?_⟩
  -- interior points of `E` from the corner charts
  have hintP1 : interior (closure (Fp '' pacRegion)) ⊆ interior E := by
    rw [hEint]; intro x hx; exact Or.inl (Or.inl (Or.inl (Or.inr hx)))
  have hintP2 : Set.range (cornerArc Fp) \ {cornerArc Fp 0, cornerArc Fp 1} ⊆ interior E := by
    rw [hEint]; intro x hx; exact Or.inl (Or.inr hx)
  have hintQ1 : interior (closure (Fq '' pacRegion)) ⊆ interior E := by
    rw [hEint]; intro x hx; exact Or.inl (Or.inl (Or.inr hx))
  have hintQ2 : Set.range (cornerArc Fq) \ {cornerArc Fq 0, cornerArc Fq 1} ⊆ interior E := by
    rw [hEint]; intro x hx; exact Or.inr hx
  have hhalf : (0 : unitInterval) < ⟨1 / 2, by norm_num, by norm_num⟩ := by
    show (0 : ℝ) < 1 / 2
    norm_num
  have hhalf1 : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) < 1 := by
    show (1 / 2 : ℝ) < 1
    norm_num
  have hp_int : Fp ⟨0, by simp⟩ ∈ interior E := by
    have := realSegArc_interior hFp hintP1 hintP2 hhalf hhalf1
    have hz : realSegPt ⟨1 / 2, by norm_num, by norm_num⟩ = ⟨0, by simp⟩ := by
      apply Subtype.ext
      rw [realSegPt_val]
      push_cast
      ring
    change Fp (realSegPt ⟨1 / 2, by norm_num, by norm_num⟩) ∈ interior E at this
    rw [hz] at this
    exact this
  have hq_int : Fq ⟨0, by simp⟩ ∈ interior E := by
    have := realSegArc_interior hFq hintQ1 hintQ2 hhalf hhalf1
    have hz : realSegPt ⟨1 / 2, by norm_num, by norm_num⟩ = ⟨0, by simp⟩ := by
      apply Subtype.ext
      rw [realSegPt_val]
      push_cast
      ring
    change Fq (realSegPt ⟨1 / 2, by norm_num, by norm_num⟩) ∈ interior E at this
    rw [hz] at this
    exact this
  have hne0 : Fp ⟨0, by simp⟩ ≠ Fq ⟨0, by simp⟩ := fun h ↦
    Set.disjoint_left.mp hdisj (Set.mem_range_self (⟨0, by simp⟩ : GenusTwo.Disk))
      (by rw [h]; exact Set.mem_range_self _)
  have hpint : W.left 0 ∈ interior E := by
    rcases hFp.corner with h | h
    · rw [← h]; exact hp_int
    · rcases hFq.corner with h' | h'
      · rw [← h']; exact hq_int
      · exact absurd (h.trans h'.symm) hne0
  have hqint : W.left 1 ∈ interior E := by
    rcases hFp.corner with h | h
    · rcases hFq.corner with h' | h'
      · exact absurd (h.trans h'.symm) hne0
      · rw [← h']; exact hq_int
    · rw [← h]; exact hp_int
  -- the three sub-arcs of `a` covering `a ∩ E`
  let e : C(unitInterval, Space) := ⟨w.param, w.continuous⟩
  have he_range : Set.range e = A := w.image
  have hcover : a.1 ∩ E ⊆ Set.range e := by
    rw [hZE]
    exact Set.image_subset_range _ _
  have hKEp : closure (Fp '' pacRegion) ⊆ E := by
    rw [hE]; exact fun _ hx ↦ Or.inl (Or.inr hx)
  have hKEq : closure (Fq '' pacRegion) ⊆ E := by
    rw [hE]; exact fun _ hx ↦ Or.inr hx
  obtain ⟨l0, l1, hl01, hLr, hLe, hLi⟩ := subarc_endpoints (e := e) (ℓ := W.left) w.injective
    W.left_embedding (fun x hx ↦ hcover ⟨W.left_on hx, by
      rw [hE]; exact Or.inl (Or.inl (left_subset_carrier W hx))⟩)
  have hRp : ∀ {F : C(GenusTwo.Disk, Space)}, CornerChart W F →
      closure (F '' pacRegion) ⊆ E → Set.range (realSegArc F) ⊆ Set.range e := by
    intro F hF hKE x hx
    rw [realSegArc_range] at hx
    have hmem : x ∈ a.1 ∩ closure (F '' pacRegion) := by
      rw [a_inter_pac hF.inj hF.a_axis]; exact hx
    exact hcover ⟨hmem.1, hKE hmem.2⟩
  obtain ⟨xp, yp, hxyp, hPr, hPe, hPi⟩ := subarc_endpoints (e := e) (ℓ := realSegArc Fp)
    w.injective (realSegArc_injective hFp.inj) (hRp hFp hKEp)
  obtain ⟨xq, yq, hxyq, hQr, hQe, hQi⟩ := subarc_endpoints (e := e) (ℓ := realSegArc Fq)
    w.injective (realSegArc_injective hFq.inj) (hRp hFq hKEq)
  have hLset : w.param '' Set.Icc l0 l1 = a.1 ∩ W.carrier := by
    rw [a_inter_carrier hJ hab W]
    exact hLr.symm
  have hPset : w.param '' Set.Icc xp yp = a.1 ∩ closure (Fp '' pacRegion) := by
    rw [a_inter_pac hFp.inj hFp.a_axis, ← realSegArc_range]
    exact hPr.symm
  have hQset : w.param '' Set.Icc xq yq = a.1 ∩ closure (Fq '' pacRegion) := by
    rw [a_inter_pac hFq.inj hFq.a_axis, ← realSegArc_range]
    exact hQr.symm
  have hsubE : ∀ S : Set Space, S ⊆ E → a.1 ∩ S ⊆ a.1 ∩ E := fun S hS x hx ↦ ⟨hx.1, hS hx.2⟩
  refine exit_isolated_three w hZE ht01.le hf0 hf1 l0 l1 xp yp xq yq ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro t ht
    have hmem : w.param t ∈ a.1 ∩ E := by
      rw [hZE]
      exact ⟨t, ht, rfl⟩
    rw [hE] at hmem
    obtain ⟨hta, htE⟩ := hmem
    rcases htE with (htW | htP) | htQ
    · left
      apply mem_Icc_of_image w
      rw [hLset]
      exact ⟨hta, htW⟩
    · right; left
      apply mem_Icc_of_image w
      rw [hPset]
      exact ⟨hta, htP⟩
    · right; right
      apply mem_Icc_of_image w
      rw [hQset]
      exact ⟨hta, htQ⟩
  · rw [hLset]
    apply hsubE
    rw [hE]
    exact fun x hx ↦ Or.inl (Or.inl hx)
  · rw [hPset]
    apply hsubE
    rw [hE]
    exact fun x hx ↦ Or.inl (Or.inr hx)
  · rw [hQset]
    apply hsubE
    rw [hE]
    exact fun x hx ↦ Or.inr hx
  · right
    rcases hLe with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact ⟨by change e l0 ∈ _; rw [h1']; exact hpint, by change e l1 ∈ _; rw [h2']; exact hqint⟩
    · exact ⟨by change e l0 ∈ _; rw [h1']; exact hqint, by change e l1 ∈ _; rw [h2']; exact hpint⟩
  · left
    refine ⟨hxyp, ?_⟩
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    obtain ⟨s, hs0, hs1, hs⟩ := hPi t ht1 ht2
    change e t ∈ _
    rw [hs]
    exact realSegArc_interior hFp hintP1 hintP2 hs0 hs1
  · left
    refine ⟨hxyq, ?_⟩
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    obtain ⟨s, hs0, hs1, hs⟩ := hQi t ht1 ht2
    change e t ∈ _
    rw [hs]
    exact realSegArc_interior hFq hintQ1 hintQ2 hs0 hs1


end Topo.PLBigonSurgery.G2
