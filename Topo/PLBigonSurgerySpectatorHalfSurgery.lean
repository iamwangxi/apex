import Topo.PLBigonSurgerySpectatorControlledCollar
import Topo.PLBigonSurgerySpectatorTaperedParallel

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery.G2
open MarkedSphere ClassicalInputs

theorem first_corner_interior {a b : Arc} {W : EmptyBigon a b}
    {F : C(GenusTwo.Disk, Space)} {E : Set Space} (hF : CornerChart W F)
    (hF0 : F ⟨0, by simp⟩ = W.left 0)
    (hEi : interior E = interior W.carrier ∪ interior (closure (F '' pacRegion)) ∪
      (Set.range (cornerArc F) \ {cornerArc F 0, cornerArc F 1})) :
    W.left 0 ∈ interior E := by
  have hK : interior (closure (F '' pacRegion)) ⊆ interior E := by
    rw [hEi]; exact fun x hx ↦ Or.inl (Or.inr hx)
  have hS : Set.range (cornerArc F) \ {cornerArc F 0, cornerArc F 1} ⊆ interior E := by
    rw [hEi]; exact Set.subset_union_right
  let m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hm0 : (0 : unitInterval) < m := by change (0 : ℝ) < 1 / 2; norm_num
  have hm1 : m < (1 : unitInterval) := by change (1 / 2 : ℝ) < 1; norm_num
  have hz : realSegPt m = ⟨0, by simp⟩ := by
    apply Subtype.ext
    rw [realSegPt_val]
    change ((-pmR + 2 * pmR * (1 / 2 : ℝ) : ℝ) : ℂ) = 0
    push_cast
    ring
  have hi := realSegArc_interior hF hK hS hm0 hm1
  change F (realSegPt m) ∈ interior E at hi
  rwa [hz, hF0] at hi

theorem half_cleanDiskReplacement (hJ : JordanSchoenflies) {a b : Arc}
    (hab : FiniteCrossings a b) (W : EmptyBigon a b) (hq : W.left 1 ∈ marks)
    {ι : Type} [Fintype ι] (c : ι → Arc)
    (hcb : ∀ e, Disjoint (c e).interior b.interior)
    {U : Set Space} (hU : IsOpen U) (hWU : W.carrier ⊆ U)
    (hm : U ∩ marks ⊆ {W.left 0, W.left 1}) :
    Nonempty (BoundaryCleanDiskReplacement a b c U) := by
  let C : Set Space := ⋃ e, (c e).1
  have hC : IsClosed C := isClosed_iUnion_of_finite (fun e ↦ arc_isClosed (c e))
  have hpC : W.left 0 ∉ C := by
    intro hx
    obtain ⟨e, he⟩ := Set.mem_iUnion.mp hx
    exact Set.disjoint_left.mp (hcb e) ⟨he, W.crossing_corner.1.2⟩ W.crossing_corner.2
  have hpU : W.left 0 ∈ U := hWU (left_subset_carrier W ⟨0, rfl⟩)
  obtain ⟨F, E, hF, hF0, hFO, hFm, ⟨PE⟩, hE, hEi, hoFr, hqFr, hEm⟩ :=
    exists_half_corner_data hJ hab W hq (hU.inter hC.isOpen_compl) ⟨hpU, hpC⟩
  have hqF : W.left 1 ∉ Set.range F := fun hx ↦ Set.disjoint_left.mp hFm hx hq
  have hEU : E ⊆ U := by
    rw [hE]
    exact Set.union_subset hWU (fun x hx ↦ (hFO (closure_pac_subset_range F hx)).1)
  obtain ⟨src, hsrc, hsrcE, hsrc0, hsrc1⟩ := half_source_arc hJ hab W hF hF0 hqF hE
  obtain ⟨θ, hθ, hθE, hθ0, hθ1, hθU, hθrange, hθa, hθb⟩ :=
    half_rside_arc hJ hab W hF hqF hE hEi hoFr
      (fun x hx ↦ hWU (right_subset_carrier W hx)) (fun x hx ↦ (hFO hx).1)
  have hsrcmem : ∀ t, src t ∈ a.1 ∩ E := fun t ↦ hsrcE ▸ Set.mem_range_self t
  have hpint := first_corner_interior hF hF0 hEi
  have hs0 : src 0 ∈ frontier E := by
    rw [hsrc0, ← outerArc_twoThirds]; exact hoFr twoThirds
  have hs1 : src 1 ∈ frontier E := hsrc1 ▸ hqFr
  have hθa' : ∀ t, t ≠ 0 → t ≠ 1 → θ t ∉ a.1 := by
    intro t ht0 ht1 hta
    rcases hθa _ ⟨t, rfl⟩ hta with he | he
    · exact ht0 (hθ (he.trans hθ0.symm))
    · exact ht1 (hθ (he.trans hθ1.symm))
  have hθb' : ∀ t, t ≠ 0 → t ≠ 1 → θ t ∉ closure (b.1 \ E) := by
    intro t _ ht1
    exact hθb _ ⟨t, rfl⟩ (fun he ↦ ht1 (hθ (he.trans hθ1.symm)))
  have hθC : ∀ t, t ≠ 0 → t ≠ 1 → θ t ∉ C := by
    intro t _ ht1 hxC
    have hxq : θ t ≠ W.left 1 := fun he ↦ ht1 (hθ (he.trans hθ1.symm))
    rcases hθrange ⟨t, rfl⟩ with hxF | hxR
    · exact (hFO hxF).2 hxC
    · have hxE := PE.closed.frontier_subset (hθE ⟨t, rfl⟩)
      have hxm : θ t ∉ marks := fun hmark ↦ hxq (hEm ⟨hxE, hmark⟩)
      obtain ⟨e, he⟩ := Set.mem_iUnion.mp hxC
      exact Set.disjoint_left.mp (hcb e) ⟨he, hxm⟩ ⟨W.right_on hxR, hxm⟩
  have hsrcb : ∀ t, t ≠ 0 → t ≠ 1 → src t ∈ frontier E →
      src t ∉ closure (b.1 \ E) := by
    intro t _ ht1 hfr hxcl
    have hxb : src t ∈ b.1 := closure_minimal Set.sdiff_subset (arc_isClosed b) hxcl
    have hxE := (hsrcmem t).2
    rw [hE] at hxE
    rcases hxE with hxW | hxK
    · have hxL : src t ∈ Set.range W.left := a_inter_carrier hJ hab W ▸ ⟨(hsrcmem t).1, hxW⟩
      have hx : src t ∈ b.1 ∩ Set.range W.left := ⟨hxb, hxL⟩
      rw [left_meets_b_only_at_corners hJ hab W] at hx
      rcases hx with he | he
      · rw [he] at hfr; exact hfr.2 hpint
      · exact ht1 (hsrc (he.trans hsrc1.symm))
    · obtain ⟨z, hz⟩ := closure_pac_subset_range F hxK
      have hre : z.1.re = 0 := (hF.b_axis z).mp (by rw [hz]; exact hxb)
      have him : z.1.im = 0 := (hF.a_axis z).mp (by rw [hz]; exact (hsrcmem t).1)
      have hz0 : z = ⟨0, by simp⟩ := Subtype.ext (Complex.ext hre him)
      have he : src t = W.left 0 := hz.symm.trans ((congrArg F hz0).trans hF0)
      rw [he] at hfr
      exact hfr.2 hpint
  obtain ⟨D, PD, hED, hDU, haD, hf0, hf1, hsrcD, β, hβ, hβD, hβ0, hβ1, hβU, hβB⟩ :=
    controlled_profile_disk hJ PE hC hU hEU hU hsrc hsrcE hs0 hs1 hθ hθE
      (hθ0.trans hsrc0.symm) (hθ1.trans hsrc1.symm) hθU hθa' hθb' hθC hsrcb
  have hmarks : D ∩ marks ⊆ frontier D := by
    rintro x ⟨hxD, hxm⟩
    rcases hm ⟨hDU hxD, hxm⟩ with he | he
    · exact False.elim (W.crossing_corner.1.2 (he ▸ hxm))
    · rw [he, ← hsrc1]; exact hf1
  let w : IntervalWitness (Set.range src) := ⟨src, src.continuous, hsrc, rfl⟩
  have hIcc : Set.Icc (0 : unitInterval) 1 = Set.univ := by
    ext t
    simp only [Set.mem_Icc, Set.mem_univ, iff_true]
    exact ⟨unitInterval.nonneg', unitInterval.le_one'⟩
  have hsub : w.param '' Set.Icc 0 1 ⊆ D := by
    change src '' Set.Icc 0 1 ⊆ D
    rw [hIcc, Set.image_univ, hsrcE]
    exact fun x hx ↦ hED hx.2
  obtain ⟨old, hold, hold0, hold1⟩ := source_properArc w PD
    (by change (0 : ℝ) < 1; norm_num) hsub hf0 hf1
    (fun t ht0 ht1 ↦ hsrcD t ht0.ne' ht1.ne)
  have holdExact : Subtype.val '' (PD.chart '' Set.range old.param) = a.1 ∩ D := by
    change Subtype.val '' (PD.chart '' Set.range old.param) = src '' Set.Icc 0 1 at hold
    rw [hIcc, Set.image_univ, hsrcE] at hold
    exact hold.trans haD.symm
  obtain ⟨tgt, htgt0, htgt1, htgtB⟩ := targetArc_avoiding PD hβ hβD
    ((arc_isClosed b).union hC) hβB
  have hstartb : src 0 ∉ b.1 := hsrc0 ▸ realSegArc_zero_not_mem_b hF
  have hstartC : src 0 ∉ C := by
    rw [hsrc0]
    exact (hFO ⟨realSegPt 0, rfl⟩).2
  have hendm : src 1 ∈ marks := hsrc1 ▸ hq
  refine ⟨⟨D, PD, hDU, hmarks, old, tgt, holdExact, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact PD.chart.injective (Subtype.ext (hold0.trans (htgt0.trans hβ0).symm))
  · exact PD.chart.injective (Subtype.ext (hold1.trans (htgt1.trans hβ1).symm))
  · apply Set.disjoint_left.mpr
    rintro x ⟨z, ⟨y, ⟨t, rfl⟩, rfl⟩, rfl⟩ hxb
    by_cases ht0 : t = 0
    · rw [ht0, htgt0, hβ0] at hxb; exact hstartb hxb.1
    by_cases ht1 : t = 1
    · rw [ht1, htgt1, hβ1] at hxb; exact hxb.2 hendm
    exact htgtB t ht0 ht1 (Or.inl hxb.1)
  · intro e
    apply Set.disjoint_left.mpr
    rintro x ⟨z, ⟨y, ⟨t, rfl⟩, rfl⟩, rfl⟩ hxc
    by_cases ht0 : t = 0
    · rw [ht0, htgt0, hβ0] at hxc; exact hstartC (Set.mem_iUnion.mpr ⟨e, hxc.1⟩)
    by_cases ht1 : t = 1
    · rw [ht1, htgt1, hβ1] at hxc; exact hxc.2 hendm
    exact htgtB t ht0 ht1 (Or.inr (Set.mem_iUnion.mpr ⟨e, hxc.1⟩))
  · refine ⟨W.left 0, W.crossing_corner, hED ?_⟩
    rw [hE]; exact Or.inl (left_subset_carrier W ⟨0, rfl⟩)

theorem bigonSurgery_half (h : ClassicalSurgeryInputs) {a b : Arc}
    (hab : FiniteCrossings a b) (W : EmptyBigon a b) (hq : W.left 1 ∈ marks)
    {ι : Type} [Fintype ι] (c : ι → Arc)
    (hcb : ∀ e, Disjoint (c e).interior b.interior)
    (hac : ∀ e, FiniteCrossings a (c e))
    {U : Set Space} (hU : IsOpen U) (hWU : W.carrier ⊆ U)
    (hm : U ∩ marks ⊆ {W.left 0, W.left 1}) :
    ∃ H : AmbientIsotopy marks,
      (∀ t x, x ∉ U → H.slice t x = x) ∧
      FiniteCrossings (a.map (isotopySlice H 1)) b ∧
      crossingCount (a.map (isotopySlice H 1)) b < crossingCount a b ∧
      ∀ e, FiniteCrossings (a.map (isotopySlice H 1)) (c e) ∧
        CrossingEmbeds (a.map (isotopySlice H 1)) a (c e) := by
  obtain ⟨R⟩ := half_cleanDiskReplacement h.jordan hab W hq c hcb hU hWU hm
  exact surgery_of_cleanDiskReplacement h.properArc h.alexander hab hac R

end Topo.PLBigonSurgery.G2
