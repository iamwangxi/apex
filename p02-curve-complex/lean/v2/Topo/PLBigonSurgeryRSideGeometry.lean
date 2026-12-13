import Topo.PLBigonSurgeryRArc

/-!
# Boundary geometry for the final interior bigon surgery

The normalized charts already in `RSideArcDatum` determine the interior of the glued disk.
-/

noncomputable section
open Set Topology Real

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

theorem corner_data_interior (hJ : JordanSchoenflies) {a b : Arc} (W : EmptyBigon a b)
    {Fp Fq : C(GenusTwo.Disk, Space)} {E : Set Space}
    (hFp : CornerChart W Fp) (hFq : CornerChart W Fq)
    (hdisj : Disjoint (Set.range Fp) (Set.range Fq))
    (hE : E = W.carrier ∪ closure (Fp '' pacRegion) ∪ closure (Fq '' pacRegion)) :
    interior E = interior W.carrier ∪ interior (closure (Fp '' pacRegion)) ∪
      interior (closure (Fq '' pacRegion)) ∪
      (Set.range (cornerArc Fp) \ {cornerArc Fp 0, cornerArc Fp 1}) ∪
      (Set.range (cornerArc Fq) \ {cornerArc Fq 0, cornerArc Fq 1}) := by
  obtain ⟨⟨Pp⟩, -, hpfr, hpKW, hpci, hpoi, hp0, hp1, hpm⟩ :=
    exists_threeQuarterDisk hJ W hFp.inj (fun z hz ↦ (hFp.struct z hz).1)
  obtain ⟨⟨Pq⟩, -, hqfr, hqKW, hqci, hqoi, hq0, hq1, hqm⟩ :=
    exists_threeQuarterDisk hJ W hFq.inj (fun z hz ↦ (hFq.struct z hz).1)
  obtain ⟨μ1, -, -, -, -, hFW, ⟨P1⟩, hfr1, hint1⟩ :=
    glue_step hJ W.patch Pp hpci hpoi hp0 hp1 hpm hpfr
      (cornerArc_subset_frontier W (fun z hz ↦
        ⟨(hFp.struct z hz).2.1, (hFp.struct z hz).2.2⟩))
      (by rw [Set.inter_comm]; exact hpKW)
  have hsubq : Set.range (cornerArc Fq) ⊆
      frontier (W.carrier ∪ closure (Fp '' pacRegion)) := by
    intro x hx
    have hxW : x ∈ frontier W.carrier :=
      cornerArc_subset_frontier W (fun z hz ↦
        ⟨(hFq.struct z hz).2.1, (hFq.struct z hz).2.2⟩) hx
    rw [hfr1, hFW] at *
    rcases hxW with hxℓ | hxμ
    · obtain ⟨σ, rfl⟩ := hx
      obtain ⟨τ, hτ⟩ := hxℓ
      exact False.elim (Set.disjoint_left.mp hdisj
        ⟨cornerPt τ, hτ⟩ ⟨cornerPt σ, rfl⟩)
    · exact Or.inl hxμ
  have hD2 : (W.carrier ∪ closure (Fp '' pacRegion)) ∩ closure (Fq '' pacRegion) =
      Set.range (cornerArc Fq) := by
    rw [Set.union_inter_distrib_right, Set.inter_comm W.carrier, hqKW]
    have hKK : closure (Fp '' pacRegion) ∩ closure (Fq '' pacRegion) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact Set.disjoint_left.mp hdisj
        (closure_pac_subset_range Fp hx.1) (closure_pac_subset_range Fq hx.2)
    rw [hKK, Set.union_empty]
  obtain ⟨-, -, -, -, -, -, -, -, hint2⟩ :=
    glue_step hJ P1 Pq hqci hqoi hq0 hq1 hqm hqfr hsubq hD2
  rw [hE, hint2, hint1]
  ext x
  simp only [Set.mem_union]
  tauto

theorem outerArc_one_not_mem_a {a b : Arc} {W : EmptyBigon a b}
    {F : C(GenusTwo.Disk, Space)} (hF : CornerChart W F) : outerArc F 1 ∉ a.1 := by
  intro h
  have him := (hF.a_axis (outerPt 1)).mp h
  rw [outerPt_val, outerC_one] at him
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
    Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] at him
  exact pmR_pos.ne' him

theorem right_outer_param_interior {a b : Arc} {W : EmptyBigon a b}
    {F : C(GenusTwo.Disk, Space)} (hF : CornerChart W F) {r : unitInterval}
    (hr : W.right r = outerArc F 1) : 0 < r ∧ r < 1 := by
  have h0 : r ≠ 0 := by
    intro h
    apply outerArc_one_not_mem_a hF
    rw [← hr, h, ← W.start]
    exact W.left_on ⟨0, rfl⟩
  have h1 : r ≠ 1 := by
    intro h
    apply outerArc_one_not_mem_a hF
    rw [← hr, h, ← W.finish]
    exact W.left_on ⟨1, rfl⟩
  exact ⟨lt_of_le_of_ne unitInterval.nonneg' h0.symm,
    lt_of_le_of_ne unitInterval.le_one' h1⟩

theorem affI_interior {r0 r1 : unitInterval} (h0 : 0 < r0 ∧ r0 < 1)
    (h1 : 0 < r1 ∧ r1 < 1) (u : unitInterval) :
    0 < affI r0 r1 u ∧ affI r0 r1 u < 1 := by
  rcases le_total r0 r1 with h | h
  · exact ⟨lt_of_lt_of_le h0.1 (affI_mem_Icc h u).1,
      lt_of_le_of_lt (affI_mem_Icc h u).2 h1.2⟩
  · rw [affI_symm]
    exact ⟨lt_of_lt_of_le h1.1 (affI_mem_Icc h _).1,
      lt_of_le_of_lt (affI_mem_Icc h _).2 h0.2⟩

theorem outer_tail_meets_right {a b : Arc} {W : EmptyBigon a b}
    {F : C(GenusTwo.Disk, Space)} (hF : CornerChart W F) {τ : unitInterval}
    (hτ : twoThirds ≤ τ) (hR : outerArc F τ ∈ Set.range W.right) :
    outerArc F τ = outerArc F 1 := by
  have hKW : outerArc F τ ∈ closure (F '' pacRegion) ∩ W.carrier :=
    ⟨outerArc_mem_closure hF τ, right_subset_carrier W hR⟩
  rw [hF.K_inter_W] at hKW
  obtain ⟨σ, hσ⟩ := hKW
  rcases outer_meet_corner hF.inj hσ.symm with ⟨h0, -⟩ | ⟨h1, -⟩
  · have hτ' : (2 / 3 : ℝ) ≤ (τ : ℝ) := hτ
    rw [h0] at hτ'
    norm_num at hτ'
  · rw [h1]

theorem not_mem_closure_of_safe {E : Set Space} {b : Arc} {x : Space}
    (hsafe : ∃ N : Set Space, IsOpen N ∧ x ∈ N ∧ N ∩ b.1 ⊆ E) :
    x ∉ closure (b.1 \ E) := by
  obtain ⟨N, hN, hxN, hNE⟩ := hsafe
  intro hx
  obtain ⟨y, hyN, hyb, hyE⟩ := mem_closure_iff.mp hx N hN hxN
  exact hyE (hNE ⟨hyN, hyb⟩)

end Topo.PLBigonSurgery
