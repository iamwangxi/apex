import Topo.PLBigonSurgeryGlueStep

/-!
# The bigon disk with its two three-quarter corner disks

`E = W ∪ K_p ∪ K_q` is a closed disk patch: two applications of `glue_step`, one at each
corner of the empty bigon.  Only the frozen Jordan--Schoenflies input is used.
-/

noncomputable section
open Set Topology Real

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

theorem cornerC_re_or_im (τ : unitInterval) : (cornerC τ).re = 0 ∨ (cornerC τ).im = 0 := by
  rcases le_total (1 - 2 * (τ : ℝ)) 0 with h | h
  · left
    rw [cornerC_re, max_eq_left h]
    simp
  · right
    rw [cornerC_im, max_eq_left (by linarith)]
    simp

theorem closure_pac_subset_range (F : C(GenusTwo.Disk, Space)) :
    closure (F '' pacRegion) ⊆ Set.range F :=
  closure_minimal (Set.image_subset_range _ _) (isCompact_range F.continuous).isClosed

theorem cornerArc_subset_frontier {a b : Arc} (W : EmptyBigon a b) {F : C(GenusTwo.Disk, Space)}
    (hst : ∀ z : GenusTwo.Disk, ‖z.1‖ < 1 →
      (F z ∈ Set.range W.left ↔ z.1.im = 0 ∧ 0 ≤ z.1.re) ∧
      (F z ∈ Set.range W.right ↔ z.1.re = 0 ∧ 0 ≤ z.1.im)) :
    Set.range (cornerArc F) ⊆ frontier W.carrier := by
  rintro _ ⟨τ, rfl⟩
  have hz : ‖(cornerPt τ).1‖ < 1 := (cornerC_norm_le τ).trans_lt pmR_lt_one
  rw [W.boundary]
  rcases cornerC_re_or_im τ with hre | him
  · right
    exact ((hst (cornerPt τ) hz).2).mpr ⟨hre, cornerC_im_nonneg τ⟩
  · left
    exact ((hst (cornerPt τ) hz).1).mpr ⟨him, cornerC_re_nonneg τ⟩

theorem exists_bigon_corner_disk (hJ : JordanSchoenflies) {a b : Arc} (hab : FiniteCrossings a b)
    (W : EmptyBigon a b) {Fp Fq : C(GenusTwo.Disk, Space)}
    (hFpi : Function.Injective Fp) (hFpa : ∀ z, Fp z ∈ a.1 ↔ z.1.im = 0)
    (hFpb : ∀ z, Fp z ∈ b.1 ↔ z.1.re = 0)
    (hendp : Fp ⟨0, by simp⟩ = W.left 0 ∨ Fp ⟨0, by simp⟩ = W.left 1)
    (hFqi : Function.Injective Fq) (hFqa : ∀ z, Fq z ∈ a.1 ↔ z.1.im = 0)
    (hFqb : ∀ z, Fq z ∈ b.1 ↔ z.1.re = 0)
    (hendq : Fq ⟨0, by simp⟩ = W.left 0 ∨ Fq ⟨0, by simp⟩ = W.left 1)
    (hdisj : Disjoint (Set.range Fp) (Set.range Fq)) :
    ∃ (Fp' Fq' : C(GenusTwo.Disk, Space)) (E : Set Space),
      Set.range Fp' = Set.range Fp ∧ Set.range Fq' = Set.range Fq ∧
      Nonempty (DiskPatch E) ∧
      E = W.carrier ∪ closure (Fp' '' pacRegion) ∪ closure (Fq' '' pacRegion) ∧
      interior E = interior W.carrier ∪ interior (closure (Fp' '' pacRegion)) ∪
        interior (closure (Fq' '' pacRegion)) ∪
        (Set.range (cornerArc Fp') \ {cornerArc Fp' 0, cornerArc Fp' 1}) ∪
        (Set.range (cornerArc Fq') \ {cornerArc Fq' 0, cornerArc Fq' 1}) := by
  obtain ⟨Fp', hpi, hpr, hp0, hpa, hpb, hpst, hpP, hpint, hpfr, hpKW, hpci, hpoi, hp0', hp1', hpm⟩ :=
    corner_threeQuarterDisk hJ hab W hFpi hFpa hFpb hendp
  obtain ⟨Fq', hqi, hqr, hq0, hqa, hqb, hqst, hqP, hqint, hqfr, hqKW, hqci, hqoi, hq0', hq1', hqm⟩ :=
    corner_threeQuarterDisk hJ hab W hFqi hFqa hFqb hendq
  have hdisj' : Disjoint (Set.range Fp') (Set.range Fq') := by
    rw [hpr, hqr]
    exact hdisj
  obtain ⟨Pp⟩ := hpP
  obtain ⟨Pq⟩ := hqP
  set Kp := closure (Fp' '' pacRegion) with hKp
  set Kq := closure (Fq' '' pacRegion) with hKq
  have hKpr : Kp ⊆ Set.range Fp' := closure_pac_subset_range Fp'
  have hKqr : Kq ⊆ Set.range Fq' := closure_pac_subset_range Fq'
  -- first gluing: W ∪ Kp
  obtain ⟨μ1, hμ1i, hμ10, hμ11, hℓμ1, hFW, ⟨P1⟩, hfr1, hint1⟩ :=
    glue_step hJ W.patch Pp hpci hpoi hp0' hp1' hpm hpfr
      (cornerArc_subset_frontier W (fun z hz ↦ ⟨(hpst z hz).2.1, (hpst z hz).2.2⟩))
      (by rw [Set.inter_comm]; exact hpKW)
  -- second gluing: (W ∪ Kp) ∪ Kq
  have hsubq : Set.range (cornerArc Fq') ⊆ frontier (W.carrier ∪ Kp) := by
    intro x hx
    have hxW : x ∈ frontier W.carrier :=
      cornerArc_subset_frontier W (fun z hz ↦ ⟨(hqst z hz).2.1, (hqst z hz).2.2⟩) hx
    rw [hfr1]
    rw [hFW] at hxW
    rcases hxW with hxℓ | hxμ
    · exfalso
      obtain ⟨σ, rfl⟩ := hx
      obtain ⟨τ, hτ⟩ := hxℓ
      exact Set.disjoint_left.mp hdisj' ⟨cornerPt τ, hτ⟩ ⟨cornerPt σ, rfl⟩
    · exact Or.inl hxμ
  have hD2 : (W.carrier ∪ Kp) ∩ Kq = Set.range (cornerArc Fq') := by
    rw [Set.union_inter_distrib_right, Set.inter_comm W.carrier Kq, hqKW]
    have : Kp ∩ Kq = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      exact Set.disjoint_left.mp hdisj' (hKpr hx.1) (hKqr hx.2)
    rw [this, Set.union_empty]
  obtain ⟨μ2, -, -, -, -, -, ⟨P2⟩, -, hint2⟩ :=
    glue_step hJ P1 Pq hqci hqoi hq0' hq1' hqm hqfr hsubq hD2
  refine ⟨Fp', Fq', (W.carrier ∪ Kp) ∪ Kq, hpr, hqr, ⟨P2⟩, rfl, ?_⟩
  rw [hint2, hint1]
  ext x
  simp only [Set.mem_union]
  tauto

end Topo.PLBigonSurgery
