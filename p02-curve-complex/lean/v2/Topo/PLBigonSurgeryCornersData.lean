import Topo.PLBigonSurgeryArcInCorner
import Topo.PLBigonSurgeryChooseCharts

/-!
# Normalized corner charts together with the disk `E = W ∪ K_p ∪ K_q`

A version of `exists_bigon_corner_disk` that also returns the facts about the normalized charts
(`a` is the real axis, `b` the imaginary axis, the bigon is the first quadrant) that are needed to
analyse how the arc `a` meets `E`.
-/

noncomputable section
open Set Topology Real

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

/-- A normalized corner chart of the bigon `W`. -/
structure CornerChart {a b : Arc} (W : EmptyBigon a b) (F : C(GenusTwo.Disk, Space)) : Prop where
  inj : Function.Injective F
  a_axis : ∀ z, F z ∈ a.1 ↔ z.1.im = 0
  b_axis : ∀ z, F z ∈ b.1 ↔ z.1.re = 0
  corner : F ⟨0, by simp⟩ = W.left 0 ∨ F ⟨0, by simp⟩ = W.left 1
  struct : ∀ z : GenusTwo.Disk, ‖z.1‖ < 1 →
    (F z ∈ W.carrier ↔ 0 ≤ z.1.re ∧ 0 ≤ z.1.im) ∧
    (F z ∈ Set.range W.left ↔ z.1.im = 0 ∧ 0 ≤ z.1.re) ∧
    (F z ∈ Set.range W.right ↔ z.1.re = 0 ∧ 0 ≤ z.1.im)
  interior_K : interior (closure (F '' pacRegion)) = F '' pacRegion
  frontier_K : frontier (closure (F '' pacRegion)) =
    Set.range (cornerArc F) ∪ Set.range (outerArc F)
  K_inter_W : closure (F '' pacRegion) ∩ W.carrier = Set.range (cornerArc F)

theorem exists_bigon_corner_data (hJ : JordanSchoenflies) {a b : Arc} (hab : FiniteCrossings a b)
    (W : EmptyBigon a b) {Fp Fq : C(GenusTwo.Disk, Space)}
    (hFpi : Function.Injective Fp) (hFpa : ∀ z, Fp z ∈ a.1 ↔ z.1.im = 0)
    (hFpb : ∀ z, Fp z ∈ b.1 ↔ z.1.re = 0)
    (hendp : Fp ⟨0, by simp⟩ = W.left 0 ∨ Fp ⟨0, by simp⟩ = W.left 1)
    (hFqi : Function.Injective Fq) (hFqa : ∀ z, Fq z ∈ a.1 ↔ z.1.im = 0)
    (hFqb : ∀ z, Fq z ∈ b.1 ↔ z.1.re = 0)
    (hendq : Fq ⟨0, by simp⟩ = W.left 0 ∨ Fq ⟨0, by simp⟩ = W.left 1)
    (hdisj : Disjoint (Set.range Fp) (Set.range Fq)) :
    ∃ (Fp' Fq' : C(GenusTwo.Disk, Space)) (E : Set Space),
      CornerChart W Fp' ∧ CornerChart W Fq' ∧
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
  obtain ⟨μ1, hμ1i, hμ10, hμ11, hℓμ1, hFW, ⟨P1⟩, hfr1, hint1⟩ :=
    glue_step hJ W.patch Pp hpci hpoi hp0' hp1' hpm hpfr
      (cornerArc_subset_frontier W (fun z hz ↦ ⟨(hpst z hz).2.1, (hpst z hz).2.2⟩))
      (by rw [Set.inter_comm]; exact hpKW)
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
  refine ⟨Fp', Fq', (W.carrier ∪ Kp) ∪ Kq,
    ⟨hpi, hpa, hpb, ?_, hpst, hpint, hpfr, hpKW⟩, ⟨hqi, hqa, hqb, ?_, hqst, hqint, hqfr, hqKW⟩,
    hpr, hqr, ⟨P2⟩, rfl, ?_⟩
  · rw [hp0]; exact hendp
  · rw [hq0]; exact hendq
  · rw [hint2, hint1]
    ext x
    simp only [Set.mem_union]
    tauto

end Topo.PLBigonSurgery
