import Topo.ArcSurgeryNonloopAdaptive
import Topo.ArcSurgeryNonloopFiberNeighborhood

/-! Finite transverse control and physical labeling of a radial graph. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery.Nonloop
open ClassicalInputs Topo.PLBigonSurgery JointMinimalPosition HalfWindow

theorem radial_graph_control {ι : Type} [Finite ι] {E : Set Space} (P : DiskPatch E)
    (η : C(unitInterval, Circle)) (hη : Function.Injective η)
    (δ : C(unitInterval, ℝ)) (hδ0 : ∀ s, 0 ≤ δ s) (hδh : ∀ s, δ s ≤ 1 / 2)
    (hδpos : ∀ s, s ≠ 0 → s ≠ 1 → 0 < δ s)
    (b : ProperArc) (β : Arc)
    (hparam : b.param = radialGraph P η δ hδ0
      (fun t ↦ (hδh t).trans_lt (by norm_num)))
    (hinside : b.toArc.interior ⊆ interior E)
    (U : ι → Set Space) (hU : ∀ i, IsOpen (U i)) (angle : ι → Circle)
    (hlocal : ∀ i, (β.1 ∩ interior E) ∩ U i =
      (Set.range (radialFiber P (angle i)) ∩ interior E) ∩ U i)
    (hcover : b.toArc.interior ∩ β.interior ⊆ ⋃ i, U i) :
    FiniteCrossings b.toArc β ∧
      Nonempty ({x : Space // x ∈ b.toArc.interior ∩ β.interior} ↪ ι) := by
  let G := radialGraph P η δ hδ0 (fun t ↦ (hδh t).trans_lt (by norm_num))
  let C := {x : Space // x ∈ b.toArc.interior ∩ β.interior}
  have hex : ∀ x : C, ∃ i, x.1 ∈ U i := fun x ↦ Set.mem_iUnion.mp (hcover x.2)
  choose label hlabel using hex
  have hfiber : ∀ x : C, x.1 ∈ Set.range (radialFiber P (angle (label x))) := by
    intro x
    exact ((hlocal (label x)) ▸ (show x.1 ∈ (β.1 ∩ interior E) ∩ U (label x) from
      ⟨⟨x.2.2.1, hinside x.2.1⟩, hlabel x⟩)).1.1
  let e : C ↪ ι := {
    toFun := label
    inj' := by
      intro x y he
      obtain ⟨s, hs⟩ := x.2.1.1
      obtain ⟨t, ht⟩ := y.2.1.1
      rw [hparam] at hs ht
      have hsf : G s ∈ Set.range (radialFiber P (angle (label x))) := hs.symm ▸ hfiber x
      have htf : G t ∈ Set.range (radialFiber P (angle (label y))) := ht.symm ▸ hfiber y
      have hsa := (radialPoint_mem_fiber_iff P (η s) (angle (label x)) (δ s)
        (hδ0 s) ((hδh s).trans_lt (by norm_num))).mp hsf
      have hta := (radialPoint_mem_fiber_iff P (η t) (angle (label y)) (δ t)
        (hδ0 t) ((hδh t).trans_lt (by norm_num))).mp htf
      have hst : s = t := hη (hsa.trans ((congrArg angle he).trans hta.symm))
      exact Subtype.ext (hs.symm.trans ((congrArg G hst).trans ht)) }
  have hfinite : (b.toArc.interior ∩ β.interior).Finite :=
    Set.finite_coe_iff.mp (Finite.of_injective e e.injective)
  refine ⟨⟨hfinite, ?_⟩, ⟨e⟩⟩
  intro x hx
  let v : C := ⟨x, hx⟩
  let i := label v
  obtain ⟨s, hs⟩ := hx.1.1
  have hs0 : s ≠ 0 := by
    intro he
    exact hx.1.2 (by rw [← hs, he, b.start]; exact Set.mem_range_self _)
  have hs1 : s ≠ 1 := by
    intro he
    exact hx.1.2 (by rw [← hs, he, b.finish]; exact Set.mem_range_self _)
  have hsp : 0 < s := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
  have hsl : s < 1 := lt_of_le_of_ne s.2.2 hs1
  have hsf : G s ∈ Set.range (radialFiber P (angle i)) := by
    rw [hparam] at hs
    exact hs.symm ▸ hfiber v
  have hangle : η s = angle i := (radialPoint_mem_fiber_iff P (η s) (angle i) (δ s)
    (hδ0 s) ((hδh s).trans_lt (by norm_num))).mp hsf
  let O := U i ∩ interior E ∩ marksᶜ
  have hO : IsOpen O := ((hU i).inter isOpen_interior).inter marks_finite.isClosed.isOpen_compl
  have hxO : x ∈ O := ⟨⟨hlabel v, hinside hx.1⟩, hx.1.2⟩
  have hOm : Disjoint O marks := Set.disjoint_left.mpr (fun _ hx hm ↦ hx.2 hm)
  have hlocalO : β.1 ∩ O = Set.range (radialFiber P (η s)) ∩ O := by
    rw [hangle]
    ext y
    constructor
    · rintro ⟨hyβ, hyO⟩
      have hy := (hlocal i) ▸ (show y ∈ (β.1 ∩ interior E) ∩ U i from
        ⟨⟨hyβ, hyO.1.2⟩, hyO.1.1⟩)
      exact ⟨hy.1.1, hyO⟩
    · rintro ⟨hyf, hyO⟩
      have hy := (hlocal i).symm ▸ (show y ∈
        (Set.range (radialFiber P (angle i)) ∩ interior E) ∩ U i from
          ⟨⟨hyf, hyO.1.2⟩, hyO.1.1⟩)
      exact ⟨hy.1.1, hyO⟩
  have hsource : b.toArc.1 = Set.range G := by
    change Set.range b.param = _
    rw [hparam]
  obtain ⟨Q, _⟩ := exists_radial_graph_crossing_chart P η hη δ hδ0 hδh hδpos b.toArc β
    hsource s hsp hsl hO (by rw [← hparam]; exact hs.symm ▸ hxO) hOm hlocalO
  rw [hparam] at hs
  exact hs ▸ ⟨Q.map, Q.embedding, Q.center, Q.no_marks, Q.horizontal, Q.vertical⟩

end Topo.MarkedSphere.HatcherSurgery.Nonloop
