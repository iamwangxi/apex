import Topo.HatcherSurgeryRetainedCharts

/-! An actual translated crossing piece. It misses the old arc, meets beta
at exactly one new point, and pairs that point with the old crossing. These
are local unmarked-endpoint pieces, not complete replacement arcs. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery
open ClassicalInputs JointMinimalPosition Topo.PLBigonSurgery

def upperRowHeight : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩

theorem upperRowHeight_ne_mid : upperRowHeight ≠ mid := by
  intro he
  have hv := congrArg (fun t : unitInterval ↦ (t : ℝ)) he
  norm_num [upperRowHeight, mid] at hv

def translatedRow {c : Rectangle → Space} (hc : IsClosedEmbedding c) :
    C(unitInterval, Space) :=
  ⟨fun s ↦ c (s, upperRowHeight), hc.continuous.comp
    (continuous_id.prodMk continuous_const)⟩

theorem translatedRow_injective {c : Rectangle → Space} (hc : IsClosedEmbedding c) :
    Function.Injective (translatedRow hc) := by
  intro s t he
  exact congrArg Prod.fst (hc.injective he)

structure TranslationPiece (a b : Arc) (x : Space) (O : Set Space) where
  row : C(unitInterval, Space)
  injective : Function.Injective row
  in_neighborhood : Set.range row ⊆ O
  no_marks : Disjoint (Set.range row) marks
  misses_old : Disjoint (Set.range row) a.1
  newPoint : Space
  crosses_exact : Set.range row ∩ b.interior = {newPoint}
  old_crossing : x ∈ a.interior ∩ b.interior
  pairing : {y : Space // y ∈ Set.range row ∩ b.interior} ↪
    {y : Space // y ∈ a.interior ∩ b.interior}
  pairing_exact : ∀ y, (pairing y).1 = x

theorem exists_translation_piece {a b : Arc} {x : Space} (hx : CrossesAt a b x)
    {O : Set Space} (hO : IsOpen O) (hxO : x ∈ O) :
    Nonempty (TranslationPiece a b x O) := by
  obtain ⟨c, hc, h0, hcO, hcm, ha, hb⟩ := crossingChart_restrict hx hO hxO
  let row := translatedRow hc
  let y := c (mid, upperRowHeight)
  have hrowc : Set.range row ⊆ Set.range c := by
    rintro p ⟨s, rfl⟩
    exact Set.mem_range_self (s, upperRowHeight)
  have hrowm : Disjoint (Set.range row) marks := hcm.mono_left hrowc
  have hrowa : Disjoint (Set.range row) a.1 := by
    apply Set.disjoint_left.mpr
    rintro p ⟨s, rfl⟩ hp
    have hm : c (s, upperRowHeight) ∈ a.1 ∩ Set.range c := ⟨hp, Set.mem_range_self _⟩
    rw [ha] at hm
    obtain ⟨t, ht⟩ := hm
    exact upperRowHeight_ne_mid (congrArg Prod.snd (hc.injective ht)).symm
  have hyb : y ∈ b.interior := by
    refine ⟨?_, fun hm ↦ Set.disjoint_left.mp hcm (Set.mem_range_self _) hm⟩
    have hm : y ∈ b.1 ∩ Set.range c := by
      rw [hb]
      exact ⟨upperRowHeight, rfl⟩
    exact hm.1
  have hcross : Set.range row ∩ b.interior = {y} := by
    apply Set.Subset.antisymm
    · rintro p ⟨⟨s, rfl⟩, hp⟩
      have hm : c (s, upperRowHeight) ∈ b.1 ∩ Set.range c :=
        ⟨hp.1, Set.mem_range_self _⟩
      rw [hb] at hm
      obtain ⟨t, ht⟩ := hm
      have hs : s = mid := (congrArg Prod.fst (hc.injective ht)).symm
      subst s
      exact Set.mem_singleton _
    · rintro p rfl
      exact ⟨⟨mid, rfl⟩, hyb⟩
  have hxa : x ∈ a.interior ∩ b.interior := by
    have hxc : x ∈ Set.range c := ⟨(mid, mid), h0⟩
    have hxm : x ∉ marks := fun hm ↦ Set.disjoint_left.mp hcm hxc hm
    have hxa : x ∈ a.1 := by
      have hm : x ∈ a.1 ∩ Set.range c := by rw [ha]; exact ⟨mid, h0⟩
      exact hm.1
    have hxb : x ∈ b.1 := by
      have hm : x ∈ b.1 ∩ Set.range c := by rw [hb]; exact ⟨mid, h0⟩
      exact hm.1
    exact ⟨⟨hxa, hxm⟩, hxb, hxm⟩
  let e : {p : Space // p ∈ Set.range row ∩ b.interior} ↪
      {p : Space // p ∈ a.interior ∩ b.interior} := {
    toFun _ := ⟨x, hxa⟩
    inj' := by
      intro p q _
      apply Subtype.ext
      have hp : p.1 = y := Set.mem_singleton_iff.mp (by rw [← hcross]; exact p.2)
      have hq : q.1 = y := Set.mem_singleton_iff.mp (by rw [← hcross]; exact q.2)
      exact hp.trans hq.symm }
  exact ⟨⟨row, translatedRow_injective hc, hrowc.trans hcO, hrowm,
    hrowa, y, hcross, hxa, e, fun _ ↦ rfl⟩⟩

theorem CutData.exists_retained_translation {β : Arc} {w : SegmentWitness β.1}
    {a : ProperArc} (D : CutData w a) (hf : FiniteCrossings a.toArc β)
    {x : Space} (hx : x ∈ D.retained) {O : Set Space} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ P : TranslationPiece D.raw.toArc β x O,
      ∃ e : {y : Space // y ∈ Set.range P.row ∩ β.interior} ↪
        {y : Space // y ∈ a.toArc.interior ∩ β.interior},
        ∀ y, (e y).1 = x ∧ (e y).1 ≠ w.param D.time := by
  obtain ⟨P⟩ := exists_translation_piece (D.retained_crosses hf hx) hO hxO
  let e : {y : Space // y ∈ Set.range P.row ∩ β.interior} ↪
      {y : Space // y ∈ a.toArc.interior ∩ β.interior} := {
    toFun _ := ⟨x, D.retained_subset hx⟩
    inj' := by
      intro u v _
      apply P.pairing.injective
      exact Subtype.ext ((P.pairing_exact u).trans (P.pairing_exact v).symm) }
  refine ⟨P, e, ?_⟩
  intro y
  refine ⟨rfl, ?_⟩
  intro he
  exact hx.2 (Set.mem_singleton_iff.mpr he)

end Topo.MarkedSphere.HatcherSurgery
