import Topo.ArcCrossingControl

/-!
# Finite simultaneous and relative realization

The finite recursion and its termination are proved here, using actual counts
of transverse intersections with an unchanged obstacle graph. The only extra
classical parameter beyond C1/C5 is the local crossing-pairing disk move.
-/

noncomputable section
open Set Topology Classical

namespace Topo.ClassicalInputs
open MarkedSphere

/-- Two specified representatives have disjoint representatives in their
ambient-isotopy classes. This also works for nonessential obstacle arcs. -/
def Disjointable (a b : Arc) : Prop :=
  ∃ a' b' : Arc, AmbientIsotopic marks a.1 a'.1 ∧
    AmbientIsotopic marks b.1 b'.1 ∧ Disjoint a'.interior b'.interior

theorem Disjointable.change_left {a a' b : Arc} (h : Disjointable a b)
    (hi : AmbientIsotopic marks a.1 a'.1) : Disjointable a' b := by
  obtain ⟨c, d, hc, hd, hcd⟩ := h
  exact ⟨c, d, hi.symm.trans hc, hd, hcd⟩

theorem disjointable_of_classes {v w : MarkedSphere.Vertex} (a b : EssentialArc)
    (ha : classOf a = v) (hb : classOf b = w) (h : InteriorDisjoint v w) :
    Disjointable a.1 b.1 := by
  obtain ⟨c, d, hc, hd, hcd⟩ := h
  exact ⟨c.1, d.1, (classOf_eq_iff a c).mp (ha.trans hc.symm),
    (classOf_eq_iff b d).mp (hb.trans hd.symm), hcd⟩

/-- Sum over OBSTACLE LABELS; no union cardinality accidentally identifies
crossings at different labels. Since the obstacle interiors are disjoint,
this is also the geometric total number of interior intersections. -/
def ArcSystem.totalCrossings {E : Type} [Fintype E] (G : ArcSystem E) (a : Arc) : ℕ :=
  ∑ e, crossingCount a (G.arc e)

/-- One local move gives strict TOTAL descent. All obstacles stay unchanged.
No fixed-spectator assertion about the ambient isotopy is used. -/
theorem ArcSystem.crossing_descent (hc : BigonCriterion)
    (hs : BigonSurgeryWithSpectators) {E : Type} [Fintype E]
    (G : ArcSystem E) (a : Arc) (hf : ∀ e, FiniteCrossings a (G.arc e))
    (hd : ∀ e, Disjointable a (G.arc e))
    (hn : ¬ ∀ e, Disjoint a.interior (G.arc e).interior) :
    ∃ a' : Arc, AmbientIsotopic marks a.1 a'.1 ∧
      (∀ e, FiniteCrossings a' (G.arc e)) ∧
      (∀ e, crossingCount a' (G.arc e) ≤ crossingCount a (G.arc e)) ∧
      G.totalCrossings a' < G.totalCrossings a := by
  obtain ⟨e, he⟩ := not_forall.mp hn
  have hne : (a.interior ∩ (G.arc e).interior).Nonempty := by
    by_contra hn'
    apply he
    exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hn')
  obtain ⟨W⟩ := hc a (G.arc e) (hf e) (hd e) hne
  obtain ⟨U, hU, hWU, hmarks⟩ := W.surgery_neighborhood
  let c : {f : E // f ≠ e} → Arc := fun f ↦ G.arc f.1
  obtain ⟨H, _, htarget, hlt, hspec⟩ := hs a (G.arc e) (hf e) W
    {f : E // f ≠ e} c (fun f ↦ G.disjoint f.1 e f.2)
    (fun f g hfg ↦ G.disjoint f.1 g.1 (fun heq ↦ hfg (Subtype.ext heq)))
    (fun f ↦ hf f.1) U hU hWU hmarks
  let a' := a.map (isotopySlice H 1)
  have hfinite : ∀ f, FiniteCrossings a' (G.arc f) := by
    intro f
    by_cases heq : f = e
    · simpa only [heq] using htarget
    · exact (hspec ⟨f, heq⟩).1
  have hle : ∀ f, crossingCount a' (G.arc f) ≤ crossingCount a (G.arc f) := by
    intro f
    by_cases heq : f = e
    · simpa only [heq] using hlt.le
    · exact (hspec ⟨f, heq⟩).2.count_le (hf f).1
  refine ⟨a', ⟨H, rfl⟩, hfinite, hle, ?_⟩
  exact Finset.sum_lt_sum (fun f _ ↦ hle f) ⟨e, Finset.mem_univ e, hlt⟩

/-- Strong induction on the natural-valued sum terminates the cancellation
process. General position, isotopy class, and each obstacle are retained. -/
theorem ArcSystem.remove_crossings (hc : BigonCriterion)
    (hs : BigonSurgeryWithSpectators) {E : Type} [Fintype E]
    (G : ArcSystem E) (a : Arc) (hf : ∀ e, FiniteCrossings a (G.arc e))
    (hd : ∀ e, Disjointable a (G.arc e)) :
    ∃ a' : Arc, AmbientIsotopic marks a.1 a'.1 ∧
      ∀ e, Disjoint a'.interior (G.arc e).interior := by
  have solve : ∀ n : ℕ, ∀ b : Arc, G.totalCrossings b = n →
      (∀ e, FiniteCrossings b (G.arc e)) → (∀ e, Disjointable b (G.arc e)) →
      ∃ b' : Arc, AmbientIsotopic marks b.1 b'.1 ∧
        ∀ e, Disjoint b'.interior (G.arc e).interior := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro b hn hfinite hdisjointable
      by_cases hdone : ∀ e, Disjoint b.interior (G.arc e).interior
      · exact ⟨b, AmbientIsotopic.refl marks b.1, hdone⟩
      obtain ⟨b', hi, hf', _, hlt⟩ := G.crossing_descent hc hs b hfinite hdisjointable hdone
      obtain ⟨b'', hii, hfinal⟩ := ih (G.totalCrossings b') (by simpa only [hn] using hlt)
        b' rfl hf' (fun e ↦ (hdisjointable e).change_left hi)
      exact ⟨b'', hi.trans hii, hfinal⟩
  exact solve (G.totalCrossings a) a rfl hf hd

/-- A single arc can be moved off an arbitrarily specified finite obstacle
system, whose original representatives are not changed or reselected. -/
theorem ArcSystem.disjoin (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (hc : BigonCriterion) (hs : BigonSurgeryWithSpectators)
    {E : Type} [Fintype E] (G : ArcSystem E) (a : Arc)
    (hd : ∀ e, Disjointable a (G.arc e)) :
    ∃ a' : Arc, AmbientIsotopic marks a.1 a'.1 ∧
      ∀ e, Disjoint a'.interior (G.arc e).interior := by
  obtain ⟨b, hi, hf⟩ := graph_general_position ht hg G a
  obtain ⟨a', hii, hfinal⟩ := G.remove_crossings hc hs b hf
    (fun e ↦ (hd e).change_left hi)
  exact ⟨a', hi.trans hii, hfinal⟩

/-- Essentiality and the actual quotient class survive every move. -/
theorem ArcSystem.disjoin_essential (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (hc : BigonCriterion) (hs : BigonSurgeryWithSpectators)
    {E : Type} [Fintype E] (G : ArcSystem E) (a : EssentialArc)
    (hd : ∀ e, Disjointable a.1 (G.arc e)) :
    ∃ a' : EssentialArc, classOf a' = classOf a ∧
      ∀ e, Disjoint a'.1.interior (G.arc e).interior := by
  obtain ⟨b, hi, hb⟩ := G.disjoin ht hg hc hs a.1 hd
  let b' : EssentialArc := ⟨b, (isotopic_essential hi).mp a.2⟩
  exact ⟨b', ((classOf_eq_iff a b').mpr hi).symm, hb⟩

/-- Add a disjoint family to an unchanged obstacle graph. This is just a
construction from already realized representatives, not a geometric input. -/
def ArcSystem.append {E : Type} [Fintype E] (G : ArcSystem E)
    (s : Finset MarkedSphere.Vertex) (r : MarkedSphere.Vertex → EssentialArc)
    (hr : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → Disjoint (r v).1.interior (r w).1.interior)
    (ho : ∀ v ∈ s, ∀ e, Disjoint (r v).1.interior (G.arc e).interior) :
    ArcSystem (E ⊕ {v : MarkedSphere.Vertex // v ∈ s}) where
  arc := Sum.elim G.arc (fun v ↦ (r v.1).1)
  vertices := Finset.univ
  endpoints_mem _ := Finset.subset_univ _
  disjoint := by
    intro e f hne
    cases e with
    | inl e =>
      cases f with
      | inl f => exact G.disjoint e f (fun h ↦ hne (congrArg Sum.inl h))
      | inr f => exact (ho f.1 f.2 e).symm
    | inr e =>
      cases f with
      | inl f => exact ho e.1 e.2 f
      | inr f => exact hr e.1 e.2 f.1 f.2 (fun h ↦ hne (congrArg Sum.inr (Subtype.ext h)))

/-- Finset induction: after realizing the old vertices, add ONE new vertex
using total-intersection descent against the obstacle graph plus old arcs.
The supplied graph `G` is literally unchanged at every induction step. -/
theorem realize_finset_relative (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (hc : BigonCriterion) (hs : BigonSurgeryWithSpectators)
    {E : Type} [Fintype E] (G : ArcSystem E) (s : Finset MarkedSphere.Vertex)
    (hpair : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → InteriorDisjoint v w)
    (hobs : ∀ v ∈ s, ∀ e, Disjointable v.rep.1 (G.arc e)) :
    ∃ r : MarkedSphere.Vertex → EssentialArc,
      (∀ v ∈ s, classOf (r v) = v) ∧
      (∀ v ∈ s, ∀ w ∈ s, v ≠ w → Disjoint (r v).1.interior (r w).1.interior) ∧
      ∀ v ∈ s, ∀ e, Disjoint (r v).1.interior (G.arc e).interior := by
  induction s using Finset.induction_on with
  | empty => exact ⟨MarkedSphere.Vertex.rep, by simp, by simp, by simp⟩
  | @insert v s hvs ih =>
    obtain ⟨r, hr, hd, ho⟩ := ih
      (fun a ha b hb hab ↦ hpair a (Finset.mem_insert_of_mem ha)
        b (Finset.mem_insert_of_mem hb) hab)
      (fun a ha ↦ hobs a (Finset.mem_insert_of_mem ha))
    let G' := G.append s r hd ho
    have hcompat : ∀ e, Disjointable v.rep.1 (G'.arc e) := by
      intro e
      cases e with
      | inl e => exact hobs v (Finset.mem_insert_self v s) e
      | inr w =>
        exact disjointable_of_classes v.rep (r w.1) v.rep_class (hr w.1 w.2)
          (hpair v (Finset.mem_insert_self v s) w.1 (Finset.mem_insert_of_mem w.2)
            (fun he ↦ hvs (he.symm ▸ w.2)))
    obtain ⟨a, ha, had⟩ := G'.disjoin_essential ht hg hc hs v.rep hcompat
    have hac : classOf a = v := ha.trans v.rep_class
    let r' : MarkedSphere.Vertex → EssentialArc := fun w ↦ if w = v then a else r w
    have hr' : ∀ w ∈ insert v s, classOf (r' w) = w := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · simpa [r'] using hac
      · have hwv : w ≠ v := fun he ↦ hvs (he ▸ hw)
        simpa [r', hwv] using hr w hw
    refine ⟨r', hr', ?_, ?_⟩
    · intro w hw z hz hwz
      rcases Finset.mem_insert.mp hw with hwe | hw
      · subst w
        have hzv : z ≠ v := hwz.symm
        have hzs : z ∈ s := (Finset.mem_insert.mp hz).resolve_left hzv
        simpa [r', hzv, G', ArcSystem.append] using had (Sum.inr ⟨z, hzs⟩)
      · have hwv : w ≠ v := fun he ↦ hvs (he ▸ hw)
        rcases Finset.mem_insert.mp hz with hze | hz
        · subst z
          simpa [r', hwv, G', ArcSystem.append] using (had (Sum.inr ⟨w, hw⟩)).symm
        · have hzv : z ≠ v := fun he ↦ hvs (he ▸ hz)
          simpa [r', hwv, hzv] using hd w hw z hz hwz
    · intro w hw e
      rcases Finset.mem_insert.mp hw with rfl | hw
      · simpa [r', G', ArcSystem.append] using had (Sum.inl e)
      · have hwv : w ≠ v := fun he ↦ hvs (he ▸ hw)
        simpa [r', hwv] using ho w hw e

end Topo.ClassicalInputs
