import Topo.SphereArcRealization
import Topo.ArcCrossingMeasure
import Topo.ClassicalInputExamples
import Mathlib.Data.Set.Finite.Lemmas

/-! Concrete preparatory geometry for Hatcher surgery. All geometric parameters
are among the existing final theorem's classical inputs. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.ClassicalInputs
open MarkedSphere

/-- Cancel an exhibited empty bigon against one edge of the fixed graph.
No disjointability assumption is necessary once the bigon is exhibited. -/
theorem ArcSystem.descent_at_emptyBigon (hs : BigonSurgeryWithSpectators)
    {E : Type} [Fintype E] (G : ArcSystem E) (a : Arc)
    (hf : ∀ e, FiniteCrossings a (G.arc e)) (e : E) (W : EmptyBigon a (G.arc e)) :
    ∃ a' : Arc, AmbientIsotopic marks a.1 a'.1 ∧
      (∀ f, FiniteCrossings a' (G.arc f)) ∧ G.totalCrossings a' < G.totalCrossings a := by
  obtain ⟨U, hU, hWU, hmarks⟩ := W.surgery_neighborhood
  let c : {f : E // f ≠ e} → Arc := fun f ↦ G.arc f.1
  obtain ⟨H, _, htarget, hlt, hspec⟩ := hs a (G.arc e) (hf e) W
    {f : E // f ≠ e} c (fun f ↦ G.disjoint f.1 e f.2)
    (fun f g hfg ↦ G.disjoint f.1 g.1 (fun he ↦ hfg (Subtype.ext he)))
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
  exact ⟨a', ⟨H, rfl⟩, hfinite,
    Finset.sum_lt_sum (fun f _ ↦ hle f) ⟨e, Finset.mem_univ e, hlt⟩⟩

/-- Minimize the total number of actual crossings in the class of the base arc,
with the whole originally supplied graph literally fixed. The result has no
empty bigon with any one of its edges. This is total minimality, not yet a
theorem about independent pairwise geometric intersection numbers. -/
theorem ArcSystem.exists_minimal_base (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (hs : BigonSurgeryWithSpectators) {E : Type} [Fintype E]
    (G : ArcSystem E) (a : Arc) :
    ∃ b : Arc, AmbientIsotopic marks a.1 b.1 ∧
      (∀ e, FiniteCrossings b (G.arc e)) ∧
      (∀ c : Arc, AmbientIsotopic marks a.1 c.1 →
        (∀ e, FiniteCrossings c (G.arc e)) → G.totalCrossings b ≤ G.totalCrossings c) ∧
      ∀ e, ¬ Nonempty (EmptyBigon b (G.arc e)) := by
  let P : ℕ → Prop := fun n ↦ ∃ b : Arc, AmbientIsotopic marks a.1 b.1 ∧
    (∀ e, FiniteCrossings b (G.arc e)) ∧ G.totalCrossings b = n
  have hex : ∃ n, P n := by
    obtain ⟨b, hi, hf⟩ := graph_general_position ht hg G a
    exact ⟨G.totalCrossings b, b, hi, hf, rfl⟩
  obtain ⟨b, hi, hf, hn⟩ := Nat.find_spec hex
  have hmin : ∀ c : Arc, AmbientIsotopic marks a.1 c.1 →
      (∀ e, FiniteCrossings c (G.arc e)) → G.totalCrossings b ≤ G.totalCrossings c := by
    intro c hci hcf
    rw [hn]
    exact Nat.find_min' hex ⟨c, hci, hcf, rfl⟩
  refine ⟨b, hi, hf, hmin, ?_⟩
  rintro e ⟨W⟩
  obtain ⟨c, hbc, hcf, hlt⟩ := G.descent_at_emptyBigon hs b hf e W
  exact (Nat.not_lt_of_ge (hmin c (hi.trans hbc) hcf)) hlt

/-- Finite transverse crossings have an actual first parameter on an oriented
non-loop base. The entire open initial segment misses every obstacle interior. -/
theorem first_crossing_of_family {E : Type} [Finite E] (c : E → Arc)
    (a : Arc) (w : SegmentWitness a.1) (hf : ∀ e, FiniteCrossings a (c e))
    (hn : (a.interior ∩ ⋃ e, (c e).interior).Nonempty) :
    ∃ t : unitInterval, ∃ e : E,
      t ≠ 0 ∧ t ≠ 1 ∧ w.param t ∈ a.interior ∩ (c e).interior ∧
      ∀ u : unitInterval, u < t → ∀ f : E, w.param u ∉ (c f).interior := by
  let C : Set Space := a.interior ∩ ⋃ e, (c e).interior
  have hC : C.Finite := by
    have he : C = ⋃ e, a.interior ∩ (c e).interior := by
      ext x
      simp [C]
    rw [he]
    exact Set.finite_iUnion (fun e ↦ (hf e).1)
  have hpre : (w.param ⁻¹' C).Finite := hC.preimage w.injective.injOn
  have hne : (w.param ⁻¹' C).Nonempty := by
    obtain ⟨x, hx⟩ := hn
    obtain ⟨t, rfl⟩ := w.image.symm ▸ hx.1.1
    exact ⟨t, hx⟩
  obtain ⟨t, ht, hleast⟩ := Set.exists_min_image (w.param ⁻¹' C) id hpre hne
  obtain ⟨e, he⟩ := Set.mem_iUnion.mp ht.2
  have ht0 : t ≠ 0 := by
    intro h
    exact ht.1.2 ⟨w.first, by simpa [h] using w.start.symm⟩
  have ht1 : t ≠ 1 := by
    intro h
    exact ht.1.2 ⟨w.last, by simpa [h] using w.finish.symm⟩
  refine ⟨t, e, ht0, ht1, ⟨ht.1, he⟩, ?_⟩
  intro u hut f huf
  have hu0 : u ≠ 0 := by
    intro h
    exact huf.2 ⟨w.first, by simpa [h] using w.start.symm⟩
  have hu1 : u ≠ 1 := by
    intro h
    exact huf.2 ⟨w.last, by simpa [h] using w.finish.symm⟩
  have hu : w.param u ∈ C :=
    ⟨⟨w.image.subset (Set.mem_range_self u), w.avoids u hu0 hu1⟩,
      Set.mem_iUnion.mpr ⟨f, huf⟩⟩
  exact (not_le_of_gt hut) (hleast u hu)

theorem ArcSystem.first_crossing {E : Type} [Fintype E] (G : ArcSystem E)
    (a : Arc) (w : SegmentWitness a.1) (hf : ∀ e, FiniteCrossings a (G.arc e))
    (hn : (a.interior ∩ ⋃ e, (G.arc e).interior).Nonempty) :
    ∃ t : unitInterval, ∃ e : E,
      t ≠ 0 ∧ t ≠ 1 ∧ w.param t ∈ a.interior ∩ (G.arc e).interior ∧
      ∀ u : unitInterval, u < t → ∀ f : E, w.param u ∉ (G.arc f).interior :=
  first_crossing_of_family G.arc a w hf hn

end Topo.ClassicalInputs

namespace Topo.MarkedSphere.FiniteSurgeryChain
open ClassicalInputs

/-- The concrete quarter arc from +e₀ to +e₁ is a usable non-loop base.
Only the already accepted arc nonseparation input supplies essentiality. -/
def baseArc (c2b : ArcNonseparation) : EssentialArc :=
  ⟨quarterArc, nonloop_essential (arcNonseparation_to_sphere c2b) quarterArc
    (quarterArc.nonloop_iff_segment.mpr ⟨quarterWitness⟩)⟩

def baseVertex (c2b : ArcNonseparation) : Vertex := classOf (baseArc c2b)

theorem baseVertex_nonloop (c2b : ArcNonseparation) : ¬ (baseVertex c2b).Loop := by
  exact quarterArc.nonloop_iff_segment.mpr ⟨quarterWitness⟩

theorem realization_nonempty (c2b : ArcNonseparation) : Nonempty A.Realization :=
  ⟨A.vertex (baseVertex c2b) (singleton_face _)⟩

/-- Simultaneous total minimality relative to the SAME supplied face witness,
without replacing any of its graph edges. -/
theorem face_minimal_base (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (hs : BigonSurgeryWithSpectators) (α : Vertex)
    (s : Finset Vertex) (hface : s ∈ A.faces) :
    ∃ r : Vertex → EssentialArc,
      (∀ v ∈ s, classOf (r v) = v) ∧
      ∃ hd : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → Disjoint (r v).1.interior (r w).1.interior,
      ∃ b : EssentialArc, classOf b = α ∧
        (∀ v ∈ s, FiniteCrossings b.1 (r v).1) ∧
        (∀ c : Arc, AmbientIsotopic marks α.rep.1.1 c.1 →
          (∀ v ∈ s, FiniteCrossings c (r v).1) →
          (obstacles s r hd).totalCrossings b.1 ≤ (obstacles s r hd).totalCrossings c) ∧
        ∀ v ∈ s, ¬ Nonempty (EmptyBigon b.1 (r v).1) := by
  obtain ⟨r, hr, hd⟩ := hface
  let G := obstacles s r hd
  obtain ⟨b, hi, hf, hmin, hnb⟩ := G.exists_minimal_base ht hg hs α.rep.1
  let b' : EssentialArc := ⟨b, (isotopic_essential hi).mp α.rep.2⟩
  refine ⟨r, hr, hd, b', ?_, ?_, ?_, ?_⟩
  · exact ((classOf_eq_iff α.rep b').mpr hi).symm.trans α.rep_class
  · intro v hv
    exact hf ⟨v, hv⟩
  · intro c hci hcf
    exact hmin c hci (fun v ↦ hcf v.1 v.2)
  · intro v hv
    exact hnb ⟨v, hv⟩

end Topo.MarkedSphere.FiniteSurgeryChain
