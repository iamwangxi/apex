import Topo.ClassicalInputs
import Mathlib.Data.Set.Card

/-!
# Local crossing control for RealArcFlagness

`BigonSurgeryWithSpectators` is an explicit classical LOCAL disk-move
parameter. It has no class-compatibility, essentiality, or simultaneous
realization hypothesis/conclusion. Spectators are an embedded finite family
avoiding the stationary side. The crossing injections expose the
additional geometric content absent from C5d. See the dependency ledger
-/

noncomputable section
open Set Topology Classical

namespace Topo.ClassicalInputs
open MarkedSphere

/-- Count actual interior crossings, not an infimum over representatives. -/
def crossingCount (a b : Arc) : ℕ := (a.interior ∩ b.interior).ncard

/-- A local disk move pairs each surviving/new spectator crossing with a
DIFFERENT old crossing. Finiteness is required separately. -/
def CrossingEmbeds (a' a c : Arc) : Prop :=
  Nonempty ({x : Space // x ∈ a'.interior ∩ c.interior} ↪
    {x : Space // x ∈ a.interior ∩ c.interior})

theorem CrossingEmbeds.count_le {a' a c : Arc} (h : CrossingEmbeds a' a c)
    (hf : (a.interior ∩ c.interior).Finite) :
    crossingCount a' c ≤ crossingCount a c := by
  letI := hf.to_subtype
  obtain ⟨f⟩ := h
  exact Nat.card_le_card_of_injective f f.injective

/-- A strengthened C5d, specialized to the marked sphere from the general
surface disk-move theorem. Only `a` is replaced; `b` and every `c e` are
literally the original subsets. It does NOT say that the ambient motion fixes
spectators, even though their representatives are kept stationary.

The support may be any suitable neighborhood of this ONE empty bigon.
The spectator conclusion is local crossing pairing, not finite realization. -/
def BigonSurgeryWithSpectators : Prop :=
  ∀ a b : Arc, FiniteCrossings a b → ∀ W : EmptyBigon a b,
    ∀ (E : Type) [Fintype E] (c : E → Arc),
      (∀ e, Disjoint (c e).interior b.interior) →
      (∀ e f, e ≠ f → Disjoint (c e).interior (c f).interior) →
      (∀ e, FiniteCrossings a (c e)) →
      ∀ U : Set Space, IsOpen U → W.carrier ⊆ U →
        U ∩ marks ⊆ {W.left 0, W.left 1} →
        ∃ H : AmbientIsotopy marks,
          (∀ t x, x ∉ U → H.slice t x = x) ∧
          FiniteCrossings (a.map (isotopySlice H 1)) b ∧
          crossingCount (a.map (isotopySlice H 1)) b < crossingCount a b ∧
          ∀ e, FiniteCrossings (a.map (isotopySlice H 1)) (c e) ∧
            CrossingEmbeds (a.map (isotopySlice H 1)) a (c e)

/-- C5d is included as the empty-spectator specialization, rather than silently
being used as if it had obstacle control. -/
theorem BigonSurgeryWithSpectators.toCancellation (h : BigonSurgeryWithSpectators) :
    BigonCancellation := by
  intro a b hab W U hU hWU hmarks
  obtain ⟨H, hs, hf, hn, _⟩ := h a b hab W Empty (fun e ↦ nomatch e)
    (fun e ↦ nomatch e) (fun e ↦ nomatch e) (fun e ↦ nomatch e) U hU hWU hmarks
  exact ⟨H, hs, hf, hn⟩

/-- The neighborhood requested by local cancellation always exists. -/
theorem EmptyBigon.surgery_neighborhood {a b : Arc} (W : EmptyBigon a b) :
    ∃ U : Set Space, IsOpen U ∧ W.carrier ⊆ U ∧
      U ∩ marks ⊆ {W.left 0, W.left 1} := by
  let U : Set Space := (marks \ {W.left 0, W.left 1})ᶜ
  refine ⟨U, (marks_finite.subset Set.sdiff_subset).isClosed.isOpen_compl, ?_, ?_⟩
  · intro x hx hbad
    exact hbad.2 (W.boundary_marks ⟨hx, hbad.1⟩)
  · rintro x ⟨hx, hm⟩
    by_contra hn
    exact hx ⟨hm, hn⟩

theorem CrossesAt.symm {a b : Arc} {x : Space} (h : CrossesAt a b x) :
    CrossesAt b a x := by
  obtain ⟨c, hc, hx, hm, ha, hb⟩ := h
  let flip : Rectangle ≃ₜ Rectangle := Homeomorph.prodComm _ _
  have hr : Set.range (c ∘ flip) = Set.range c := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact Set.mem_range_self (flip z)
    · rintro ⟨z, rfl⟩
      exact ⟨flip.symm z, by simp⟩
  refine ⟨c ∘ flip, hc.comp flip.isClosedEmbedding, hx, ?_, ?_, ?_⟩
  · rw [hr]; exact hm
  · rw [hr]; exact hb
  · rw [hr]; exact ha

theorem FiniteCrossings.symm {a b : Arc} (h : FiniteCrossings a b) :
    FiniteCrossings b a := by
  rw [FiniteCrossings, Set.inter_comm]
  exact ⟨h.1, fun x hx ↦ (h.2 x hx).symm⟩

theorem CrossesAt.map {a b : Arc} {x : Space} (hx : CrossesAt a b x)
    (h : FixedHomeomorph) : CrossesAt (a.map h) (b.map h) (h.1 x) := by
  obtain ⟨c, hc, he, hm, ha, hb⟩ := hx
  refine ⟨h.1 ∘ c, h.1.isClosedEmbedding.comp hc, congrArg h.1 he, ?_, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    rintro y ⟨z, rfl⟩ hy
    exact Set.disjoint_left.mp hm (Set.mem_range_self z) ((h.mem_marks _).mp hy)
  · change (h.1 '' a.1) ∩ Set.range (h.1 ∘ c) = _
    rw [Set.range_comp, ← Set.image_inter h.1.injective, ha, ← Set.range_comp]
    rfl
  · change (h.1 '' b.1) ∩ Set.range (h.1 ∘ c) = _
    rw [Set.range_comp, ← Set.image_inter h.1.injective, hb, ← Set.range_comp]
    rfl

theorem FiniteCrossings.map {a b : Arc} (hab : FiniteCrossings a b)
    (h : FixedHomeomorph) : FiniteCrossings (a.map h) (b.map h) := by
  have hi : (a.map h).interior ∩ (b.map h).interior =
      h.1 '' (a.interior ∩ b.interior) := by
    rw [← a.map_interior, ← b.map_interior, Set.image_inter h.1.injective]
  refine ⟨hi ▸ hab.1.image h.1, ?_⟩
  intro y hy
  rw [hi] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact (hab.2 x hx).map h

@[simp] theorem Arc.map_symm (a : Arc) (h : FixedHomeomorph) :
    (a.map h).map h.symm = a := by
  apply Subtype.ext
  change h.1.symm '' (h.1 '' a.1) = a.1
  rw [Set.image_image]
  simp

/-- C1 on a SINGLE arc does not assume any simultaneous realization. -/
theorem tame_arc (ht : RelativeTameness) (a : Arc) :
    ∃ H : AmbientIsotopy marks, OctahedralPL (a.map (isotopySlice H 1)).1 := by
  let G : ArcSystem Unit := {
    arc := fun _ ↦ a
    vertices := Finset.univ
    endpoints_mem := fun _ ↦ Finset.subset_univ _
    disjoint := fun e f hef ↦ False.elim (hef (Subsingleton.elim e f)) }
  obtain ⟨H, hH⟩ := ht Unit G
  exact ⟨H, hH ()⟩

/-- General position with the ORIGINAL graph held fixed. Tame the graph and
arc independently, apply C5 graph general position, then pull only the moving
arc back by the inverse graph-taming motion. -/
theorem graph_general_position (ht : RelativeTameness) (hg : GraphGeneralPosition)
    {E : Type} [Fintype E] (G : ArcSystem E) (a : Arc) :
    ∃ a' : Arc, AmbientIsotopic marks a.1 a'.1 ∧
      ∀ e, FiniteCrossings a' (G.arc e) := by
  obtain ⟨J, hJ⟩ := ht E G
  obtain ⟨K, hK⟩ := tame_arc ht a
  obtain ⟨L, hL⟩ := hg E (G.map (isotopySlice J 1)) hJ
    (a.map (isotopySlice K 1)) hK
  let b := (a.map (isotopySlice K 1)).map (isotopySlice L 1)
  let a' := b.map (isotopySlice J.symm 1)
  refine ⟨a', ?_, ?_⟩
  · exact (AmbientIsotopic.trans (show AmbientIsotopic marks a.1
        (a.map (isotopySlice K 1)).1 from ⟨K, rfl⟩)
        (show AmbientIsotopic marks (a.map (isotopySlice K 1)).1 b.1 from ⟨L, rfl⟩)).trans
      (show AmbientIsotopic marks b.1 a'.1 from ⟨J.symm, rfl⟩)
  · intro e
    have hf := ((hL e).symm).map (isotopySlice J.symm 1)
    change FiniteCrossings a' (((G.arc e).map (isotopySlice J 1)).map
      (isotopySlice J 1).symm) at hf
    simpa only [Arc.map_symm] using hf

end Topo.ClassicalInputs
