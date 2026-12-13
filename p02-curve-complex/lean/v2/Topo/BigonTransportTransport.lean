import Topo.ArcCrossingControl

/-!
Transport and domain checks for the BigonTransport local surgery problem.
These results do not construct a local surgery. In particular, simultaneous
taming below concerns the stationary family only, not the moving arc.
-/

noncomputable section
open Set Topology

namespace Topo.BigonTransport
open MarkedSphere ClassicalInputs

variable {E : Type} [Fintype E]

/-- The stationary side and spectators are a legitimate marked arc system. -/
def stationarySystem (b : Arc) (c : E → Arc)
    (hb : ∀ e, Disjoint (c e).interior b.interior)
    (hc : ∀ e f, e ≠ f → Disjoint (c e).interior (c f).interior) :
    ArcSystem (Option E) where
  arc := fun e ↦ e.elim b c
  vertices := Finset.univ
  endpoints_mem := fun _ ↦ Finset.subset_univ _
  disjoint := by
    intro e f hef
    cases e with
    | none =>
      cases f with
      | none => exact False.elim (hef rfl)
      | some f => exact (hb f).symm
    | some e =>
      cases f with
      | none => exact hb e
      | some f => exact hc e f (fun he ↦ hef (congrArg some he))

omit [Fintype E] in
/-- C1 legitimately tames b and every spectator by the same motion. -/
theorem tame_stationary_family [Finite E] (ht : RelativeTameness) (b : Arc) (c : E → Arc)
    (hb : ∀ e, Disjoint (c e).interior b.interior)
    (hc : ∀ e f, e ≠ f → Disjoint (c e).interior (c f).interior) :
    ∃ H : AmbientIsotopy marks,
      OctahedralPL (b.map (isotopySlice H 1)).1 ∧
      ∀ e, OctahedralPL ((c e).map (isotopySlice H 1)).1 := by
  let := Fintype.ofFinite E
  obtain ⟨H, hH⟩ := ht (Option E) (stationarySystem b c hb hc)
  exact ⟨H, hH none, fun e ↦ hH (some e)⟩

/-- No original marked arc system can contain two distinct labels for the
two sides of a given empty bigon. Subdivision is required before graph taming. -/
theorem bigon_sides_not_system_edges {a b : Arc} (W : EmptyBigon a b)
    (G : ArcSystem E) (e f : E) (hef : e ≠ f)
    (he : G.arc e = a) (hf : G.arc f = b) : False := by
  have hd := G.disjoint e f hef
  rw [he, hf] at hd
  exact Set.disjoint_left.mp hd W.crossing_corner.1 W.crossing_corner.2

theorem bigon_crossing_corner_not_marked {a b : Arc} (W : EmptyBigon a b) :
    W.left 0 ∉ marks := W.crossing_corner.1.2

/-- The left boundary parametrization cannot itself be a marked segment
parametrization: its initial endpoint is an unmarked crossing. -/
theorem bigon_left_not_marked_segment {a b : Arc} (W : EmptyBigon a b)
    (w : SegmentWitness (Set.range W.left)) : w.param ≠ W.left := by
  intro he
  have hs : W.left 0 = mark w.first := (congrFun he 0).symm.trans w.start
  exact bigon_crossing_corner_not_marked W (hs ▸ Set.mem_range_self w.first)

/-- Finite crossings really have positive count when a bigon is supplied. -/
theorem bigon_crossingCount_pos {a b : Arc} (hab : FiniteCrossings a b)
    (W : EmptyBigon a b) : 0 < crossingCount a b :=
  (Set.ncard_pos hab.1).mpr ⟨W.left 0, W.crossing_corner⟩

theorem mapped_crossing_set (a b : Arc) (h : FixedHomeomorph) :
    (a.map h).interior ∩ (b.map h).interior =
      h.1 '' (a.interior ∩ b.interior) := by
  rw [← a.map_interior, ← b.map_interior, Set.image_inter h.1.injective]

/-- Actual crossing points are transported bijectively, also for loops and
arcs with shared marked endpoints. -/
def crossingEquiv (a b : Arc) (h : FixedHomeomorph) :
    {x : Space // x ∈ a.interior ∩ b.interior} ≃
      {x : Space // x ∈ (a.map h).interior ∩ (b.map h).interior} :=
  (h.1.toEquiv.image (a.interior ∩ b.interior)).trans
    (Set.equivOfEq (mapped_crossing_set a b h).symm)

theorem crossingCount_map (a b : Arc) (h : FixedHomeomorph) :
    crossingCount (a.map h) (b.map h) = crossingCount a b := by
  unfold crossingCount
  rw [mapped_crossing_set, Set.ncard_image_of_injective _ h.1.injective]

theorem crossingEmbeds_map {a' a c : Arc} (h : FixedHomeomorph)
    (he : CrossingEmbeds a' a c) :
    CrossingEmbeds (a'.map h) (a.map h) (c.map h) := by
  obtain ⟨f⟩ := he
  exact ⟨((crossingEquiv a' c h).symm.toEmbedding.trans f).trans
    (crossingEquiv a c h).toEmbedding⟩

theorem crossingEmbeds_map_iff (a' a c : Arc) (h : FixedHomeomorph) :
    CrossingEmbeds (a'.map h) (a.map h) (c.map h) ↔ CrossingEmbeds a' a c := by
  constructor
  · intro he
    have hp := crossingEmbeds_map h.symm he
    simpa only [Arc.map_symm] using hp
  · exact crossingEmbeds_map h

/-- Pull a coordinate-space motion back by conjugation, rather than by
concatenating the taming path (which would enlarge its support). -/
def pullIsotopy (h : FixedHomeomorph) (H : AmbientIsotopy marks) :
    AmbientIsotopy marks where
  slice t := (h.1.trans (H.slice t)).trans h.1.symm
  continuous := h.1.symm.continuous.comp
    (H.continuous.comp ((h.1.continuous.comp continuous_fst).prodMk continuous_snd))
  at_zero x := by simp [H.at_zero]
  fixed t x hx := by simp [H.fixed t (h.1 x) ((h.mem_marks x).mpr hx)]

theorem pullIsotopy_apply (h : FixedHomeomorph) (H : AmbientIsotopy marks)
    (t : unitInterval) (x : Space) :
    (pullIsotopy h H).slice t x = h.1.symm (H.slice t (h.1 x)) := rfl

theorem pullIsotopy_supported (h : FixedHomeomorph) (H : AmbientIsotopy marks)
    (U : Set Space)
    (hs : ∀ t x, x ∉ h.1 '' U → H.slice t x = x) :
    ∀ t x, x ∉ U → (pullIsotopy h H).slice t x = x := by
  intro t x hx
  have hhx : h.1 x ∉ h.1 '' U := by
    rintro ⟨y, hy, he⟩
    exact hx (h.1.injective he ▸ hy)
  rw [pullIsotopy_apply, hs t (h.1 x) hhx, Homeomorph.symm_apply_apply]

/-- Pulling the final moved arc back is exactly the conjugated motion. -/
theorem pullIsotopy_arc (h : FixedHomeomorph) (H : AmbientIsotopy marks)
    (a : Arc) :
    ((a.map h).map (isotopySlice H 1)).map h.symm =
      a.map (isotopySlice (pullIsotopy h H) 1) := by
  apply Subtype.ext
  change h.1.symm '' (H.slice 1 '' (h.1 '' a.1)) = _
  rw [Set.image_image, Set.image_image]
  rfl

end Topo.BigonTransport
