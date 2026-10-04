import Topo.MaximalSimpleArcBoundaries

/-! Rotation-system tools for small saturated regions of simple sphere graphs. -/

noncomputable section
open Set Topology

namespace Topo.SaturatedRegionRotation
open MarkedSphere ClassicalInputs RealRibbon ArcFaceSmallRegions SimpleGraphRegionDegree
attribute [local instance] Classical.propDecidable

variable {E F : Type} [Fintype E] [Fintype F] [Nonempty F]
    {G : ArcSystem E} {N : RegularNeighborhood G} (P : PlanarComplement N F)

def faceOrigins (f : F) : Finset Mark := (faceDarts P f).image P.ribbon.origin

omit [Fintype E] in
theorem flip_flip (d : E × Bool) : Budget.Map.flip (Budget.Map.flip d) = d := by
  rcases d with ⟨e, b⟩
  cases b <;> rfl

theorem next_origin (d : E × Bool) :
    P.ribbon.origin (P.ribbon.facePerm d) = P.ribbon.origin (Budget.Map.flip d) :=
  P.ribbon_rotation_origin (Budget.Map.flip d)

theorem next_mem_face {f : F} {d : E × Bool} (hd : d ∈ faceDarts P f) :
    P.ribbon.facePerm d ∈ faceDarts P f := by
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, (P.ribbon_side_cycle d).trans (Finset.mem_filter.mp hd).2⟩

theorem dart_endpoints_in_face {f : F} {d : E × Bool} (hd : d ∈ faceDarts P f) :
    P.ribbon.ends d.1 ⊆ faceOrigins P f := by
  rw [ends_eq_origins P.ribbon d]
  intro v hv
  rcases Finset.mem_insert.mp hv with hv | hv
  · exact Finset.mem_image.mpr ⟨d, hd, hv.symm⟩
  · exact Finset.mem_image.mpr ⟨P.ribbon.facePerm d, next_mem_face P hd,
      (next_origin P d).trans (Finset.mem_singleton.mp hv).symm⟩

theorem face_origins_eq_frontier
    (hG : G.vertices = usedMarks G Finset.univ) (H : G.OpenEdgeLocalFlatness) (f : F) :
    faceOrigins P f = frontierMarks P f := by
  ext v
  constructor
  · rintro hv
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [P.face_frontier_eq_edges hG H]
    have he : d.1 ∈ P.faceEdges f := by
      rw [faceEdges_eq_image P]
      exact Finset.mem_image_of_mem Prod.fst hd
    refine Set.mem_iUnion₂.mpr ⟨d.1, he, ?_⟩
    apply (mem_endpoints _ _).mp
    change P.ribbon.origin d ∈ (G.arc d.1).ends
    rw [← P.ribbon_ends]
    exact P.origin_mem_ends d
  · intro hv
    have hx := (Finset.mem_filter.mp hv).2
    rw [P.face_frontier_eq_edges hG H] at hx
    obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp hx
    have hend : v ∈ P.ribbon.ends e := by rw [P.ribbon_ends]; exact (mem_endpoints _ _).mpr hxe
    obtain ⟨c, hc⟩ : ∃ c, P.side (e, c) = f := by
      rcases (P.mem_faceEdges f e).mp he with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    exact dart_endpoints_in_face P (d := (e, c))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩) hend

theorem origin_ne_flip (hl : ∀ e, ¬ P.ribbon.Loop e) (d : E × Bool) :
    P.ribbon.origin d ≠ P.ribbon.origin (Budget.Map.flip d) := by
  rcases d with ⟨e, b⟩
  have he := hl e
  change P.ribbon.tail e ≠ P.ribbon.head e at he
  cases b
  · simpa [Budget.Map.origin, Budget.Map.flip] using he
  · simpa [Budget.Map.origin, Budget.Map.flip] using (Ne.symm he)

omit [Fintype E] in
theorem same_edge_cases (d e : E × Bool) (he : e.1 = d.1) :
    e = d ∨ e = Budget.Map.flip d := by
  rcases d with ⟨i, b⟩
  rcases e with ⟨j, c⟩
  dsimp at he
  subst j
  cases b <;> cases c <;> simp [Budget.Map.flip]

theorem dart_ext (hl : ∀ e, ¬ P.ribbon.Loop e) (hi : Function.Injective P.ribbon.ends)
    (d e : E × Bool) (ho : P.ribbon.origin d = P.ribbon.origin e)
    (ht : P.ribbon.origin (Budget.Map.flip d) = P.ribbon.origin (Budget.Map.flip e)) : d = e := by
  have he : e.1 = d.1 := by
    apply hi
    rw [ends_eq_origins P.ribbon d, ends_eq_origins P.ribbon e, ho, ht]
  rcases same_edge_cases e d he.symm with heq | heq
  · exact heq
  · exact False.elim (origin_ne_flip P hl e (by rw [← heq]; exact ho.symm))

/-- A region closed under edge reversal would be an entire closed incidence
component. With all six marks used it cannot have at most three origins. -/
theorem exists_one_sided_dart
    (hG : G.vertices = usedMarks G Finset.univ)
    (hu : P.ribbon.used Finset.univ = (Finset.univ : Finset Mark))
    (f : F) (hc : (faceOrigins P f).card ≤ 3) :
    ∃ d ∈ faceDarts P f, Budget.Map.flip d ∉ faceDarts P f := by
  by_contra hn
  push Not at hn
  have hrot {d : E × Bool} (hd : d ∈ faceDarts P f) : P.rotation d ∈ faceDarts P f := by
    have h := next_mem_face P (hn d hd)
    change P.rotation (Budget.Map.flip (Budget.Map.flip d)) ∈ faceDarts P f at h
    simpa only [flip_flip] using h
  have horbit {d e : E × Bool} (hd : d ∈ faceDarts P f)
      (ho : P.ribbon.origin d = P.ribbon.origin e) : e ∈ faceDarts P f := by
    obtain ⟨n, _, he⟩ := P.ribbon_vertex_cycle d e ho
    have hpow (n : ℕ) : (P.rotation ^ n) d ∈ faceDarts P f := by
      induction n with
      | zero => exact hd
      | succ n ih => simpa only [pow_succ', Equiv.Perm.mul_apply] using hrot ih
    exact he ▸ hpow n
  have hedge {v : Mark} (hv : v ∈ faceOrigins P f) {e : E}
      (he : v ∈ P.ribbon.ends e) : ∃ c, (e, c) ∈ faceDarts P f := by
    obtain ⟨d, hd, ho⟩ := Finset.mem_image.mp hv
    rw [Budget.Map.ends] at he
    rcases Finset.mem_insert.mp he with he | he
    · exact ⟨false, horbit hd (ho.trans he)⟩
    · exact ⟨true, horbit hd (ho.trans (Finset.mem_singleton.mp he))⟩
  have hsides {e : E} (he : ∃ c, (e, c) ∈ faceDarts P f) (c : Bool) : P.side (e, c) = f := by
    obtain ⟨b, hb⟩ := he
    have hbf := hn (e, b) hb
    cases b <;> cases c <;> first
      | exact (Finset.mem_filter.mp hb).2
      | simpa [Budget.Map.flip] using (Finset.mem_filter.mp hbf).2
  let R : Budget.Atom E F → Prop
    | .mark v => v ∈ faceOrigins P f
    | .edge e => ∃ c, (e, c) ∈ faceDarts P f
    | .face g => g = f
  have hclosed (a : Budget.Atom E F) (ha : R a) (b : Budget.Atom E F)
      (hab : P.ribbon.adj a b) : R b := by
    cases a with
    | mark v =>
      cases b with
      | mark w => simp [Budget.Map.adj, Budget.Map.directed] at hab
      | edge e =>
        exact hedge ha (by simpa [Budget.Map.adj, Budget.Map.directed] using hab)
      | face g =>
        have h : v ∉ P.ribbon.used Finset.univ ∧ P.ribbon.unusedFace v = g := by
          simpa [Budget.Map.adj, Budget.Map.directed] using hab
        exact False.elim (h.1 (hu.symm ▸ Finset.mem_univ v))
    | edge e =>
      cases b with
      | edge j => simp [Budget.Map.adj, Budget.Map.directed] at hab
      | mark v =>
        have he : v ∈ P.ribbon.ends e := by simpa [Budget.Map.adj, Budget.Map.directed] using hab
        obtain ⟨c, hc⟩ := ha
        exact dart_endpoints_in_face P hc he
      | face g =>
        have hg : P.side (e, false) = g ∨ P.side (e, true) = g := by
          simpa [Budget.Map.adj, Budget.Map.directed, PlanarComplement.ribbon] using hab
        change g = f
        rcases hg with hg | hg
        · exact hg.symm.trans (hsides ha false)
        · exact hg.symm.trans (hsides ha true)
    | face g =>
      change g = f at ha
      subst g
      cases b with
      | face j => simp [Budget.Map.adj, Budget.Map.directed] at hab
      | mark v =>
        have h : v ∉ P.ribbon.used Finset.univ ∧ P.ribbon.unusedFace v = f := by
          simpa [Budget.Map.adj, Budget.Map.directed] using hab
        exact False.elim (h.1 (hu.symm ▸ Finset.mem_univ v))
      | edge e =>
        have he : P.side (e, false) = f ∨ P.side (e, true) = f := by
          simpa [Budget.Map.adj, Budget.Map.directed, PlanarComplement.ribbon] using hab
        rcases he with he | he
        · exact ⟨false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
        · exact ⟨true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
  have hall (a : Budget.Atom E F) : R a := by
    have hpath := (P.ribbon_connected hG).2 (.face f) (Finset.mem_univ _) a (Finset.mem_univ _)
    have hstart : R (.face f) := rfl
    induction hpath with
    | refl => exact hstart
    | tail _ h ih => exact hclosed _ ih _ h.2.2
  have hC : faceOrigins P f = Finset.univ := Finset.eq_univ_of_forall (fun v ↦ hall (.mark v))
  rw [hC] at hc
  norm_num at hc

theorem next_ne_self (hl : ∀ e, ¬ P.ribbon.Loop e) (d : E × Bool) :
    P.ribbon.facePerm d ≠ d := by
  intro he
  have ho := next_origin P d
  rw [he] at ho
  exact origin_ne_flip P hl d ho

theorem next_same_edge_flip (hl : ∀ e, ¬ P.ribbon.Loop e) (d : E × Bool)
    (he : (P.ribbon.facePerm d).1 = d.1) : P.ribbon.facePerm d = Budget.Map.flip d := by
  rcases same_edge_cases d (P.ribbon.facePerm d) he with h | h
  · exact False.elim (next_ne_self P hl d h)
  · exact h

/-- A one-sided dart and its successor already supply three distinct
origins. Thus a region with at most three origins has exactly three. -/
theorem face_origins_card_three
    (hG : G.vertices = usedMarks G Finset.univ)
    (hu : P.ribbon.used Finset.univ = (Finset.univ : Finset Mark))
    (hl : ∀ e, ¬ P.ribbon.Loop e) (hi : Function.Injective P.ribbon.ends)
    (f : F) (hc : (faceOrigins P f).card ≤ 3) : (faceOrigins P f).card = 3 := by
  obtain ⟨d, hd, hflip⟩ := exists_one_sided_dart P hG hu f hc
  let a := P.ribbon.origin d
  let b := P.ribbon.origin (Budget.Map.flip d)
  let c := P.ribbon.origin (Budget.Map.flip (P.ribbon.facePerm d))
  have ha : a ∈ faceOrigins P f := Finset.mem_image.mpr ⟨d, hd, rfl⟩
  have hb : b ∈ faceOrigins P f := dart_endpoints_in_face P hd (P.origin_mem_ends (Budget.Map.flip d))
  have hc' : c ∈ faceOrigins P f := dart_endpoints_in_face P (next_mem_face P hd)
    (P.origin_mem_ends (Budget.Map.flip (P.ribbon.facePerm d)))
  have hab : a ≠ b := origin_ne_flip P hl d
  have hbc : b ≠ c := by
    have h := origin_ne_flip P hl (P.ribbon.facePerm d)
    rwa [next_origin P d] at h
  have hac : a ≠ c := by
    intro h
    have he : (P.ribbon.facePerm d).1 = d.1 := by
      apply hi
      rw [ends_eq_origins P.ribbon (P.ribbon.facePerm d), ends_eq_origins P.ribbon d,
        next_origin P d]
      change ({b, c} : Finset Mark) = {a, b}
      rw [← h]
      exact Finset.pair_comm _ _
    have hp := next_same_edge_flip P hl d he
    exact hflip (hp ▸ next_mem_face P hd)
  have hsub : ({a, b, c} : Finset Mark) ⊆ faceOrigins P f := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨ha, hb, hc'⟩
  have hcard := Finset.card_le_card hsub
  have hthree : ({a, b, c} : Finset Mark).card = 3 := by simp [hab, hac, hbc]
  omega

/-- Endpoint saturation supplies a second incident edge at each corner,
so a face walk cannot immediately reverse its preceding edge. -/
theorem no_backtrack
    (hl : ∀ e, ¬ P.ribbon.Loop e) (f : F) (hc : (faceOrigins P f).card = 3)
    (hs : ∀ a ∈ faceOrigins P f, ∀ b ∈ faceOrigins P f, a ≠ b →
      ∃ e, P.ribbon.ends e = {a, b})
    (d : E × Bool) (hd : d ∈ faceDarts P f) : (P.ribbon.facePerm d).1 ≠ d.1 := by
  obtain ⟨u, hu, hune⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (P.ribbon.ends d.1).card < (faceOrigins P f).card by rw [P.ribbon.ends_card (hl d.1), hc]; decide)
  have hv := dart_endpoints_in_face P hd (P.origin_mem_ends (Budget.Map.flip d))
  have hneq : P.ribbon.origin (Budget.Map.flip d) ≠ u := by
    intro h
    exact hune (h ▸ P.origin_mem_ends (Budget.Map.flip d))
  obtain ⟨j, hj⟩ := hs _ hv u hu hneq
  have hjne : j ≠ d.1 := by
    intro he
    have hum : u ∈ P.ribbon.ends j := by rw [hj]; simp
    exact hune (he ▸ hum)
  have hex : ∃ b : Bool, P.ribbon.origin (Budget.Map.flip d) = P.ribbon.origin (j, b) := by
    have hvj : P.ribbon.origin (Budget.Map.flip d) ∈ P.ribbon.ends j := by rw [hj]; simp
    simp only [Budget.Map.ends, Finset.mem_insert, Finset.mem_singleton] at hvj
    rcases hvj with hvj | hvj
    · exact ⟨false, hvj⟩
    · exact ⟨true, hvj⟩
  obtain ⟨b, hb⟩ := hex
  intro he
  have hp := next_same_edge_flip P hl d he
  exact P.rotation_ne_self_of_other (Budget.Map.flip d) (j, b)
    (fun h ↦ hjne (congrArg Prod.fst h).symm) hb hp

end Topo.SaturatedRegionRotation
