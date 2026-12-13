import Topo.BudgetGaps

/-! Empty-disc exclusion and the six-mark budget. All hypotheses are local
combinatorial statements; the conclusion is not a field of the model. -/

namespace Topo.Budget.Map

variable {E F : Type*} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
variable (M : Map E F)

theorem X_subset_used (q : Finset E) (r : Finset (Atom E F)) : M.X q r ⊆ M.used q :=
  M.used_mono (Finset.filter_subset _ _)

/-- Corollary 9.13, strengthened to every object gap. -/
theorem gap_clean (g : M.Gap) : M.Clean g.owner.1 g.atoms := by
  intro a ha b hb hab
  have ha' := M.X_subset_used g.owner.1 g.atoms ha
  have hb' := M.X_subset_used g.owner.1 g.atoms hb
  rcases g.owner.2 with ⟨e, he, ho⟩ | ⟨e, he, hc, ho⟩
  · change M.tail e = M.head e at he
    have hu : M.used g.owner.1 = {M.head e} := by simp [ho, ends, he]
    have ha'' : a = M.head e := by simpa [hu] using ha'
    have hb'' : b = M.head e := by simpa [hu] using hb'
    exact False.elim (hab (ha''.trans hb''.symm))
  · have hu : M.used g.owner.1 = M.ends e := by simp [ho, used_family]
    have hsub : {a, b} ⊆ M.ends e := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hu ▸ ha'
      · exact hu ▸ hb'
    have heq : {a, b} = M.ends e := Finset.eq_of_subset_of_card_le hsub
      (by rw [M.ends_card he, Finset.card_pair hab])
    rw [heq, repeatedPairs]
    exact Finset.mem_image.mpr ⟨e, by simp [he, hc], rfl⟩

theorem free_boundary (hb : M.PureBad) {g : M.Gap} (hg : M.Free g) :
    M.boundary Finset.univ g.atoms = M.boundary g.owner.1 g.atoms := by
  apply Finset.Subset.antisymm
  · intro e he
    have hside := (Finset.mem_filter.mp he).2
    have heo : e ∈ g.owner.1 := by
      by_contra hn
      have her : Atom.edge e ∈ g.atoms := by
        rcases hside with hf | hf
        · exact g.region.2.2 _ hf _ ((M.mem_active_edge ..).mpr hn)
            (M.adj_symm (M.edge_side_adj e false))
        · exact g.region.2.2 _ hf _ ((M.mem_active_edge ..).mpr hn)
            (M.adj_symm (M.edge_side_adj e true))
      exact M.free_no_edges hb hg e her
    exact Finset.mem_filter.mpr ⟨heo, hside⟩
  · intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩

theorem free_X (hb : M.PureBad) {g : M.Gap} (hg : M.Free g) :
    M.X Finset.univ g.atoms = M.X g.owner.1 g.atoms := by
  unfold X
  rw [M.free_boundary hb hg]

/-- Cleanliness uses the actual whole-system face boundary. -/
theorem free_clean (hb : M.PureBad) {g : M.Gap} (hg : M.Free g) :
    M.Clean Finset.univ g.atoms := by
  simpa only [Clean, M.free_X hb hg] using M.gap_clean g

/-- Deleting edges whose sides do not meet a region leaves that region intact.
This proves the pair-restriction fact instead of assuming it. -/
theorem restrict_region {p q : Finset E} {r : Finset (Atom E F)}
    (hr : M.IsRegion q r) (hpq : p ⊆ q) (hused : M.used p = M.used q)
    (hboundary : M.boundary q r ⊆ p) : M.IsRegion p r := by
  refine ⟨hr.1, (hr.2.1.trans (M.active_antitone hpq)), ?_⟩
  intro a ha b hb hab
  by_cases hba : b ∈ M.active q
  · exact hr.2.2 a ha b hba hab
  cases b with
  | face f => exact False.elim (hba (M.mem_active_face ..))
  | mark v =>
      exact False.elim (hba ((M.mem_active_mark ..).mpr
        (by simpa [← hused] using (M.mem_active_mark ..).mp hb)))
  | edge e =>
      have heq : e ∈ q := by simpa using hba
      have hen : e ∉ p := (M.mem_active_edge ..).mp hb
      cases a with
      | edge f => simp [adj, directed] at hab
      | mark v =>
          have hev : v ∈ M.ends e := by simpa [adj, directed] using hab
          have hvn := (M.mem_active_mark ..).mp (hr.2.1 ha)
          exact False.elim (hvn ((M.mem_used ..).mpr ⟨e, heq, hev⟩))
      | face f =>
          have hs : M.side (e, false) = f ∨ M.side (e, true) = f := by
            simpa [adj, directed] using hab
          have heb : e ∈ M.boundary q r := by
            apply Finset.mem_filter.mpr
            refine ⟨heq, ?_⟩
            rcases hs with hs | hs
            · exact Or.inl (hs.symm ▸ ha)
            · exact Or.inr (hs.symm ▸ ha)
          exact False.elim (hen (hboundary heb))

/-- Lemma 9.14, strengthened to all object gaps. Legality refers to single
loops and pairs of edges, not to free gaps. -/
theorem gap_positive (P : M.ObjectPlanarity) (hl : M.Legal) (g : M.Gap) :
    0 < k g.atoms := by
  rcases P.boundary_shape g.owner g.atoms g.region with
    ⟨e, he, ho, _⟩ | ⟨e, f, hef, he, hepf, heo, hfo, hb⟩
  · apply hl.1 e he g.atoms
    simpa [ho] using g.region
  · have hpq : {e, f} ⊆ g.owner.1 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hu : M.used {e, f} = M.used g.owner.1 := by
      obtain ⟨d, _, hd, hall⟩ := M.object_representative g.owner
      have hed := hall e heo
      have hfd := hall f hfo
      rw [hd]
      simp [used, hed, hfd]
    have hr : M.IsRegion {e, f} g.atoms :=
      M.restrict_region g.region hpq hu (by rw [hb])
    have hbe : M.boundary {e, f} g.atoms = {e, f} := by
      apply Finset.Subset.antisymm (Finset.filter_subset _ _)
      intro x hx
      have hxq := hpq hx
      have hxb : x ∈ M.boundary g.owner.1 g.atoms := hb.symm ▸ hx
      exact Finset.mem_filter.mpr ⟨hx, (Finset.mem_filter.mp hxb).2⟩
    exact hl.2 e f hef hepf g.atoms hr hbe

def unused (M : Map E F) : Finset Mark := Finset.univ \ M.used Finset.univ

theorem marks_partition : (M.used Finset.univ).card + M.unused.card = 6 := by
  have h := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (M.used Finset.univ))
  simpa [unused, Nat.add_comm] using h

theorem inside_subset_unused {r : Finset (Atom E F)} (hr : M.IsFace r) :
    inside r ⊆ M.unused := by
  intro v hv
  apply Finset.mem_sdiff.mpr
  exact ⟨Finset.mem_univ v, (M.mem_active_mark ..).mp
    (hr.2.1 ((Finset.mem_filter.mp hv).2))⟩

theorem inside_disjoint {r s : Finset (Atom E F)} (hd : Disjoint r s) :
    Disjoint (inside r) (inside s) := by
  apply Finset.disjoint_left.mpr
  intro v hv hw
  exact Finset.disjoint_left.mp hd (Finset.mem_filter.mp hv).2
    (Finset.mem_filter.mp hw).2

theorem disjoint_face_budget {r s : Finset (Atom E F)}
    (hr : M.IsFace r) (hs : M.IsFace s) (hd : Disjoint r s) :
    k r + k s ≤ M.unused.card := by
  have hsub : inside r ∪ inside s ⊆ M.unused := Finset.union_subset
    (M.inside_subset_unused hr) (M.inside_subset_unused hs)
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_union_of_disjoint (inside_disjoint hd)] at hc

theorem used_positive [Nonempty E] : 0 < (M.used Finset.univ).card := by
  classical
  let e : E := Classical.choice ‹Nonempty E›
  apply Finset.card_pos.mpr
  exact ⟨M.tail e, (M.mem_used ..).mpr ⟨e, Finset.mem_univ _, by simp [ends]⟩⟩

/-- Lemma 9.15 (Budget), with the local planar-map inputs exposed. -/
theorem budget (P : M.ObjectPlanarity) (hl : M.Legal) (hb : M.PureBad) [Nonempty E] :
    ∃ r, M.GoodFace r := by
  obtain ⟨g, h, hg, hh, hd⟩ := M.two_disjoint_free P hb
  have hgf := M.free_is_face hb hg
  have hhf := M.free_is_face hb hh
  have hkg := M.gap_positive P hl g
  have hkh := M.gap_positive P hl h
  have hc := M.disjoint_face_budget hgf hhf hd
  have hp := M.used_positive
  have hm := M.marks_partition
  have hsmall : (k g.atoms = 1 ∨ k g.atoms = 2) ∨
      (k h.atoms = 1 ∨ k h.atoms = 2) := by omega
  rcases hsmall with hsmall | hsmall
  · exact ⟨g.atoms, hgf, g, rfl, hg, M.free_clean hb hg, hsmall⟩
  · exact ⟨h.atoms, hhf, h, rfl, hh, M.free_clean hb hh, hsmall⟩

/-- Corollary 9.16; no six-mark pruning occurred in the preceding argument. -/
theorem used_le_four (P : M.ObjectPlanarity) (hl : M.Legal) (hb : M.PureBad) [Nonempty E] :
    (M.used Finset.univ).card ≤ 4 ∧ 2 ≤ M.unused.card := by
  obtain ⟨g, h, hg, hh, hd⟩ := M.two_disjoint_free P hb
  have hc := M.disjoint_face_budget (M.free_is_face hb hg) (M.free_is_face hb hh) hd
  have hkg := M.gap_positive P hl g
  have hkh := M.gap_positive P hl h
  have hm := M.marks_partition
  constructor <;> omega

theorem spherical_budget (hs : M.Spherical) (hl : M.Legal) (hb : M.PureBad) [Nonempty E] :
    ∃ r, M.GoodFace r := M.budget hs.objects hl hb

theorem budget_of_bv (A : Topo.Complex E) (P : M.ObjectPlanarity) (hl : M.Legal)
    (hb : (Topo.BadFiltration.ofEndpoints A M.Loop M.ends).bv Finset.univ = Finset.univ)
    [Nonempty E] : ∃ r, M.GoodFace r := M.budget P hl ((M.pureBad_iff_bv A).mpr hb)

end Topo.Budget.Map
