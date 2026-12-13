import Topo.BudgetModel

/-! Canonical objects, localization, and the exact bridge to StratifiedContraction's bad vertices. -/

namespace Topo.Budget.Map

variable {E F : Type*} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
variable (M : Map E F)

theorem nonloop_of_ends_eq {e f : E} (he : ¬ M.Loop e) (h : M.ends f = M.ends e) :
    ¬ M.Loop f := by
  intro hf
  change M.tail f = M.head f at hf
  have hc := M.ends_card he
  rw [← h] at hc
  simp [ends, Loop, hf] at hc

theorem object_edge_disjoint {o p : M.Object} (hne : o ≠ p) : Disjoint o.1 p.1 := by
  apply Finset.disjoint_left.mpr
  intro x hx hp
  apply hne
  apply Subtype.ext
  rcases o.2 with ⟨e, he, ho⟩ | ⟨e, he, _, ho⟩ <;>
    rcases p.2 with ⟨f, hf, hp'⟩ | ⟨f, hf, _, hp'⟩
  · have xe : x = e := by simpa [ho] using hx
    have xf : x = f := by simpa [hp'] using hp
    simp [ho, hp', ← xe, ← xf]
  · have xe : x = e := by simpa [ho] using hx
    have hxf : M.ends x = M.ends f := (M.mem_family f x).mp (hp' ▸ hp)
    exact False.elim ((M.nonloop_of_ends_eq hf hxf) (xe ▸ he))
  · have xf : x = f := by simpa [hp'] using hp
    have hxe : M.ends x = M.ends e := (M.mem_family e x).mp (ho ▸ hx)
    exact False.elim ((M.nonloop_of_ends_eq he hxe) (xf ▸ hf))
  · have hxe : M.ends x = M.ends e := (M.mem_family e x).mp (ho ▸ hx)
    have hxf : M.ends x = M.ends f := (M.mem_family f x).mp (hp' ▸ hp)
    exact ho.trans ((M.family_eq (hxe.symm.trans hxf)).trans hp'.symm)

/-- Distinct objects share at most one endpoint. The useful form: a bundle has
an endpoint which is not used by any specified other object. -/
theorem bundle_unshared_endpoint {o p : M.Object} (hne : o ≠ p)
    {e : E} (he : ¬ M.Loop e) (hp : p.1 = M.family e) :
    ∃ v ∈ M.ends e, v ∉ M.used o.1 := by
  by_contra hn
  push_neg at hn
  have hsub : M.ends e ⊆ M.used o.1 := hn
  rcases o.2 with ⟨f, hf, ho⟩ | ⟨f, hf, _, ho⟩
  · have hc := Finset.card_le_card hsub
    change M.tail f = M.head f at hf
    rw [M.ends_card he, ho, M.used_singleton] at hc
    simp [ends, Loop, hf] at hc
  · have hu : M.used o.1 = M.ends f := by simp [ho, used_family]
    rw [hu] at hsub
    have heq : M.ends e = M.ends f :=
      Finset.eq_of_subset_of_card_le hsub (by rw [M.ends_card he, M.ends_card hf])
    apply hne
    apply Subtype.ext
    exact ho.trans ((M.family_eq heq).symm.trans hp.symm)

theorem region_edge_endpoint {q : Finset E} {r : Finset (Atom E F)}
    (hr : M.IsRegion q r) {e : E} {v : Mark}
    (hev : v ∈ M.ends e) (hv : v ∉ M.used q) :
    Atom.edge e ∈ r ↔ Atom.mark v ∈ r := by
  have heq : e ∉ q := fun he ↦ hv ((M.mem_used q v).mpr ⟨e, he, hev⟩)
  constructor
  · intro he
    exact hr.2.2 _ he _ ((M.mem_active_mark q v).mpr hv) (Or.inr hev)
  · intro hm
    exact hr.2.2 _ hm _ ((M.mem_active_edge q e).mpr heq) (Or.inl hev)

/-- Lemma 9.8 as a finite incidence theorem: all open edges of the other object
lie in one and only one complementary component. -/
theorem object_location {o p : M.Object} (hne : o ≠ p) :
    ∃ r, M.IsRegion o.1 r ∧ (∀ e ∈ p.1, Atom.edge e ∈ r) ∧
      ∀ s, M.IsRegion o.1 s → (∀ e ∈ p.1, Atom.edge e ∈ s) → s = r := by
  have hd := M.object_edge_disjoint hne
  rcases p.2 with ⟨e, _, hp⟩ | ⟨e, he, _, hp⟩
  · have en : e ∉ o.1 := fun h ↦ Finset.disjoint_left.mp hd h (by simp [hp])
    obtain ⟨r, hr, her⟩ := exists_region M.adj M.adj_symm (M.active o.1)
      ((M.mem_active_edge o.1 e).mpr en)
    refine ⟨r, hr, ?_, ?_⟩
    · intro f hf; have : f = e := by simpa [hp] using hf
      simpa [this] using her
    · intro s hs hsp
      exact regions_eq_of_inter hs hr (hsp e (by simp [hp])) her
  · obtain ⟨v, hv, hn⟩ := M.bundle_unshared_endpoint hne he hp
    obtain ⟨r, hr, hvr⟩ := exists_region M.adj M.adj_symm (M.active o.1)
      ((M.mem_active_mark o.1 v).mpr hn)
    have all : ∀ f ∈ p.1, Atom.edge f ∈ r := by
      intro f hf
      have hef : M.ends f = M.ends e := (M.mem_family e f).mp (hp ▸ hf)
      exact (M.region_edge_endpoint hr (hef ▸ hv) hn).mpr hvr
    refine ⟨r, hr, all, ?_⟩
    intro s hs hall
    have ep : e ∈ p.1 := by simp [hp]
    exact regions_eq_of_inter hs hr (hall e ep) (all e ep)

/-- If one edge of another object is in a gap, all of that object is there. -/
theorem object_all_or_none {o p : M.Object} (hne : o ≠ p)
    {r : Finset (Atom E F)} (hr : M.IsRegion o.1 r)
    {e : E} (hep : e ∈ p.1) (her : Atom.edge e ∈ r) :
    ∀ f ∈ p.1, Atom.edge f ∈ r := by
  obtain ⟨s, hs, hall, _⟩ := M.object_location hne
  have heq := regions_eq_of_inter hr hs her (hall e hep)
  simpa [heq] using hall

theorem free_no_edges (hb : M.PureBad) {g : M.Gap} (hg : M.Free g) :
    ∀ e, Atom.edge e ∉ g.atoms := by
  intro e he
  obtain ⟨o, ho⟩ := M.object_cover hb e
  by_cases h : o = g.owner
  · subst o
    exact ((M.mem_active_edge g.owner.1 e).mp (g.region.2.1 he)) ho
  · exact hg o h (M.object_all_or_none (Ne.symm h) g.region ho he)

theorem free_active_full (hb : M.PureBad) {g : M.Gap} (hg : M.Free g) :
    g.atoms ⊆ M.active Finset.univ := by
  intro a ha
  cases a with
  | face f => exact M.mem_active_face ..
  | edge e => exact False.elim (M.free_no_edges hb hg e ha)
  | mark v =>
      apply (M.mem_active_mark ..).mpr
      rintro hv
      obtain ⟨e, _, hev⟩ := (M.mem_used Finset.univ v).mp hv
      have hvn := (M.mem_active_mark ..).mp (g.region.2.1 ha)
      have her := (M.region_edge_endpoint g.region hev hvn).mpr ha
      exact M.free_no_edges hb hg e her

/-- The face assertion of Lemma 9.11, proved using finite incidence components. -/
theorem free_is_face (hb : M.PureBad) {g : M.Gap} (hg : M.Free g) :
    M.IsFace g.atoms := by
  refine ⟨g.region.1, M.free_active_full hb hg, ?_⟩
  intro a ha b hb' hab
  exact g.region.2.2 a ha b
    (M.active_antitone (Finset.subset_univ _) hb') hab

theorem pureBad_iff_bv (A : Topo.Complex E) :
    M.PureBad ↔ (Topo.BadFiltration.ofEndpoints A M.Loop M.ends).bv Finset.univ =
      Finset.univ := by
  constructor
  · intro hb
    apply Finset.eq_univ_of_forall
    intro e
    rw [Topo.BadFiltration.mem_bv_ofEndpoints]
    refine ⟨Finset.mem_univ e, ?_⟩
    rcases hb e with hl | ⟨f, hfe, he, hf, hef⟩
    · exact Or.inl hl
    · exact Or.inr ⟨he, f, Finset.mem_univ f, hfe, hf, hef⟩
  · intro hb e
    have hm : e ∈ (Topo.BadFiltration.ofEndpoints A M.Loop M.ends).bv Finset.univ := by
      rw [hb]; simp
    rw [Topo.BadFiltration.mem_bv_ofEndpoints] at hm
    rcases hm.2 with hl | ⟨he, f, _, hfe, hf, hef⟩
    · exact Or.inl hl
    · exact Or.inr ⟨f, hfe, he, hf, hef⟩

end Topo.Budget.Map
