import Topo.SaturatedRegionRotation

/-! A saturated region on three origins has one oriented triangle orbit. -/

noncomputable section
open Set Topology

namespace Topo.TriangularRegionOrbits
open MarkedSphere ClassicalInputs RealRibbon ArcFaceSmallRegions SaturatedRegionRotation
attribute [local instance] Classical.propDecidable

variable {E F : Type} [Fintype E] [Fintype F] [Nonempty F]
    {G : ArcSystem E} {N : RegularNeighborhood G} (P : PlanarComplement N F)

theorem triple_rotate (a b c : Mark) : ({a, b, c} : Finset Mark) = {b, c, a} := by
  ext v
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem triple_swap (a b c : Mark) : ({a, b, c} : Finset Mark) = {b, a, c} := by
  ext v
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- At a triangle corner, a non-backtracking walk must take the third side. -/
theorem triangle_next
    (hl : ∀ e, ¬ P.ribbon.Loop e) (hi : Function.Injective P.ribbon.ends)
    (f : F) (a b c : Mark) (hC : faceOrigins P f = {a, b, c})
    (hback : ∀ d ∈ faceDarts P f, (P.ribbon.facePerm d).1 ≠ d.1)
    (d : E × Bool) (hd : d ∈ faceDarts P f)
    (ho : P.ribbon.origin d = a) (ht : P.ribbon.origin (Budget.Map.flip d) = b) :
    P.ribbon.origin (Budget.Map.flip (P.ribbon.facePerm d)) = c := by
  have htarget := dart_endpoints_in_face P (next_mem_face P hd)
    (P.origin_mem_ends (Budget.Map.flip (P.ribbon.facePerm d)))
  rw [hC] at htarget
  simp only [Finset.mem_insert, Finset.mem_singleton] at htarget
  rcases htarget with hx | hx | hx
  · have he : (P.ribbon.facePerm d).1 = d.1 := by
      apply hi
      rw [ends_eq_origins P.ribbon (P.ribbon.facePerm d), ends_eq_origins P.ribbon d,
        next_origin P d, ho, ht, hx]
      exact Finset.pair_comm _ _
    exact False.elim (hback d hd he)
  · have hn := origin_ne_flip P hl (P.ribbon.facePerm d)
    exact False.elim (hn ((next_origin P d).trans (ht.trans hx.symm)))
  · exact hx

/-- The next three darts go around the triangle and return to the source. -/
theorem triangle_cycle
    (hl : ∀ e, ¬ P.ribbon.Loop e) (hi : Function.Injective P.ribbon.ends)
    (f : F) (a b c : Mark) (hC : faceOrigins P f = {a, b, c})
    (hback : ∀ d ∈ faceDarts P f, (P.ribbon.facePerm d).1 ≠ d.1)
    (d : E × Bool) (hd : d ∈ faceDarts P f)
    (ho : P.ribbon.origin d = a) (ht : P.ribbon.origin (Budget.Map.flip d) = b) :
    P.ribbon.origin (Budget.Map.flip (P.ribbon.facePerm d)) = c ∧
      P.ribbon.origin (Budget.Map.flip (P.ribbon.facePerm (P.ribbon.facePerm d))) = a ∧
      P.ribbon.facePerm (P.ribbon.facePerm (P.ribbon.facePerm d)) = d := by
  have h1 := triangle_next P hl hi f a b c hC hback d hd ho ht
  have hC1 : faceOrigins P f = {b, c, a} := hC.trans (triple_rotate a b c)
  have h2 := triangle_next P hl hi f b c a hC1 hback (P.ribbon.facePerm d)
    (next_mem_face P hd) ((next_origin P d).trans ht) h1
  have hC2 : faceOrigins P f = {c, a, b} := hC1.trans (triple_rotate b c a)
  have h3 := triangle_next P hl hi f c a b hC2 hback
    (P.ribbon.facePerm (P.ribbon.facePerm d)) (next_mem_face P (next_mem_face P hd))
    ((next_origin P (P.ribbon.facePerm d)).trans h1) h2
  refine ⟨h1, h2, ?_⟩
  apply dart_ext P hl hi
  · exact ((next_origin P (P.ribbon.facePerm (P.ribbon.facePerm d))).trans h2).trans ho.symm
  · exact h3.trans ht.symm

/-- A dart on these three origins has one of the six oriented triangle sides. -/
theorem triangle_dart_cases
    (hl : ∀ e, ¬ P.ribbon.Loop e) (hi : Function.Injective P.ribbon.ends)
    (f : F) (a b c : Mark) (hC : faceOrigins P f = {a, b, c})
    (d0 d1 d2 : E × Bool)
    (h0 : P.ribbon.origin d0 = a) (t0 : P.ribbon.origin (Budget.Map.flip d0) = b)
    (h1 : P.ribbon.origin d1 = b) (t1 : P.ribbon.origin (Budget.Map.flip d1) = c)
    (h2 : P.ribbon.origin d2 = c) (t2 : P.ribbon.origin (Budget.Map.flip d2) = a)
    (d : E × Bool) (hd : d ∈ faceDarts P f) :
    d ∈ ({d0, d1, d2} : Finset (E × Bool)) ∨
      Budget.Map.flip d ∈ ({d0, d1, d2} : Finset (E × Bool)) := by
  have ho : P.ribbon.origin d ∈ faceOrigins P f := Finset.mem_image.mpr ⟨d, hd, rfl⟩
  have ht := dart_endpoints_in_face P hd (P.origin_mem_ends (Budget.Map.flip d))
  rw [hC] at ho ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ho ht
  rcases ho with ho | ho | ho <;> rcases ht with ht | ht | ht
  · exact False.elim (origin_ne_flip P hl d (ho.trans ht.symm))
  · exact Or.inl (by rw [dart_ext P hl hi d d0 (ho.trans h0.symm) (ht.trans t0.symm)]; simp)
  · exact Or.inr (by
      have he := dart_ext P hl hi (Budget.Map.flip d) d2 (ht.trans h2.symm)
        (by rw [SaturatedRegionRotation.flip_flip]; exact ho.trans t2.symm)
      rw [he]; simp)
  · exact Or.inr (by
      have he := dart_ext P hl hi (Budget.Map.flip d) d0 (ht.trans h0.symm)
        (by rw [SaturatedRegionRotation.flip_flip]; exact ho.trans t0.symm)
      rw [he]; simp)
  · exact False.elim (origin_ne_flip P hl d (ho.trans ht.symm))
  · exact Or.inl (by rw [dart_ext P hl hi d d1 (ho.trans h1.symm) (ht.trans t1.symm)]; simp)
  · exact Or.inl (by rw [dart_ext P hl hi d d2 (ho.trans h2.symm) (ht.trans t2.symm)]; simp)
  · exact Or.inr (by
      have he := dart_ext P hl hi (Budget.Map.flip d) d1 (ht.trans h1.symm)
        (by rw [SaturatedRegionRotation.flip_flip]; exact ho.trans t1.symm)
      rw [he]; simp)
  · exact False.elim (origin_ne_flip P hl d (ho.trans ht.symm))

/-- A small saturated region contains exactly one orientation of its
triangle. A second orientation would contradict its one-sided dart. -/
theorem face_darts_card_three
    (hG : G.vertices = usedMarks G Finset.univ)
    (hu : P.ribbon.used Finset.univ = (Finset.univ : Finset Mark))
    (hl : ∀ e, ¬ P.ribbon.Loop e) (hi : Function.Injective P.ribbon.ends)
    (f : F) (hc : (faceOrigins P f).card ≤ 3)
    (hs : ∀ a ∈ faceOrigins P f, ∀ b ∈ faceOrigins P f, a ≠ b →
      ∃ e, P.ribbon.ends e = {a, b}) : (faceDarts P f).card = 3 := by
  have hcard := face_origins_card_three P hG hu hl hi f hc
  have hback := no_backtrack P hl f hcard hs
  obtain ⟨d0, hd0, hflip0⟩ := exists_one_sided_dart P hG hu f hc
  let d1 := P.ribbon.facePerm d0
  let d2 := P.ribbon.facePerm d1
  let a := P.ribbon.origin d0
  let b := P.ribbon.origin (Budget.Map.flip d0)
  let c := P.ribbon.origin (Budget.Map.flip d1)
  have hd1 : d1 ∈ faceDarts P f := next_mem_face P hd0
  have hd2 : d2 ∈ faceDarts P f := next_mem_face P hd1
  have h0 : P.ribbon.origin d0 = a := rfl
  have t0 : P.ribbon.origin (Budget.Map.flip d0) = b := rfl
  have h1 : P.ribbon.origin d1 = b := next_origin P d0
  have t1 : P.ribbon.origin (Budget.Map.flip d1) = c := rfl
  have h2 : P.ribbon.origin d2 = c := next_origin P d1
  have hab : a ≠ b := origin_ne_flip P hl d0
  have hbc : b ≠ c := by simpa only [h1, t1] using origin_ne_flip P hl d1
  have hac : a ≠ c := by
    intro he
    have he' : d1.1 = d0.1 := by
      apply hi
      rw [ends_eq_origins P.ribbon d1, ends_eq_origins P.ribbon d0, h1, t1, h0, t0, ← he]
      exact Finset.pair_comm _ _
    exact hback d0 hd0 he'
  have haC : a ∈ faceOrigins P f := Finset.mem_image.mpr ⟨d0, hd0, rfl⟩
  have hbC : b ∈ faceOrigins P f := Finset.mem_image.mpr ⟨d1, hd1, h1⟩
  have hcC : c ∈ faceOrigins P f := Finset.mem_image.mpr ⟨d2, hd2, h2⟩
  have hsub : ({a, b, c} : Finset Mark) ⊆ faceOrigins P f := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨haC, hbC, hcC⟩
  have hC : faceOrigins P f = {a, b, c} :=
    (Finset.eq_of_subset_of_card_le hsub (by simp [hcard, hab, hac, hbc])).symm
  have hcycle := triangle_cycle P hl hi f a b c hC hback d0 hd0 h0 t0
  have t2 : P.ribbon.origin (Budget.Map.flip d2) = a := hcycle.2.1
  have hrev1 (hr : Budget.Map.flip d1 ∈ faceDarts P f) :
      P.ribbon.facePerm (Budget.Map.flip d1) = Budget.Map.flip d0 := by
    have hCr : faceOrigins P f = {c, b, a} := by
      rw [hC]
      ext v
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have ht := triangle_next P hl hi f c b a hCr hback (Budget.Map.flip d1) hr t1
      (by rw [SaturatedRegionRotation.flip_flip]; exact h1)
    apply dart_ext P hl hi
    · rw [next_origin, SaturatedRegionRotation.flip_flip]
      exact h1.trans t0.symm
    · rw [SaturatedRegionRotation.flip_flip]
      exact ht.trans h0.symm
  have hrev2 (hr : Budget.Map.flip d2 ∈ faceDarts P f) :
      P.ribbon.facePerm (Budget.Map.flip d2) = Budget.Map.flip d1 := by
    have hCr : faceOrigins P f = {a, c, b} := by
      rw [hC]
      ext v
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have ht := triangle_next P hl hi f a c b hCr hback (Budget.Map.flip d2) hr t2
      (by rw [SaturatedRegionRotation.flip_flip]; exact h2)
    apply dart_ext P hl hi
    · rw [next_origin, SaturatedRegionRotation.flip_flip]
      exact h2.trans t1.symm
    · rw [SaturatedRegionRotation.flip_flip]
      exact ht.trans h1.symm
  have hStoO : faceDarts P f ⊆ {d0, d1, d2} := by
    intro d hd
    rcases triangle_dart_cases P hl hi f a b c hC d0 d1 d2 h0 t0 h1 t1 h2 t2 d hd with h | h
    · exact h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with he | he | he
      · have hflip := congrArg Budget.Map.flip he
        rw [SaturatedRegionRotation.flip_flip] at hflip
        exact False.elim (hflip0 (hflip ▸ hd))
      · have hflip := congrArg Budget.Map.flip he
        rw [SaturatedRegionRotation.flip_flip] at hflip
        have hm := next_mem_face P (hflip ▸ hd)
        rw [hrev1 (hflip ▸ hd)] at hm
        exact False.elim (hflip0 hm)
      · have hflip := congrArg Budget.Map.flip he
        rw [SaturatedRegionRotation.flip_flip] at hflip
        have hm := next_mem_face P (hflip ▸ hd)
        rw [hrev2 (hflip ▸ hd)] at hm
        have hm' := next_mem_face P hm
        rw [hrev1 hm] at hm'
        exact False.elim (hflip0 hm')
  have hOtoS : ({d0, d1, d2} : Finset (E × Bool)) ⊆ faceDarts P f := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hd0, hd1, hd2⟩
  have h01 : d0 ≠ d1 := fun he ↦ hab ((congrArg P.ribbon.origin he).trans h1)
  have h02 : d0 ≠ d2 := fun he ↦ hac ((congrArg P.ribbon.origin he).trans h2)
  have h12 : d1 ≠ d2 := fun he ↦ hbc (h1.symm.trans ((congrArg P.ribbon.origin he).trans h2))
  rw [Finset.Subset.antisymm hStoO hOtoS]
  simp [h01, h02, h12]

/-- Three darts leave room for exactly one boundary walk: two non-loop
walks would have at least four disjoint darts. This excludes multi-boundary regions. -/
theorem triangle_region_shape
    (hG : G.vertices = usedMarks G Finset.univ)
    (hu : P.ribbon.used Finset.univ = (Finset.univ : Finset Mark))
    (hl : ∀ e, ¬ P.ribbon.Loop e) (hi : Function.Injective P.ribbon.ends)
    (f : F) (hc : (faceOrigins P f).card ≤ 3)
    (hs : ∀ a ∈ faceOrigins P f, ∀ b ∈ faceOrigins P f, a ≠ b →
      ∃ e, P.ribbon.ends e = {a, b}) :
    P.boundaryCount f = 1 ∧ (faceDarts P f).card = 3 := by
  have hcard := face_darts_card_three P hG hu hl hi f hc hs
  have hArc : ∀ e, ¬ (G.arc e).Loop := by
    intro e he
    change (G.arc e).ends.card = 1 at he
    rw [← P.ribbon_ends] at he
    have h := P.ribbon.ends_card (hl e)
    omega
  have hne : (faceDarts P f).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨d, _⟩ := hne
  let : Nonempty E := ⟨d.1⟩
  have hpos := P.boundaryCount_pos f
  refine ⟨?_, hcard⟩
  by_contra hn
  let b0 : Σ g, Fin (P.boundaryCount g) := ⟨f, ⟨0, by omega⟩⟩
  let b1 : Σ g, Fin (P.boundaryCount g) := ⟨f, ⟨1, by omega⟩⟩
  have h01 : b0 ≠ b1 := by
    intro he
    have h := congrArg (fun b : Σ g, Fin (P.boundaryCount g) ↦ b.2.val) he
    simp only [b0, b1] at h
    omega
  have hsub (b : Σ g, Fin (P.boundaryCount g)) (hb : b.1 = f) :
      P.walk b ⊆ faceDarts P f := by
    intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (P.side_of_mem_walk he).trans hb⟩
  have hsum := Finset.card_le_card (Finset.union_subset (hsub b0 rfl) (hsub b1 rfl))
  rw [Finset.card_union_of_disjoint (P.walks_disjoint b0 b1 h01)] at hsum
  have h0 := P.walk_card_two hG hArc b0
  have h1 := P.walk_card_two hG hArc b1
  omega

end Topo.TriangularRegionOrbits
