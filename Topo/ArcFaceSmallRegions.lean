import Topo.LegalArcBudget
import Topo.OpenEdgeLocalFlatnessProof

/-! Small complementary regions of a marked-sphere arc system. -/

noncomputable section
open Set Topology

namespace Topo.ArcFaceSmallRegions
open MarkedSphere ClassicalInputs RealRibbon Budget
attribute [local instance] Classical.propDecidable

variable {E F : Type} [Fintype E] [Fintype F]

/-- A full face remains a region after retaining all its boundary edges.
No equality of the globally used vertex sets is needed for a full face. -/
theorem face_region_restrict (M : Budget.Map E F) (f : F) (q : Finset E)
    (hb : M.boundary Finset.univ (M.faceAtoms f) ⊆ q) :
    M.IsRegion q (M.faceAtoms f) := by
  have hr := M.faceAtoms_region f
  refine ⟨hr.1, hr.2.1.trans (M.active_antitone (Finset.subset_univ q)), ?_⟩
  intro a ha b hba hab
  cases b with
  | edge e =>
      have heq : e ∉ q := (M.mem_active_edge ..).mp hba
      cases a with
      | edge j => exact False.elim (M.edge_not_mem_faceAtoms f j ha)
      | mark v =>
          have hv := (Finset.mem_sdiff.mp ((M.mark_mem_faceAtoms f v).mp ha).1).2
          have hev : v ∈ M.ends e := by simpa [Budget.Map.adj, Budget.Map.directed] using hab
          exact False.elim (hv ((M.mem_used ..).mpr ⟨e, Finset.mem_univ _, hev⟩))
      | face g =>
          have hgf := (M.face_mem_faceAtoms f g).mp ha
          subst g
          have hs : M.side (e, false) = f ∨ M.side (e, true) = f := by
            simpa [Budget.Map.adj, Budget.Map.directed] using hab
          apply False.elim
          apply heq
          apply hb
          simp only [Budget.Map.boundary, Finset.mem_filter, Finset.mem_univ, true_and,
            M.face_mem_faceAtoms]
          exact hs
  | face g => exact hr.2.2 a ha (.face g) (M.mem_active_face ..) hab
  | mark v =>
      cases a with
      | edge e => exact False.elim (M.edge_not_mem_faceAtoms f e ha)
      | mark w => simp [Budget.Map.adj, Budget.Map.directed] at hab
      | face g =>
          have hv : v ∉ M.used Finset.univ ∧ M.unusedFace v = g := by
            simpa [Budget.Map.adj, Budget.Map.directed] using hab
          exact hr.2.2 (.face g) ha (.mark v) ((M.mem_active_mark ..).mpr hv.1) hab

variable {G : ArcSystem E} {N : RegularNeighborhood G} [Nonempty F]
    (P : PlanarComplement N F)

/-- All darts incident to a complementary region. -/
def faceDarts (f : F) : Finset (E × Bool) := Finset.univ.filter (fun d ↦ P.side d = f)

omit [Nonempty F] in
theorem faceDarts_eq_walk (f : F) (hc : P.boundaryCount f = 1)
    (b : Σ g, Fin (P.boundaryCount g)) (hb : b.1 = f) :
    faceDarts P f = P.walk b := by
  ext d
  simp only [faceDarts, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hd
    have he : P.dartBoundary d = b := by
      cases b with
      | mk g i =>
        dsimp at hb
        subst g
        cases hdb : P.dartBoundary d with
        | mk g j =>
          change (P.dartBoundary d).1 = f at hd
          rw [hdb] at hd
          dsimp at hd
          subst g
          apply congrArg (Sigma.mk f)
          apply Fin.ext
          have hi := i.isLt
          have hj := j.isLt
          change j.val = i.val
          omega
    exact he ▸ P.mem_dartBoundary d
  · intro hd
    exact (P.side_of_mem_walk hd).trans hb

theorem faceEdges_eq_image (f : F) :
    P.faceEdges f = (faceDarts P f).image Prod.fst := by
  ext e
  simp only [PlanarComplement.mem_faceEdges, faceDarts, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h | h)
    · exact ⟨(e, false), h, rfl⟩
    · exact ⟨(e, true), h, rfl⟩
  · rintro ⟨⟨j, c⟩, h, rfl⟩
    cases c
    · exact Or.inl h
    · exact Or.inr h

theorem next_mem_walk {b : Σ f, Fin (P.boundaryCount f)} {d : E × Bool}
    (hd : d ∈ P.walk b) : P.ribbon.facePerm d ∈ P.walk b := by
  rw [P.walk_eq_orbit hd]
  exact pow_mem_orbit _ d 1

theorem walk_singleton_of_fixed {b : Σ f, Fin (P.boundaryCount f)} {d : E × Bool}
    (hd : d ∈ P.walk b) (hp : P.ribbon.facePerm d = d) : P.walk b = {d} := by
  have hpow (n : ℕ) : (P.ribbon.facePerm ^ n) d = d := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [pow_succ', Equiv.Perm.mul_apply, ih, hp]
  apply Finset.eq_singleton_iff_unique_mem.mpr
  refine ⟨hd, ?_⟩
  intro x hx
  rw [P.walk_eq_orbit hd] at hx
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
  exact hpow n

theorem small_walk_cases {b : Σ f, Fin (P.boundaryCount f)} {d : E × Bool}
    (hd : d ∈ P.walk b) (hc : (P.walk b).card ≤ 2) :
    (P.walk b = {d} ∧ P.ribbon.facePerm d = d) ∨
    (P.walk b = {d, P.ribbon.facePerm d} ∧ P.ribbon.facePerm d ≠ d ∧
      P.ribbon.facePerm (P.ribbon.facePerm d) = d) := by
  by_cases hp : P.ribbon.facePerm d = d
  · exact Or.inl ⟨walk_singleton_of_fixed P hd hp, hp⟩
  · have hnext := next_mem_walk P hd
    have heq : P.walk b = {d, P.ribbon.facePerm d} := by
      apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨hd, hnext⟩
      · simpa [Finset.card_pair (Ne.symm hp)] using hc
    have hnext2 := next_mem_walk P hnext
    rw [heq] at hnext2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hnext2
    exact Or.inr ⟨heq, hp, hnext2.resolve_right (fun h ↦ hp (P.ribbon.facePerm.injective h))⟩

theorem loop_of_fixed (d : E × Bool) (hp : P.ribbon.facePerm d = d) :
    P.ribbon.Loop d.1 := by
  have ho := P.ribbon_rotation_origin (Budget.Map.flip d)
  change P.ribbon.origin (P.ribbon.facePerm d) = P.ribbon.origin (Budget.Map.flip d) at ho
  rw [hp] at ho
  rcases d with ⟨e, c⟩
  cases c
  · simpa [Budget.Map.origin, Budget.Map.flip, Budget.Map.Loop] using ho
  · simpa [Budget.Map.origin, Budget.Map.flip, Budget.Map.Loop] using ho.symm

theorem ends_eq_of_two_cycle (d : E × Bool)
    (hp : P.ribbon.facePerm (P.ribbon.facePerm d) = d) :
    P.ribbon.ends d.1 = P.ribbon.ends (P.ribbon.facePerm d).1 := by
  have ho := P.ribbon_rotation_origin (Budget.Map.flip d)
  have ho' := P.ribbon_rotation_origin (Budget.Map.flip (P.ribbon.facePerm d))
  change P.ribbon.origin (P.ribbon.facePerm d) = P.ribbon.origin (Budget.Map.flip d) at ho
  change P.ribbon.origin (P.ribbon.facePerm (P.ribbon.facePerm d)) =
    P.ribbon.origin (Budget.Map.flip (P.ribbon.facePerm d)) at ho'
  rw [hp] at ho'
  rcases d with ⟨e, c⟩
  rcases hnext : P.ribbon.facePerm (e, c) with ⟨j, a⟩
  rw [hnext] at ho ho'
  change P.ribbon.ends e = P.ribbon.ends j
  cases c <;> cases a <;> simp [Budget.Map.origin, Budget.Map.flip] at ho ho' <;>
    simp [Budget.Map.ends, ho, ho', Finset.pair_comm]

omit [Fintype E] [Fintype F] [Nonempty F] in
theorem ends_eq_origins (M : Budget.Map E F) (d : E × Bool) :
    M.ends d.1 = {M.origin d, M.origin (Budget.Map.flip d)} := by
  rcases d with ⟨e, c⟩
  cases c <;> simp [Budget.Map.ends, Budget.Map.origin, Budget.Map.flip, Finset.pair_comm]

theorem rotation_fixed_unique (a : E × Bool) (ha : P.rotation a = a)
    (j : E) (hj : P.ribbon.origin a ∈ P.ribbon.ends j) : j = a.1 := by
  obtain ⟨c, hc⟩ : ∃ c : Bool, P.ribbon.origin a = P.ribbon.origin (j, c) := by
    simp only [Budget.Map.ends, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with hj | hj
    · exact ⟨false, hj⟩
    · exact ⟨true, hj⟩
  have hpow (n : ℕ) : (P.rotation ^ n) a = a := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [pow_succ', Equiv.Perm.mul_apply, ih, ha]
  obtain ⟨n, _, hn⟩ := P.ribbon_vertex_cycle a (j, c) hc
  exact (congrArg Prod.fst ((hpow n).symm.trans hn)).symm

/-- A disk region bounded by the two orientations of a single non-loop
edge forces that edge to be the entire graph. This is the tree exception
to the usual empty-bigon exclusion. -/
theorem single_edge_of_spur (hG : G.vertices = usedMarks G Finset.univ)
    (f : F) (b : Σ g, Fin (P.boundaryCount g)) (hb : b.1 = f)
    (hbc : P.boundaryCount f = 1) (d : E × Bool)
    (hw : P.walk b = {d, Budget.Map.flip d})
    (hp : P.ribbon.facePerm d = Budget.Map.flip d)
    (hp' : P.ribbon.facePerm (Budget.Map.flip d) = d) : Fintype.card E ≤ 1 := by
  have hrot : P.rotation (Budget.Map.flip d) = Budget.Map.flip d := hp
  have hrot' : P.rotation d = d := by
    change P.rotation (d.1, !!d.2) = d at hp'
    simpa only [Bool.not_not, Prod.eta] using hp'
  have hends (v : MarkedSphere.Mark) (hv : v ∈ P.ribbon.ends d.1) (j : E)
      (hj : v ∈ P.ribbon.ends j) : j = d.1 := by
    rw [ends_eq_origins P.ribbon d] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact rotation_fixed_unique P d hrot' j hj
    · exact rotation_fixed_unique P (Budget.Map.flip d) hrot j hj
  have hed : P.faceEdges f = {d.1} := by
    rw [faceEdges_eq_image P, faceDarts_eq_walk P f hbc b hb, hw]
    simp [Budget.Map.flip]
  have hside (c : Bool) : P.side (d.1, c) = f := by
    have hd : d ∈ P.walk b := by rw [hw]; simp
    have hdf : Budget.Map.flip d ∈ P.walk b := by rw [hw]; simp
    have hs := (P.side_of_mem_walk hd).trans hb
    have hs' := (P.side_of_mem_walk hdf).trans hb
    rcases d with ⟨e, a⟩
    cases a <;> cases c <;> simpa [Budget.Map.flip] using (by first | exact hs | exact hs')
  let R : Budget.Atom E F → Prop
    | .edge j => j = d.1
    | .face g => g = f
    | .mark v => v ∈ P.ribbon.ends d.1 ∨
        (v ∉ P.ribbon.used Finset.univ ∧ P.ribbon.unusedFace v = f)
  have hclosed (a : Budget.Atom E F) (ha : R a) (z : Budget.Atom E F)
      (haz : P.ribbon.adj a z) : R z := by
    cases a with
    | edge j =>
      change j = d.1 at ha
      subst j
      cases z with
      | edge k => simp [Budget.Map.adj, Budget.Map.directed] at haz
      | mark v =>
          exact Or.inl (by simpa [Budget.Map.adj, Budget.Map.directed] using haz)
      | face g =>
          have hs : P.side (d.1, false) = g ∨ P.side (d.1, true) = g := by
            simpa [Budget.Map.adj, Budget.Map.directed, PlanarComplement.ribbon] using haz
          change g = f
          rcases hs with hs | hs
          · exact hs.symm.trans (hside false)
          · exact hs.symm.trans (hside true)
    | face g =>
      change g = f at ha
      subst g
      cases z with
      | face k => simp [Budget.Map.adj, Budget.Map.directed] at haz
      | mark v =>
          exact Or.inr (by simpa [Budget.Map.adj, Budget.Map.directed] using haz)
      | edge j =>
          have hs : P.side (j, false) = f ∨ P.side (j, true) = f := by
            simpa [Budget.Map.adj, Budget.Map.directed, PlanarComplement.ribbon] using haz
          have hj := (P.mem_faceEdges f j).mpr hs
          simpa only [hed, Finset.mem_singleton] using hj
    | mark v =>
      change v ∈ P.ribbon.ends d.1 ∨
        (v ∉ P.ribbon.used Finset.univ ∧ P.ribbon.unusedFace v = f) at ha
      cases z with
      | mark w => simp [Budget.Map.adj, Budget.Map.directed] at haz
      | edge j =>
          have hj : v ∈ P.ribbon.ends j := by
            simpa [Budget.Map.adj, Budget.Map.directed] using haz
          rcases ha with hv | hv
          · exact hends v hv j hj
          · exact False.elim (hv.1 ((P.ribbon.mem_used ..).mpr ⟨j, Finset.mem_univ _, hj⟩))
      | face g =>
          have hg : v ∉ P.ribbon.used Finset.univ ∧ P.ribbon.unusedFace v = g := by
            simpa [Budget.Map.adj, Budget.Map.directed] using haz
          change g = f
          rcases ha with hv | hv
          · exact False.elim (hg.1 ((P.ribbon.mem_used ..).mpr ⟨d.1, Finset.mem_univ _, hv⟩))
          · exact hg.2.symm.trans hv.2
  have hall (a : Budget.Atom E F) : R a := by
    have hpath := (P.ribbon_connected hG).2 (.edge d.1) (Finset.mem_univ _)
      a (Finset.mem_univ _)
    have hstart : R (.edge d.1) := rfl
    induction hpath with
    | refl => exact hstart
    | tail _ h ih => exact hclosed _ ih _ h.2.2
  let : Subsingleton E := ⟨fun j k ↦ (hall (.edge j)).trans (hall (.edge k)).symm⟩
  simpa using (Fintype.card_le_of_injective (fun _ : E ↦ ())
    (fun _ _ _ ↦ Subsingleton.elim _ _))

/-- A disk face with at most two boundary darts contains an unused mark,
unless the entire system consists of at most one edge. -/
theorem small_disk_face_positive (hG : G.vertices = usedMarks G Finset.univ)
    (hm : 2 ≤ Fintype.card E) (hl : P.ribbon.Legal) (f : F)
    (hc : P.boundaryCount f = 1) (hs : (faceDarts P f).card ≤ 2) :
    0 < Budget.Map.k (P.ribbon.faceAtoms f) := by
  let b : Σ g, Fin (P.boundaryCount g) := ⟨f, ⟨0, by omega⟩⟩
  have hb : b.1 = f := rfl
  obtain ⟨d, hd⟩ := P.walk_nonempty hG b
  have hwD := faceDarts_eq_walk P f hc b hb
  have hed := faceEdges_eq_image P f
  rw [hwD] at hed
  have hsmall : (P.walk b).card ≤ 2 := hwD ▸ hs
  rcases small_walk_cases P hd hsmall with ⟨hw, hp⟩ | ⟨hw, hne, hp2⟩
  · have hboundary : P.ribbon.boundary Finset.univ (P.ribbon.faceAtoms f) = {d.1} := by
      rw [← P.faceEdges_eq_boundary, hed, hw]
      simp
    apply hl.1 d.1 (loop_of_fixed P d hp)
    exact face_region_restrict P.ribbon f {d.1} (by rw [hboundary])
  · by_cases he : (P.ribbon.facePerm d).1 = d.1
    · have hp : P.ribbon.facePerm d = Budget.Map.flip d := by
        rcases d with ⟨e, c⟩
        rcases hn : P.ribbon.facePerm (e, c) with ⟨j, a⟩
        simp only [hn] at he hne
        subst j
        cases c <;> cases a <;> simp_all [Budget.Map.flip]
      have hp' : P.ribbon.facePerm (Budget.Map.flip d) = d := hp ▸ hp2
      have hwhole := single_edge_of_spur P hG f b hb hc d (by rw [hw, hp]) hp hp'
      omega
    · have hends := ends_eq_of_two_cycle P d hp2
      have hboundary : P.ribbon.boundary Finset.univ (P.ribbon.faceAtoms f) =
          {d.1, (P.ribbon.facePerm d).1} := by
        rw [← P.faceEdges_eq_boundary, hed, hw]
        simp
      have hr := face_region_restrict P.ribbon f {d.1, (P.ribbon.facePerm d).1}
        (by rw [hboundary])
      apply hl.2 d.1 (P.ribbon.facePerm d).1 (Ne.symm he) hends _ hr
      ext j
      have hj : j ∈ P.ribbon.boundary Finset.univ (P.ribbon.faceAtoms f) ↔
          j ∈ ({d.1, (P.ribbon.facePerm d).1} : Finset E) := by rw [hboundary]
      simp only [Budget.Map.boundary, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Budget.Map.boundary, Finset.mem_filter]
      tauto

end Topo.ArcFaceSmallRegions
