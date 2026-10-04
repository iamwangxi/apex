import Topo.ArcFaceSharpBound

/-! Euler degree estimates for simple sphere graphs, without a mark budget. -/

noncomputable section
open Set Topology

namespace Topo.SimpleGraphRegionDegree
open MarkedSphere ClassicalInputs RealRibbon ArcFaceSmallRegions
attribute [local instance] Classical.propDecidable

variable {E F : Type} [Fintype E] [Fintype F] [Nonempty F]
    {G : ArcSystem E} {N : RegularNeighborhood G} (P : PlanarComplement N F)

theorem simple_disk_face_degree
    (hG : G.vertices = usedMarks G Finset.univ) (hm : 2 ≤ Fintype.card E)
    (hl : ∀ e, ¬ P.ribbon.Loop e)
    (hi : Function.Injective P.ribbon.ends) (f : F) (hc : P.boundaryCount f = 1) :
    3 ≤ (faceDarts P f).card := by
  by_contra hs
  have hsmall : (faceDarts P f).card ≤ 2 := by omega
  let b : Σ g, Fin (P.boundaryCount g) := ⟨f, ⟨0, by omega⟩⟩
  obtain ⟨d, hd⟩ := P.walk_nonempty hG b
  have hwD := faceDarts_eq_walk P f hc b rfl
  rcases small_walk_cases P hd (hwD ▸ hsmall) with ⟨_, hp⟩ | ⟨hw, hne, hp2⟩
  · exact hl d.1 (loop_of_fixed P d hp)
  · have he : (P.ribbon.facePerm d).1 = d.1 :=
      (hi (ends_eq_of_two_cycle P d hp2)).symm
    have hp : P.ribbon.facePerm d = Budget.Map.flip d := by
      rcases d with ⟨e, c⟩
      rcases hn : P.ribbon.facePerm (e, c) with ⟨j, a⟩
      simp only [hn] at he hne
      subst j
      cases c <;> cases a <;> simp_all [Budget.Map.flip]
    have hp' : P.ribbon.facePerm (Budget.Map.flip d) = d := hp ▸ hp2
    have hwhole := single_edge_of_spur P hG f b rfl hc d (by rw [hw, hp]) hp hp'
    omega

theorem simple_face_euler_degree [Nonempty E]
    (hG : G.vertices = usedMarks G Finset.univ) (hm : 2 ≤ Fintype.card E)
    (hl : ∀ e, ¬ P.ribbon.Loop e) (hi : Function.Injective P.ribbon.ends) (f : F) :
    3 * (2 - (P.boundaryCount f : ℤ)) ≤ ((faceDarts P f).card : ℤ) := by
  by_cases hc : P.boundaryCount f = 1
  · have h := simple_disk_face_degree P hG hm hl hi f hc
    omega
  · have h := P.boundaryCount_pos f
    omega

/-- The familiar E ≤ 3V−6 estimate also handles disconnected simple graphs. -/
theorem simple_euler_bound
    (hG : G.vertices = usedMarks G Finset.univ) (hm : 2 ≤ Fintype.card E)
    (hl : ∀ e, ¬ P.ribbon.Loop e) (hi : Function.Injective P.ribbon.ends) :
    Fintype.card E + 6 ≤ 3 * G.vertices.card := by
  let : Nonempty E := Fintype.card_pos_iff.mp (by omega)
  have hsum := Finset.sum_le_sum (fun f (_ : f ∈ Finset.univ) ↦
    simple_face_euler_degree P hG hm hl hi f)
  have hlen := ArcFaceSharpBound.total_face_darts P
  simp only [← Finset.mul_sum, ← Nat.cast_sum, hlen] at hsum
  have he := P.euler
  omega

/-- Equality in the simple-graph estimate forces triangular disk regions.
In particular, a simple K4 representative has four triangular regions. -/
theorem simple_equality_triangle_regions
    (hG : G.vertices = usedMarks G Finset.univ) (hm : 2 ≤ Fintype.card E)
    (hl : ∀ e, ¬ P.ribbon.Loop e) (hi : Function.Injective P.ribbon.ends)
    (heq : Fintype.card E + 6 = 3 * G.vertices.card) :
    ∀ f, P.boundaryCount f = 1 ∧ (faceDarts P f).card = 3 := by
  let : Nonempty E := Fintype.card_pos_iff.mp (by omega)
  have hlen := ArcFaceSharpBound.total_face_darts P
  have hsumeq : (∑ f : F, 3 * (2 - (P.boundaryCount f : ℤ))) =
      ∑ f : F, ((faceDarts P f).card : ℤ) := by
    simp only [← Finset.mul_sum, ← Nat.cast_sum, hlen]
    have he := P.euler
    omega
  intro f
  have hf := (Finset.sum_eq_sum_iff_of_le (fun f (_ : f ∈ Finset.univ) ↦
    simple_face_euler_degree P hG hm hl hi f)).mp hsumeq f (Finset.mem_univ _)
  have hpositive : 0 < (faceDarts P f).card := by
    apply Finset.card_pos.mpr
    rcases P.ribbon_face_incident hG f with hz | ⟨d, hd⟩
    · omega
    · exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
  have hb := P.boundaryCount_pos f
  exact ⟨by omega, by omega⟩

/-- Distinct marked vertices on a region frontier are bounded by its darts. -/
def frontierMarks (f : F) : Finset Mark := Finset.univ.filter (fun v ↦ mark v ∈ frontier (P.face f))

theorem frontier_marks_le_darts
    (hG : G.vertices = usedMarks G Finset.univ) (H : G.OpenEdgeLocalFlatness) (f : F) :
    (frontierMarks P f).card ≤ (faceDarts P f).card := by
  have hsub : frontierMarks P f ⊆ (faceDarts P f).image P.ribbon.origin := by
    intro v hv
    have hx := (Finset.mem_filter.mp hv).2
    rw [P.face_frontier_eq_edges hG H] at hx
    obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp hx
    have hvends : v ∈ P.ribbon.ends e := by
      rw [P.ribbon_ends]
      exact (mem_endpoints _ _).mpr hxe
    obtain ⟨c, hc⟩ : ∃ c, P.side (e, c) = f := by
      rcases (P.mem_faceEdges f e).mp he with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    let d : E × Bool := (e, c)
    have hd : d ∈ faceDarts P f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
    have hend : P.ribbon.ends e = {P.ribbon.origin d, P.ribbon.origin (Budget.Map.flip d)} :=
      ends_eq_origins P.ribbon d
    rw [hend] at hvends
    rcases Finset.mem_insert.mp hvends with hv | hv
    · exact Finset.mem_image.mpr ⟨d, hd, hv.symm⟩
    · have hv' := Finset.mem_singleton.mp hv
      have ho := P.ribbon_rotation_origin (Budget.Map.flip d)
      change P.ribbon.origin (P.ribbon.facePerm d) = P.ribbon.origin (Budget.Map.flip d) at ho
      have hside : P.side (P.ribbon.facePerm d) = f :=
        (P.ribbon_side_cycle d).trans hc
      exact Finset.mem_image.mpr ⟨P.ribbon.facePerm d,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hside⟩, ho.trans hv'.symm⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

end Topo.SimpleGraphRegionDegree
