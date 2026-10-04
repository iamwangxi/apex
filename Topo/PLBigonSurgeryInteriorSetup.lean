import Topo.PLBigonSurgeryBoundaryCrossing

/-!
# Reduction of the ordinary interior bigon surgery to a purely local disk statement

Everything here is proved. Nothing is a new classical input.

* `swapBigon` and `left_meets_b_only_at_corners` give the symmetric
  statement of `right_meets_a_only_at_corners`.
* `a_inter_carrier` / `b_inter_carrier`: the bigon disk meets `a` exactly in the
  left side and `b` exactly in the right side.
* `ThinBigonDisk` is the geometric datum that is still missing.  Unlike
  `CleanDiskReplacement` it does not mention spectators: the target arc is only
  required to lie in an arbitrary open tube `T` around the stationary side.
  `InteriorThinDisk` is the project obligation (a statement about ONE bigon,
  ONE open neighbourhood `U` and ONE open tube `T`).
* `bigonSurgery_interior_of_thinDisk` proves that `InteriorThinDisk` together with
  the three frozen classical inputs gives the exact G0 target
  `InteriorBigonSurgery`; the spectator control comes from the proved
  `right_clean_tube`.
-/

noncomputable section
open Set Topology Metric

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

/-- Exchange the two sides of an empty bigon. -/
def swapBigon {a b : Arc} (W : EmptyBigon a b) : EmptyBigon b a where
  carrier := W.carrier
  patch := W.patch
  left := W.right
  right := W.left
  left_embedding := W.right_embedding
  right_embedding := W.left_embedding
  start := W.start.symm
  finish := W.finish.symm
  left_on := W.right_on
  right_on := W.left_on
  meet := by
    rw [Set.inter_comm, W.meet, W.start, W.finish]
  boundary := W.boundary.trans (Set.union_comm _ _)
  empty_inside := by
    have h := W.empty_inside
    rwa [show a.1 ∪ b.1 ∪ marks = b.1 ∪ a.1 ∪ marks by rw [Set.union_comm a.1 b.1]] at h
  boundary_marks := by
    rw [← W.start, ← W.finish]
    exact W.boundary_marks
  crossing_corner := by
    rw [← W.start]
    exact ⟨W.crossing_corner.2, W.crossing_corner.1⟩

/-- The symmetric form of `right_meets_a_only_at_corners`. -/
theorem left_meets_b_only_at_corners (hJ : JordanSchoenflies)
    {a b : Arc} (hab : FiniteCrossings a b) (W : EmptyBigon a b) :
    b.1 ∩ Set.range W.left = {W.left 0, W.left 1} := by
  have h := right_meets_a_only_at_corners hJ hab.symm (swapBigon W)
  change b.1 ∩ Set.range W.left = {W.right 0, W.right 1} at h
  rw [h, ← W.start, ← W.finish]

/-- The bigon disk meets `a` exactly in its left side. -/
theorem a_inter_carrier (hJ : JordanSchoenflies) {a b : Arc}
    (hab : FiniteCrossings a b) (W : EmptyBigon a b) :
    a.1 ∩ W.carrier = Set.range W.left := by
  apply Set.Subset.antisymm
  · rintro x ⟨hxa, hxW⟩
    by_cases hxi : x ∈ interior W.carrier
    · exact False.elim (Set.disjoint_left.mp W.empty_inside hxi
        (Or.inl (Or.inl hxa)))
    · have hxf : x ∈ frontier W.carrier := by
        rw [W.patch.closed.frontier_eq]
        exact ⟨hxW, hxi⟩
      rw [W.boundary] at hxf
      rcases hxf with hl | hr
      · exact hl
      · have hx : x ∈ a.1 ∩ Set.range W.right := ⟨hxa, hr⟩
        rw [right_meets_a_only_at_corners hJ hab W] at hx
        rcases hx with rfl | rfl
        · exact Set.mem_range_self 0
        · exact Set.mem_range_self 1
  · intro x hx
    exact ⟨W.left_on hx, left_subset_carrier W hx⟩

/-- The bigon disk meets `b` exactly in its right side. -/
theorem b_inter_carrier (hJ : JordanSchoenflies) {a b : Arc}
    (hab : FiniteCrossings a b) (W : EmptyBigon a b) :
    b.1 ∩ W.carrier = Set.range W.right := by
  apply Set.Subset.antisymm
  · rintro x ⟨hxb, hxW⟩
    by_cases hxi : x ∈ interior W.carrier
    · exact False.elim (Set.disjoint_left.mp W.empty_inside hxi
        (Or.inl (Or.inr hxb)))
    · have hxf : x ∈ frontier W.carrier := by
        rw [W.patch.closed.frontier_eq]
        exact ⟨hxW, hxi⟩
      rw [W.boundary] at hxf
      rcases hxf with hl | hr
      · have hx : x ∈ b.1 ∩ Set.range W.left := ⟨hxb, hl⟩
        rw [left_meets_b_only_at_corners hJ hab W] at hx
        rcases hx with rfl | rfl
        · exact W.start ▸ Set.mem_range_self 0
        · exact W.finish ▸ Set.mem_range_self 1
      · exact hr
  · intro x hx
    exact ⟨W.right_on hx, right_subset_carrier W hx⟩

/-- The still-missing local geometric datum.  It is a concrete witness type,
not a classical input.  The target arc is only asked to lie in the supplied open
tube `T`; spectators never occur. -/
structure ThinBigonDisk (a b : Arc) (U T : Set Space) where
  disk : Set Space
  patch : DiskPatch disk
  in_neighborhood : disk ⊆ U
  no_marks : Disjoint disk marks
  source : ProperDiskArc
  target : ProperDiskArc
  source_exact : Subtype.val '' (patch.chart '' Set.range source.param) = a.1 ∩ disk
  same_start : source.param 0 = target.param 0
  same_finish : source.param 1 = target.param 1
  target_in_tube : Subtype.val '' (patch.chart '' Set.range target.param) ⊆ T
  target_misses_b : Disjoint
    (Subtype.val '' (patch.chart '' Set.range target.param)) b.1
  deleted : ∃ x, x ∈ a.interior ∩ b.interior ∧ x ∈ disk

/-- PROJECT OBLIGATION (not a hypothesis of G0's `ClassicalSurgeryInputs`):
every interior empty bigon has a thin surgery disk inside any neighbourhood
`U` of itself, with replacement arc inside any open tube `T` around its
stationary side. -/
def InteriorThinDisk : Prop :=
  ∀ (a b : Arc), FiniteCrossings a b → ∀ W : EmptyBigon a b, InteriorBigon W →
    ∀ U : Set Space, IsOpen U → W.carrier ⊆ U → Disjoint U marks →
      ∀ T : Set Space, IsOpen T → Set.range W.right ⊆ T →
        Nonempty (ThinBigonDisk a b U T)

/-- The thin datum plus a spectator-free tube gives the full clean replacement. -/
def ThinBigonDisk.toClean {E : Type} {a b : Arc} {c : E → Arc} {U T : Set Space}
    (R : ThinBigonDisk a b U T) (hT : ∀ e, Disjoint T (c e).1) :
    CleanDiskReplacement a b c U where
  disk := R.disk
  patch := R.patch
  in_neighborhood := R.in_neighborhood
  no_marks := R.no_marks
  source := R.source
  target := R.target
  source_exact := R.source_exact
  same_start := R.same_start
  same_finish := R.same_finish
  target_misses_b := R.target_misses_b
  target_misses_spectators e := (hT e).mono_left R.target_in_tube
  deleted := R.deleted

/-- G1 reduced to the single local obligation `InteriorThinDisk`.  Crossing
control, strict decrease, spectator injections and the neighbourhood support
are all proved; only the existence of the thin disk and its arcs is assumed. -/
theorem bigonSurgery_interior_of_thinDisk (h : ClassicalSurgeryInputs)
    (hT : InteriorThinDisk) : InteriorBigonSurgery := by
  intro a b hab W hW E _ c hcb _ hac _ U hU hWU hm
  have hUm : Disjoint U marks := interiorBigon_neighborhood_unmarked W hW hm
  obtain ⟨δ, hδ, _, hdisj⟩ := right_clean_tube W hW c hcb hU hWU
  obtain ⟨R⟩ := hT a b hab W hW U hU hWU hUm (Metric.thickening δ (Set.range W.right))
    Metric.isOpen_thickening (Metric.self_subset_thickening hδ _)
  exact surgery_of_cleanDiskReplacement h.properArc h.alexander hab hac
    (R.toClean fun e ↦ (hdisj e).mono_left (Metric.thickening_subset_cthickening _ _))

end Topo.PLBigonSurgery
