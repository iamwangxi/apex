import Topo.PLBigonSurgeryInteriorGeometry
import Topo.BranchedArcLiftSphereDisk
import Topo.DiskPatchCoordinates
import Mathlib.Analysis.Complex.Convex

/-!
# Empty disks cannot have a transverse crossing on a single boundary side

The openness of embedded disk interiors is the proved two-dimensional
consequence of Jordan--Schoenflies from BranchedArcLift, not an additional input.
-/

noncomputable section
open Set Topology Metric

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

/-- An actual disk patch is the closure of its actual ambient interior. -/
theorem diskPatch_regular {D : Set Space} (P : DiskPatch D) :
    closure (interior D) = D := by
  let q := DiskArc.Patch.patchCoordinates P
  have hi : q.map '' SurfaceCurves.diskInterior = interior D := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (q.inside z).mpr hz
    · intro hx
      let z := q.equiv.symm ⟨x, interior_subset hx⟩
      refine ⟨z, ?_, ?_⟩
      · apply (q.inside z).mp
        simpa only [z, Homeomorph.apply_symm_apply] using hx
      · change (q.equiv (q.equiv.symm ⟨x, interior_subset hx⟩)).1 = x
        simp
  rw [← hi, (q.map.continuous.isClosedEmbedding q.injective).closure_image_eq,
    GenusTwoPreimages.diskInterior_dense, Set.image_univ]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact (q.equiv z).2
  · intro hx
    exact ⟨q.equiv.symm ⟨x, hx⟩, by simp [DiskArc.Patch.Coordinates.map]⟩

def roundSquareCoord (u : ℝ) (hu : |u| ≤ 1) : unitInterval :=
  ⟨1 / 2 + u / 4, by constructor <;> linarith [(abs_le.mp hu).1, (abs_le.mp hu).2]⟩

def roundSquare (z : GenusTwo.Disk) : Rectangle :=
  (roundSquareCoord z.1.re ((Complex.abs_re_le_norm z.1).trans
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using z.2)),
   roundSquareCoord z.1.im ((Complex.abs_im_le_norm z.1).trans
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using z.2)))

theorem roundSquare_continuous : Continuous roundSquare := by
  unfold roundSquare roundSquareCoord
  apply Continuous.prodMk <;> apply Continuous.subtype_mk <;> fun_prop

theorem roundSquare_injective : Function.Injective roundSquare := by
  intro z w he
  have hr := congrArg (fun p : Rectangle ↦ (p.1 : ℝ)) he
  have hi := congrArg (fun p : Rectangle ↦ (p.2 : ℝ)) he
  apply Subtype.ext
  apply Complex.ext
  · dsimp [roundSquare, roundSquareCoord] at hr
    linarith
  · dsimp [roundSquare, roundSquareCoord] at hi
    linarith

@[simp] theorem roundSquare_zero : roundSquare ⟨0, by simp⟩ = (mid, mid) := by
  apply Prod.ext <;> apply Subtype.ext <;> norm_num [roundSquare, roundSquareCoord, mid]

def roundCrossingChart {c : Rectangle → Space} (hc : Continuous c) :
    C(GenusTwo.Disk, Space) := ⟨c ∘ roundSquare, hc.comp roundSquare_continuous⟩

theorem roundCrossing_horizontal {a : Arc} {c : Rectangle → Space}
    (hc : Continuous c)
    (ha : a.1 ∩ Set.range c = Set.range (fun t ↦ c (t, mid)))
    {z : GenusTwo.Disk} (hz : z.1.im = 0) : roundCrossingChart hc z ∈ a.1 := by
  have he : (roundSquare z).2 = mid := by
    apply Subtype.ext
    norm_num [roundSquare, roundSquareCoord, mid, hz]
  have hh : roundCrossingChart hc z ∈ a.1 ∩ Set.range c := by
    rw [ha]
    exact ⟨(roundSquare z).1, congrArg c (Prod.ext rfl he.symm)⟩
  exact hh.1

theorem roundCrossing_vertical_iff {b : Arc} {c : Rectangle → Space}
    (hc : IsClosedEmbedding c)
    (hb : b.1 ∩ Set.range c = Set.range (fun t ↦ c (mid, t)))
    (z : GenusTwo.Disk) : roundCrossingChart hc.continuous z ∈ b.1 ↔ z.1.re = 0 := by
  constructor
  · intro hz
    have he : roundCrossingChart hc.continuous z ∈ b.1 ∩ Set.range c :=
      ⟨hz, Set.mem_range_self (roundSquare z)⟩
    rw [hb] at he
    obtain ⟨t, ht⟩ := he
    have hr := congrArg (fun p : Rectangle ↦ (p.1 : ℝ)) (hc.injective ht)
    dsimp [roundSquare, roundSquareCoord, mid, roundCrossingChart] at hr
    linarith
  · intro hz
    have he : (roundSquare z).1 = mid := by
      apply Subtype.ext
      norm_num [roundSquare, roundSquareCoord, mid, hz]
    have hh : roundCrossingChart hc.continuous z ∈ b.1 ∩ Set.range c := by
      rw [hb]
      exact ⟨(roundSquare z).2, congrArg c (Prod.ext he.symm rfl)⟩
    exact hh.1

def halfDisk (positive : Bool) : Set GenusTwo.Disk :=
  {z | ‖z.1‖ < 1 ∧ if positive then 0 < z.1.re else z.1.re < 0}

theorem halfDisk_preconnected (positive : Bool) : IsPreconnected (halfDisk positive) := by
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  have he : Subtype.val '' halfDisk positive = Metric.ball (0 : ℂ) 1 ∩
      {z : ℂ | if positive then 0 < z.re else z.re < 0} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨mem_ball_zero_iff.mpr hw.1, hw.2⟩
    · rintro ⟨hz, hs⟩
      exact ⟨⟨z, Metric.ball_subset_closedBall hz⟩,
        ⟨mem_ball_zero_iff.mp hz, hs⟩, rfl⟩
  rw [he]
  cases positive
  · exact ((convex_ball (0 : ℂ) 1).inter (convex_halfSpace_re_lt 0)).isPreconnected
  · exact ((convex_ball (0 : ℂ) 1).inter (convex_halfSpace_re_gt 0)).isPreconnected

def halfDiskPoint (positive : Bool) : GenusTwo.Disk :=
  ⟨if positive then (1 / 2 : ℂ) else (-1 / 2 : ℂ), by
    cases positive <;> norm_num [Metric.mem_closedBall, dist_zero_right]⟩

theorem halfDiskPoint_mem (positive : Bool) : halfDiskPoint positive ∈ halfDisk positive := by
  cases positive <;> norm_num [halfDiskPoint, halfDisk]

@[simp] theorem halfDiskPoint_im (positive : Bool) : (halfDiskPoint positive).1.im = 0 := by
  cases positive <;> norm_num [halfDiskPoint]

/-- In a genuine crossing chart, a regular closed disk whose local boundary
lies on only the stationary axis cannot have empty interior relative to both
crossing arcs. The two half disks supply the missing local separation proof. -/
theorem crossing_not_on_single_boundary_side (hJ : JordanSchoenflies)
    {D : Set Space} (P : DiskPatch D) {a b : Arc} {x : Space}
    (hx : x ∈ frontier D) (havoid : Disjoint (interior D) (a.1 ∪ b.1))
    {c : Rectangle → Space} (hc : IsClosedEmbedding c) (hc0 : c (mid, mid) = x)
    (ha : a.1 ∩ Set.range c = Set.range (fun t ↦ c (t, mid)))
    (hb : b.1 ∩ Set.range c = Set.range (fun t ↦ c (mid, t)))
    (hboundary : frontier D ∩ Set.range c ⊆ b.1) : False := by
  let F := roundCrossingChart hc.continuous
  have hFi : Function.Injective F := hc.injective.comp roundSquare_injective
  have hFo : IsOpen (F '' SurfaceCurves.diskInterior) :=
    GenusTwoPreimages.sphere_embedded_disk_interior_open hJ F hFi
  have hFrange : Set.range F ⊆ Set.range c := by
    rintro y ⟨z, rfl⟩
    exact Set.mem_range_self (roundSquare z)
  have hhalf : ∀ positive, F '' halfDisk positive ⊆ Dᶜ := by
    intro positive
    have hpre := (halfDisk_preconnected positive).image F F.continuous.continuousOn
    have hcover : F '' halfDisk positive ⊆ interior D ∪ Dᶜ := by
      rintro y ⟨z, hz, rfl⟩
      have hzr : z.1.re ≠ 0 := by
        cases positive
        · exact ne_of_lt hz.2
        · exact (ne_of_lt hz.2).symm
      have hnb : F z ∉ b.1 := fun h ↦ hzr ((roundCrossing_vertical_iff hc hb z).mp h)
      have hnfront : F z ∉ frontier D := fun h ↦
        hnb (hboundary ⟨h, hFrange (Set.mem_range_self z)⟩)
      by_cases hzD : F z ∈ D
      · left
        by_contra hn
        exact hnfront (P.closed.frontier_eq ▸ (show F z ∈ D \ interior D from ⟨hzD, hn⟩))
      · exact Or.inr hzD
    have hdis : Disjoint (interior D) Dᶜ :=
      Set.disjoint_left.mpr (fun _ hi hn ↦ hn (interior_subset hi))
    rcases hpre.subset_or_subset isOpen_interior P.closed.isOpen_compl hdis hcover with hi | ho
    · have hq := hi (Set.mem_image_of_mem F (halfDiskPoint_mem positive))
      have hqa := roundCrossing_horizontal hc.continuous ha (halfDiskPoint_im positive)
      exact False.elim (Set.disjoint_left.mp havoid hq (Or.inl hqa))
    · exact ho
  have hd : Disjoint (F '' SurfaceCurves.diskInterior) (interior D) := by
    apply Set.disjoint_left.mpr
    rintro y ⟨z, hz, rfl⟩ hy
    by_cases hzr : z.1.re = 0
    · exact Set.disjoint_left.mp havoid hy
        (Or.inr ((roundCrossing_vertical_iff hc hb z).mpr hzr))
    rcases lt_or_gt_of_ne hzr with hl | hr
    · exact hhalf false ⟨z, ⟨hz, hl⟩, rfl⟩ (interior_subset hy)
    · exact hhalf true ⟨z, ⟨hz, hr⟩, rfl⟩ (interior_subset hy)
  have hxI : x ∈ closure (interior D) := by
    rw [diskPatch_regular P]
    simpa only [P.closed.closure_eq] using frontier_subset_closure hx
  have hxO : x ∈ F '' SurfaceCurves.diskInterior := by
    refine ⟨⟨0, by simp⟩, ?_, ?_⟩
    · change ‖(0 : ℂ)‖ < 1
      simp
    · simpa only [F, roundCrossingChart, ContinuousMap.coe_mk, Function.comp_apply,
        roundSquare_zero] using hc0
  obtain ⟨y, hyO, hyI⟩ := mem_closure_iff.mp hxI _ hFo hxO
  exact Set.disjoint_left.mp hd hyO hyI

/-- The full stationary side meets the moving arc only at its two corners.
This is proved from genuine transverse charts and the empty disk interior. -/
theorem right_meets_a_only_at_corners (hJ : JordanSchoenflies)
    {a b : Arc} (hab : FiniteCrossings a b) (W : EmptyBigon a b) :
    a.1 ∩ Set.range W.right = {W.left 0, W.left 1} := by
  apply Set.Subset.antisymm
  · rintro x ⟨hxa, hxr⟩
    by_contra hn
    have hxleft : x ∉ Set.range W.left := fun hx ↦ hn (W.meet ▸ ⟨hx, hxr⟩)
    have hxm : x ∉ marks := by
      intro hm
      exact hn (W.boundary_marks ⟨right_subset_carrier W hxr, hm⟩)
    have hcross := hab.2 x ⟨⟨hxa, hxm⟩, ⟨W.right_on hxr, hxm⟩⟩
    have hleftclosed := W.left.continuous.isClosedEmbedding W.left_embedding
    obtain ⟨c, hc, hc0, hsub, _, ha, hb⟩ :=
      crossingChart_restrict hcross hleftclosed.isClosed_range.isOpen_compl hxleft
    apply crossing_not_on_single_boundary_side hJ W.patch
      (W.boundary ▸ Or.inr hxr) (W.empty_inside.mono_right Set.subset_union_left) hc hc0 ha hb
    intro y hy
    rcases W.boundary ▸ hy.1 with hl | hr
    · exact False.elim (hsub hy.2 hl)
    · exact W.right_on hr
  · rintro x (rfl | rfl)
    · exact ⟨W.left_on (Set.mem_range_self 0), 0, W.start.symm⟩
    · exact ⟨W.left_on (Set.mem_range_self 1), 1, W.finish.symm⟩

end Topo.PLBigonSurgery
