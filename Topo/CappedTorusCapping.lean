import Topo.CappedTorusHausdorff

/-! The actual embedded filling disk and the complementary compact annular
quotient.  These assertions have no curve-classification premises. -/
noncomputable section
open Set Topology

namespace Topo.CappedTorusModel.CappedPolygon

instance annulusCompact : CompactSpace OneHoledTorus.Annulus :=
  isCompact_iff_compactSpace.mp (IsCompact.of_isClosed_subset
    (isCompact_closedBall (0 : ℂ) 1)
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) (by
      intro x hx
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2))

instance oneHoledCompact : CompactSpace OneHoledTorus.Space := Quotient.compactSpace

theorem capInclude_isClosedEmbedding : IsClosedEmbedding capInclude :=
  capInclude_continuous.isClosedEmbedding capInclude_injective

theorem filling_isClosedEmbedding : IsClosedEmbedding filling :=
  filling_continuous.isClosedEmbedding filling_injective

def outside : Set Space := {y | 1 / 2 ≤ radius y}
def fillingInterior : Set Space := filling '' SurfaceCurves.diskInterior

theorem capInclude_range : Set.range capInclude = outside := by
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    induction a using Quotient.inductionOn with | _ x =>
    exact x.2.1
  · intro hy
    obtain ⟨x, rfl⟩ := projection_surjective y
    let a : OneHoledTorus.Annulus := ⟨x.1, hy, by
      simpa only [Metric.mem_closedBall, dist_zero_right] using x.2⟩
    exact ⟨OneHoledTorus.projection a, rfl⟩

def doublePoint (x : Disk) (hx : ‖x.1‖ ≤ 1 / 2) : Disk := ⟨(2 : ℝ) • x.1, by
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul]
  norm_num
  linarith⟩

theorem fillingPoint_doublePoint (x : Disk) (hx : ‖x.1‖ ≤ 1 / 2) :
    fillingPoint (doublePoint x hx) = x := by
  apply Subtype.ext
  change (1 / 2 : ℝ) • ((2 : ℝ) • x.1) = x.1
  rw [smul_smul]
  norm_num

theorem filling_range : Set.range filling = {y | radius y ≤ 1 / 2} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    change ‖(fillingPoint x).1‖ ≤ 1 / 2
    rw [fillingPoint_norm]
    have hx : ‖x.1‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using x.2
    linarith
  · intro hy
    obtain ⟨x, rfl⟩ := projection_surjective y
    change ‖x.1‖ ≤ 1 / 2 at hy
    refine ⟨doublePoint x hy, ?_⟩
    change projection (fillingPoint (doublePoint x hy)) = projection x
    rw [fillingPoint_doublePoint]

theorem fillingInterior_eq : fillingInterior = {y | radius y < 1 / 2} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ‖(fillingPoint x).1‖ < 1 / 2
    rw [fillingPoint_norm]
    change ‖x.1‖ < 1 at hx
    linarith
  · intro hy
    obtain ⟨x, rfl⟩ := projection_surjective y
    change ‖x.1‖ < 1 / 2 at hy
    refine ⟨doublePoint x (le_of_lt hy), ?_, ?_⟩
    · change ‖(2 : ℝ) • x.1‖ < 1
      rw [norm_smul]
      norm_num
      change ‖x.1‖ < 1 / 2 at hy
      linarith
    · change projection (fillingPoint (doublePoint x _)) = projection x
      rw [fillingPoint_doublePoint]

theorem fillingInterior_isOpen : IsOpen fillingInterior := by
  rw [fillingInterior_eq]
  exact isOpen_lt radius_continuous continuous_const

theorem capInclude_range_complement : Set.range capInclude = fillingInteriorᶜ := by
  rw [capInclude_range, fillingInterior_eq]
  ext y
  change (1 / 2 : ℝ) ≤ radius y ↔ ¬ radius y < 1 / 2
  exact not_lt.symm

/-- A homeomorphism onto the actual complement of the open filling disk. -/
def complementHomeomorph : OneHoledTorus.Space ≃ₜ {y : Space // y ∉ fillingInterior} :=
  capInclude_isClosedEmbedding.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr capInclude_range_complement)

theorem filling_image_boundary :
    filling '' GenusTwo.diskBoundary = capInclude '' OneHoledTorus.boundary := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ‖x.1‖ = 1 at hx
    let z : Circle := ⟨x.1, by
      change x.1 ∈ Metric.sphere (0 : ℂ) 1
      simpa only [Metric.mem_sphere, dist_zero_right] using hx⟩
    have hz : GenusTwo.boundaryPoint z = x := Subtype.ext rfl
    refine ⟨OneHoledTorus.projection (OneHoledTorus.innerPoint z), ⟨z, rfl⟩, ?_⟩
    rw [← hz]
    exact (filling_boundaryPoint z).symm
  · rintro ⟨a, ⟨z, rfl⟩, rfl⟩
    exact ⟨GenusTwo.boundaryPoint z, Circle.norm_coe z, filling_boundaryPoint z⟩

/-- The boundary becomes disk-bounding after capping.  Consequently a
bigon argument cannot treat this boundary as essential in the closed space. -/
theorem capped_boundary_boundsDisk :
    SurfaceCurves.BoundsDisk (capInclude '' OneHoledTorus.boundary) :=
  ⟨filling, filling_isClosedEmbedding.isEmbedding, filling_image_boundary⟩

theorem capped_cover : Set.range capInclude ∪ Set.range filling = Set.univ := by
  rw [capInclude_range, filling_range]
  ext y
  exact ⟨fun _ ↦ trivial, fun _ ↦ le_total (1 / 2) (radius y)⟩

theorem capped_overlap :
    Set.range capInclude ∩ Set.range filling = {y | radius y = 1 / 2} := by
  rw [capInclude_range, filling_range]
  ext y
  exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

end Topo.CappedTorusModel.CappedPolygon
