import Topo.OpenEdgeLocalFlatness
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.DenselyOrdered

/-! An ordinary un-oriented planar arc chart implies the minimal local-side
specification. This proves the geometric content of the supplement, without
assuming that such charts have already been constructed. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.ClassicalInputs
open MarkedSphere

abbrev OpenEdgeInterval := Set.Ioo (-1 : ℝ) 1
abbrev OpenEdgeSquare := OpenEdgeInterval × OpenEdgeInterval

def edgeChartZero : OpenEdgeInterval := ⟨0, by constructor <;> norm_num⟩

/-- A genuine open chart. The graph inside it is exactly the horizontal
axis, not merely contained in that axis. No longitudinal or transverse
orientation is fixed. -/
structure OpenEdgeChart {E : Type} [Fintype E]
    (G : ArcSystem E) (x : Space) where
  neighborhood : Set Space
  open_neighborhood : IsOpen neighborhood
  mem_neighborhood : x ∈ neighborhood
  chart : OpenEdgeSquare ≃ₜ neighborhood
  graph_axis : ∀ z, (chart z).1 ∈ G.graph ↔ (z.2 : ℝ) = 0

namespace OpenEdgeChart
variable {E : Type} [Fintype E] {G : ArcSystem E} {x : Space}
  (R : OpenEdgeChart G x)

def toSphere (z : OpenEdgeSquare) : Space := (R.chart z).1

theorem continuous_toSphere : Continuous R.toSphere :=
  continuous_subtype_val.comp R.chart.continuous

def halfSquare (b : Bool) : Set OpenEdgeSquare :=
  if b then Set.univ ×ˢ Set.Ioi edgeChartZero else Set.univ ×ˢ Set.Iio edgeChartZero

def flank (b : Bool) : Set Space := R.toSphere '' halfSquare b

theorem lower_interval_preconnected :
    IsPreconnected (Set.Iio edgeChartZero : Set OpenEdgeInterval) := by
  have hi : IsInducing (Subtype.val : OpenEdgeInterval → ℝ) := .subtypeVal
  apply hi.isPreconnected_image.mp
  have he : (Subtype.val : OpenEdgeInterval → ℝ) '' Set.Iio edgeChartZero =
      Set.Ioo (-1 : ℝ) 0 := by
    ext t
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.2.1, hz⟩
    · rintro ⟨ha, hb⟩
      exact ⟨⟨t, ha, hb.trans (by norm_num)⟩, hb, rfl⟩
  rw [he]
  exact isPreconnected_Ioo

theorem upper_interval_preconnected :
    IsPreconnected (Set.Ioi edgeChartZero : Set OpenEdgeInterval) := by
  have hi : IsInducing (Subtype.val : OpenEdgeInterval → ℝ) := .subtypeVal
  apply hi.isPreconnected_image.mp
  have he : (Subtype.val : OpenEdgeInterval → ℝ) '' Set.Ioi edgeChartZero =
      Set.Ioo (0 : ℝ) 1 := by
    ext t
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz, z.2.2⟩
    · rintro ⟨ha, hb⟩
      exact ⟨⟨t, (by norm_num : (-1 : ℝ) < 0).trans ha, hb⟩, ha, rfl⟩
  rw [he]
  exact isPreconnected_Ioo

theorem flank_preconnected (b : Bool) : IsPreconnected (R.flank b) := by
  let : ConnectedSpace OpenEdgeInterval :=
    isConnected_iff_connectedSpace.mp (isConnected_Ioo (by norm_num : (-1 : ℝ) < 1))
  cases b
  · change IsPreconnected (R.toSphere '' (Set.univ ×ˢ Set.Iio edgeChartZero))
    exact (isPreconnected_univ.prod lower_interval_preconnected).image
      R.toSphere R.continuous_toSphere.continuousOn
  · change IsPreconnected (R.toSphere '' (Set.univ ×ˢ Set.Ioi edgeChartZero))
    exact (isPreconnected_univ.prod upper_interval_preconnected).image
      R.toSphere R.continuous_toSphere.continuousOn

theorem flank_subset (b : Bool) : R.flank b ⊆ R.neighborhood \ G.graph := by
  rintro y ⟨z, hz, rfl⟩
  refine ⟨(R.chart z).2, ?_⟩
  intro hg
  have hz0 : z.2 = edgeChartZero := Subtype.ext ((R.graph_axis z).mp hg)
  cases b <;> simp [halfSquare, hz0] at hz

theorem cover : R.neighborhood \ G.graph ⊆ R.flank false ∪ R.flank true := by
  rintro y ⟨hy, hyg⟩
  let z := R.chart.symm ⟨y, hy⟩
  have hzy : R.toSphere z = y := congrArg Subtype.val (R.chart.apply_symm_apply ⟨y, hy⟩)
  have hz0 : z.2 ≠ edgeChartZero := by
    intro he
    apply hyg
    rw [← hzy]
    exact (R.graph_axis z).mpr (congrArg Subtype.val he)
  rcases lt_or_gt_of_ne hz0 with hz | hz
  · exact Or.inl ⟨z, ⟨Set.mem_univ _, hz⟩, hzy⟩
  · exact Or.inr ⟨z, ⟨Set.mem_univ _, hz⟩, hzy⟩

/-- All graph points on the axis approach each half-square. The closure is
taken in the sphere; the continuous image-closure inclusion transports it. -/
theorem axis_closure {y : Space} (hyG : y ∈ G.graph) (hy : y ∈ R.neighborhood)
    (b : Bool) : y ∈ closure (R.flank b) := by
  let z := R.chart.symm ⟨y, hy⟩
  have hzy : R.toSphere z = y := congrArg Subtype.val (R.chart.apply_symm_apply ⟨y, hy⟩)
  have hzg : (R.chart z).1 ∈ G.graph := by
    change R.toSphere z ∈ G.graph
    rw [hzy]
    exact hyG
  have hz0 : z.2 = edgeChartZero :=
    Subtype.ext ((R.graph_axis z).mp hzg)
  let g : OpenEdgeInterval → Space := fun t ↦ R.toSphere (z.1, t)
  have hg : Continuous g := R.continuous_toSphere.comp (continuous_const.prodMk continuous_id)
  have hg0 : g edgeChartZero = y := by
    change R.toSphere (z.1, edgeChartZero) = y
    rw [← hz0]
    exact hzy
  rw [← hg0]
  cases b
  · have h0 : edgeChartZero ∈ closure (Set.Iio edgeChartZero) := by
      rw [closure_Iio]
      change edgeChartZero ≤ edgeChartZero
      exact le_rfl
    have hcl := hg.continuousOn.image_closure ⟨edgeChartZero, h0, rfl⟩
    apply closure_mono (show g '' Set.Iio edgeChartZero ⊆ R.flank false from ?_) hcl
    rintro p ⟨t, ht, rfl⟩
    exact ⟨(z.1, t), ⟨Set.mem_univ _, ht⟩, rfl⟩
  · have h0 : edgeChartZero ∈ closure (Set.Ioi edgeChartZero) := by
      rw [closure_Ioi]
      change edgeChartZero ≤ edgeChartZero
      exact le_rfl
    have hcl := hg.continuousOn.image_closure ⟨edgeChartZero, h0, rfl⟩
    apply closure_mono (show g '' Set.Ioi edgeChartZero ⊆ R.flank true from ?_) hcl
    rintro p ⟨t, ht, rfl⟩
    exact ⟨(z.1, t), ⟨Set.mem_univ _, ht⟩, rfl⟩

/-- The chart supplies every field of the minimal supplement. -/
def localSides (e : E) : OpenEdgeLocalSides G e x where
  neighborhood := R.neighborhood
  open_neighborhood := R.open_neighborhood
  mem_neighborhood := R.mem_neighborhood
  flank := R.flank
  flank_preconnected := R.flank_preconnected
  flank_subset := R.flank_subset
  cover := R.cover
  axis_closure _y hy hyR b := R.axis_closure
    (Or.inl (Set.mem_iUnion.mpr ⟨e, hy.1⟩)) hyR b

end OpenEdgeChart

/-- A provider of actual local charts implies the stated C1e supplement.
This implication is proved; the chart existence itself remains classical. -/
theorem local_flatness_of_charts {E : Type} [Fintype E] (G : ArcSystem E)
    (H : ∀ (e : E) (x : Space), x ∈ (G.arc e).interior → Nonempty (OpenEdgeChart G x)) :
    G.OpenEdgeLocalFlatness := by
  intro e x hx
  obtain ⟨R⟩ := H e x hx
  exact ⟨R.localSides e⟩

/-- Actual PL normal-form charts are sufficient for the one new classical
proposition. No information about faces or ribbon labels occurs here. -/
theorem local_flatness_theorem_of_PL_charts
    (H : ∀ (E : Type) [Fintype E] (G : ArcSystem E),
      (∀ e, OctahedralPL (G.arc e).1) →
      ∀ (e : E) (x : Space), x ∈ (G.arc e).interior → Nonempty (OpenEdgeChart G x)) :
    OpenEdgeLocalFlatnessTheorem := by
  intro E _ G hPL
  exact local_flatness_of_charts G (H E G hPL)

end Topo.ClassicalInputs
