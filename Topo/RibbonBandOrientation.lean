import Topo.ClassicalInputs

/-! Arbitrary transverse reflection of each band is compensated by toggling
the new C3 side choices. C1r requires no change. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.ClassicalInputs
open MarkedSphere
variable {E : Type} [Fintype E] {G : ArcSystem E}

def transverseReflection : Rectangle ≃ₜ Rectangle :=
  (Homeomorph.refl unitInterval).prodCongr unitInterval.symmHomeomorph

def bandReparam (ε : E → Bool) (e : E) : Rectangle ≃ₜ Rectangle :=
  if ε e then transverseReflection else Homeomorph.refl Rectangle

theorem bandReparam_range (N : RegularNeighborhood G) (ε : E → Bool) (e : E) :
    Set.range (fun p ↦ N.band e (bandReparam ε e p)) = Set.range (N.band e) := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨bandReparam ε e p, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨(bandReparam ε e).symm p, by simp⟩

theorem bandReparam_attach (N : RegularNeighborhood G) (ε : E → Bool)
    (e : E) (s : unitInterval) :
    Set.range (fun t ↦ N.band e (bandReparam ε e (s, t))) =
      Set.range (fun t ↦ N.band e (s, t)) := by
  cases h : ε e
  · simp [bandReparam, h]
  · ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨unitInterval.symm t, by simp [bandReparam, h, transverseReflection]⟩
    · rintro ⟨t, rfl⟩
      refine ⟨unitInterval.symm t, ?_⟩
      simp [bandReparam, h, transverseReflection]

@[simp] theorem symm_mid : unitInterval.symm mid = mid := by
  apply Subtype.ext
  norm_num [mid, unitInterval.symm]

@[simp] theorem bandReparam_core (ε : E → Bool) (e : E) (t : unitInterval) :
    bandReparam ε e (t, mid) = (t, mid) := by
  cases h : ε e <;> simp [bandReparam, h, transverseReflection]

def RegularNeighborhood.reflectBands (N : RegularNeighborhood G) (ε : E → Bool) :
    RegularNeighborhood G where
  carrier := N.carrier
  closed := N.closed
  vertexDisk := N.vertexDisk
  vertex_embedding := N.vertex_embedding
  vertex_inside := N.vertex_inside
  vertex_boundary := N.vertex_boundary
  vertex_center := N.vertex_center
  vertex_disjoint := N.vertex_disjoint
  tail := N.tail
  head := N.head
  ends := N.ends
  band e p := N.band e (bandReparam ε e p)
  band_embedding e := (N.band_embedding e).comp (bandReparam ε e).isClosedEmbedding
  band_disjoint e f h := by
    simpa only [bandReparam_range] using N.band_disjoint e f h
  attach e v := by
    simpa only [bandReparam_range, bandReparam_attach] using N.attach e v
  core e := by
    simpa only [bandReparam_core] using N.core e
  union := by simpa only [bandReparam_range] using N.union
  graph_inside := N.graph_inside
  marks_exact := N.marks_exact
  retract := N.retract
  retract_fixed := N.retract_fixed
  deformation := N.deformation
  deformation_zero := N.deformation_zero
  deformation_one := N.deformation_one
  deformation_fixed := N.deformation_fixed

/-- Reflecting a band changes its transverse sign, and selecting the other
side cancels that change at every parameter point. -/
theorem sideCurve_reflectBands (N : RegularNeighborhood G) (ε σ : E → Bool)
    (d : E × Bool) (t : unitInterval) :
    sideCurve (N.reflectBands ε) (fun e ↦ Bool.xor (σ e) (ε e)) d t =
      sideCurve N σ d t := by
  rcases d with ⟨e, b⟩
  cases b <;> cases he : ε e <;> cases hs : σ e <;>
    simp [sideCurve, RegularNeighborhood.reflectBands, bandReparam,
      transverseReflection, he, hs]

/-- In particular, exactly the arbitrary band reflection used in the review
has an exact compensation; the longitudinal dart endpoints stay unchanged. -/
theorem sideCurve_single_reflection (N : RegularNeighborhood G) (e : E)
    (d : E × Bool) (t : unitInterval) :
    sideCurve (N.reflectBands (fun f ↦ decide (f = e)))
      (fun f ↦ decide (f = e)) d t = sideCurve N (fun _ ↦ false) d t := by
  simpa using sideCurve_reflectBands N (fun f ↦ decide (f = e)) (fun _ ↦ false) d t

/-- The elementary obstruction at the middle vertex of the review example:
a continuous sector confined to the two horizontal sides cannot cross from
the bottom side to the top side. This does not construct the full old input. -/
theorem no_sector_across_two_sides (f : C(unitInterval, ℝ))
    (hs : ∀ t, f t = -1 ∨ f t = 1) (h0 : f 0 = -1) (h1 : f 1 = 1) : False := by
  have hc : IsPreconnected (Set.range f) := (isConnected_range f.continuous).isPreconnected
  have hd : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi 0) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    change x < 0 at hx
    change 0 < x at hy
    exact (lt_trans hy hx).false
  have hsub : Set.range f ⊆ Set.Iio (0 : ℝ) ∪ Set.Ioi 0 := by
    rintro x ⟨t, rfl⟩
    rcases hs t with h | h
    · exact Or.inl (by rw [h]; norm_num)
    · exact Or.inr (by rw [h]; norm_num)
  rcases hc.subset_or_subset isOpen_Iio isOpen_Ioi hd hsub with h | h
  · have hx := h (show f 1 ∈ Set.range f from ⟨1, rfl⟩)
    change f 1 < 0 at hx
    rw [h1] at hx
    norm_num at hx
  · have hx := h (show f 0 ∈ Set.range f from ⟨0, rfl⟩)
    change 0 < f 0 at hx
    rw [h0] at hx
    norm_num at hx

end Topo.ClassicalInputs
