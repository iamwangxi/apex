import Topo.PolygonBoundary
import Mathlib.Topology.Piecewise

/-! Radial collar coordinates for the circular polygon. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwo

def sectorPoint (k : Fin 8) (r t : unitInterval) : Disk :=
  ⟨(r : ℂ) * (edge k t).1, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul]
    have he : ‖(edge k t).1‖ = 1 := edge_on_boundary k t
    simpa [he, Complex.norm_real, abs_of_nonneg r.2.1] using r.2.2⟩

theorem sectorPoint_norm (k : Fin 8) (r t : unitInterval) :
    ‖(sectorPoint k r t).1‖ = r := by
  change ‖(r : ℂ) * (edge k t).1‖ = r
  rw [norm_mul, show ‖(edge k t).1‖ = 1 from edge_on_boundary k t]
  simp [Complex.norm_real, abs_of_nonneg r.2.1]

theorem sectorPoint_continuous (k : Fin 8) :
    Continuous (fun p : unitInterval × unitInterval ↦ sectorPoint k p.1 p.2) := by
  unfold sectorPoint
  exact ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_subtype_val.comp ((edge_continuous k).comp continuous_snd))).subtype_mk _

@[simp] theorem sectorPoint_zero (k : Fin 8) (t : unitInterval) :
    (sectorPoint k 0 t).1 = 0 := by simp [sectorPoint]

@[simp] theorem sectorPoint_one (k : Fin 8) (t : unitInterval) :
    sectorPoint k 1 t = edge k t := by
  apply Subtype.ext
  simp [sectorPoint]

theorem sectorPoint_eq {k l : Fin 8} {r s t u : unitInterval}
    (hr : (0 : ℝ) < r) (h : sectorPoint k r t = sectorPoint l s u) :
    r = s ∧ edge k t = edge l u := by
  have hrs : r = s := Subtype.ext (by
    have hn := congrArg (fun z : Disk ↦ ‖z.1‖) h
    simpa only [sectorPoint_norm] using hn)
  subst s
  refine ⟨rfl, Subtype.ext ?_⟩
  have he := congrArg (fun z : Disk ↦ z.1) h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hr)) he

theorem edge_injective (k : Fin 8) : Function.Injective (edge k) := by
  intro t s h
  rcases edge_eq_coordinates h with he | he | he
  · exact Subtype.ext (by linarith)
  · exfalso
    linarith [he.1, he.2, t.2.1, t.2.2, s.2.1, s.2.2]
  · exfalso
    linarith [he.1, he.2, t.2.1, t.2.2, s.2.1, s.2.2]

theorem disk_eq_sectors : (Set.univ : Set Disk) =
    ⋃ k : Fin 8, Set.range (fun p : unitInterval × unitInterval ↦ sectorPoint k p.1 p.2) := by
  apply Set.Subset.antisymm
  · intro x _
    by_cases hx : x.1 = 0
    · exact Set.mem_iUnion.mpr ⟨0, (0, 0), Subtype.ext (by simpa using hx.symm)⟩
    · have hn : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      let r : unitInterval := ⟨‖x.1‖, norm_nonneg _, by
        simpa only [Metric.mem_closedBall, dist_zero_right] using x.2⟩
      let z : Circle := ⟨x.1 / (‖x.1‖ : ℂ), by
        change x.1 / (‖x.1‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
        rw [Metric.mem_sphere, dist_zero_right, norm_div]
        simp [Complex.norm_real, hn]⟩
      obtain ⟨k, t, ht⟩ := circle_octagon_surjective z
      refine Set.mem_iUnion.mpr ⟨k, (r, t), Subtype.ext ?_⟩
      change (‖x.1‖ : ℂ) * (Circle.exp _ : ℂ) = x.1
      rw [ht]
      change (‖x.1‖ : ℂ) * (x.1 / (‖x.1‖ : ℂ)) = x.1
      field_simp [Complex.ofReal_ne_zero.mpr hn]
  · exact Set.subset_univ _

abbrev CollarRadius := Icc (1 / 2 : ℝ) 1

def collarRadius (r : CollarRadius) : unitInterval := ⟨r.1, by linarith [r.2.1], r.2.2⟩

def collarSector (k : Fin 8) (p : CollarRadius × unitInterval) : Disk :=
  sectorPoint k (collarRadius p.1) p.2

theorem collarSector_continuous (k : Fin 8) : Continuous (collarSector k) :=
  (sectorPoint_continuous k).comp
    (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk continuous_snd)

theorem collarSector_injective (k : Fin 8) : Function.Injective (collarSector k) := by
  intro p q h
  have hp : (0 : ℝ) < collarRadius p.1 := by
    change 0 < p.1.1
    linarith [p.1.2.1]
  obtain ⟨hr, ht⟩ := sectorPoint_eq hp h
  exact Prod.ext (Subtype.ext (congrArg (fun r : unitInterval ↦ (r : ℝ)) hr))
    (edge_injective k ht)

theorem collarSector_isClosedEmbedding (k : Fin 8) : IsClosedEmbedding (collarSector k) :=
  (collarSector_continuous k).isClosedEmbedding (collarSector_injective k)

def collarSectorHomeomorph (k : Fin 8) :
    (CollarRadius × unitInterval) ≃ₜ Set.range (collarSector k) :=
  (collarSector_isClosedEmbedding k).isEmbedding.toHomeomorph

theorem projection_norm_eq {x y : Disk} (h : projection x = projection y) :
    ‖x.1‖ = ‖y.1‖ := by
  rcases related_eq_or_boundary ((projection_eq_iff x y).mp h) with rfl | h
  · rfl
  · exact h.1.trans h.2.symm

theorem sector_projection_eq_iff {k l : Fin 8} {r s t u : unitInterval}
    (hr : (0 : ℝ) < r) (ht : (0 : ℝ) < t ∧ (t : ℝ) < 1)
    (hu : (0 : ℝ) < u ∧ (u : ℝ) < 1) :
    projection (sectorPoint k r t) = projection (sectorPoint l s u) ↔
      r = s ∧ ((k = l ∧ t = u) ∨ (r = 1 ∧ l = mate k ∧ u = unitInterval.symm t)) := by
  constructor
  · intro h
    have hrs : r = s := Subtype.ext (by simpa only [sectorPoint_norm] using projection_norm_eq h)
    subst s
    refine ⟨rfl, ?_⟩
    by_cases hr1 : r = 1
    · subst r
      simp only [sectorPoint_one] at h
      rcases (edge_interior_fiber k t ht (edge l u)).mp h with he | he
      · left
        exact edge_interior_unique ht he.symm
      · right
        obtain ⟨hl, hut⟩ := edge_interior_unique hu he
        exact ⟨rfl, hl, hut⟩
    · have hrlt : (r : ℝ) < 1 := lt_of_le_of_ne r.2.2
        (fun hh ↦ hr1 (Subtype.ext hh))
      have he : sectorPoint k r t = sectorPoint l r u :=
        (interior_fiber (by simpa only [sectorPoint_norm] using hrlt)).mp h
      exact Or.inl (edge_interior_unique ht (sectorPoint_eq hr he).2)
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
    · rfl
    · simp only [sectorPoint_one]
      exact Paired.projection_eq ⟨k, t, rfl, rfl⟩

end Topo.GenusTwo
