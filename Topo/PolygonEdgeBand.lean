import Topo.PolygonCollar

/-! The two collars glued along a strict subarc form an embedded closed rectangle. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwo

abbrev BandHeight := Icc (-1 / 2 : ℝ) (1 / 2)
abbrev EdgeBand (a b : ℝ) := Icc a b × BandHeight

def bandTime {a b : ℝ} (ha : 0 < a) (hb : b < 1) (t : Icc a b) : unitInterval :=
  ⟨t.1, by linarith [t.2.1], by linarith [t.2.2]⟩

theorem bandTime_strict {a b : ℝ} (ha : 0 < a) (hb : b < 1) (t : Icc a b) :
    (0 : ℝ) < bandTime ha hb t ∧ (bandTime ha hb t : ℝ) < 1 := by
  dsimp [bandTime]
  constructor <;> linarith [t.2.1, t.2.2]

def heightRadius (h : BandHeight) : unitInterval := ⟨1 - |h.1|, by
  have habs : |h.1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [h.2.1], h.2.2⟩
  constructor <;> linarith [abs_nonneg h.1]⟩

theorem heightRadius_pos (h : BandHeight) : (0 : ℝ) < heightRadius h := by
  change 0 < 1 - |h.1|
  have habs : |h.1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [h.2.1], h.2.2⟩
  linarith

theorem heightRadius_one_iff (h : BandHeight) : heightRadius h = 1 ↔ h.1 = 0 := by
  rw [Subtype.ext_iff]
  change 1 - |h.1| = 1 ↔ h.1 = 0
  rw [sub_eq_self, abs_eq_zero]

theorem heightRadius_continuous : Continuous heightRadius := by
  exact (continuous_const.sub continuous_subtype_val.abs).subtype_mk _

theorem mate_ne (k : Fin 8) : mate k ≠ k := by
  fin_cases k <;> decide

def edgeBandMap {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1)
    (p : EdgeBand a b) : Space :=
  if 0 ≤ p.2.1 then
    projection (sectorPoint k (heightRadius p.2) (bandTime ha hb p.1))
  else
    projection (sectorPoint (mate k) (heightRadius p.2)
      (unitInterval.symm (bandTime ha hb p.1)))

theorem edgeBandMap_continuous {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1) :
    Continuous (edgeBandMap k ha hb) := by
  have ht : Continuous (fun p : EdgeBand a b ↦ bandTime ha hb p.1) :=
    (continuous_subtype_val.comp continuous_fst).subtype_mk _
  have hr : Continuous (fun p : EdgeBand a b ↦ heightRadius p.2) :=
    heightRadius_continuous.comp continuous_snd
  apply Continuous.if_le
    (projection_continuous.comp ((sectorPoint_continuous k).comp (hr.prodMk ht)))
    (projection_continuous.comp ((sectorPoint_continuous (mate k)).comp
      (hr.prodMk (unitInterval.continuous_symm.comp ht)))) continuous_const
    (continuous_subtype_val.comp continuous_snd)
  intro p hp
  have hrad : heightRadius p.2 = 1 := (heightRadius_one_iff _).mpr hp.symm
  change projection (sectorPoint k (heightRadius p.2) (bandTime ha hb p.1)) =
    projection (sectorPoint (mate k) (heightRadius p.2)
      (unitInterval.symm (bandTime ha hb p.1)))
  rw [hrad, sectorPoint_one, sectorPoint_one]
  exact Paired.projection_eq ⟨k, bandTime ha hb p.1, rfl, rfl⟩

theorem band_cross_ne {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1)
    (p q : EdgeBand a b) (hq : q.2.1 < 0) :
    projection (sectorPoint k (heightRadius p.2) (bandTime ha hb p.1)) ≠
      projection (sectorPoint (mate k) (heightRadius q.2)
        (unitInterval.symm (bandTime ha hb q.1))) := by
  intro h
  have hqt : (0 : ℝ) < unitInterval.symm (bandTime ha hb q.1) ∧
      (unitInterval.symm (bandTime ha hb q.1) : ℝ) < 1 := by
    rw [unitInterval.coe_symm_eq]
    have := bandTime_strict ha hb q.1
    constructor <;> linarith
  rcases (sector_projection_eq_iff (heightRadius_pos p.2)
    (bandTime_strict ha hb p.1) hqt).mp h with ⟨hr, hsame | hmate⟩
  · exact mate_ne k hsame.1.symm
  · have hqrad : heightRadius q.2 = 1 := hr.symm.trans hmate.1
    have hq0 := (heightRadius_one_iff q.2).mp hqrad
    linarith

theorem edgeBandMap_injective {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1) :
    Function.Injective (edgeBandMap k ha hb) := by
  intro p q h
  have ht (v : EdgeBand a b) := bandTime_strict ha hb v.1
  have hts (v : EdgeBand a b) :
      (0 : ℝ) < unitInterval.symm (bandTime ha hb v.1) ∧
      (unitInterval.symm (bandTime ha hb v.1) : ℝ) < 1 := by
    rw [unitInterval.coe_symm_eq]
    constructor <;> linarith [(ht v).1, (ht v).2]
  by_cases hp : 0 ≤ p.2.1 <;> by_cases hq : 0 ≤ q.2.1
  all_goals simp only [edgeBandMap, hp, hq, ↓reduceIte] at h
  · rcases (sector_projection_eq_iff (heightRadius_pos p.2) (ht p) (ht q)).mp h
        with ⟨hr, hsame | hmate⟩
    · have habs := congrArg (fun r : unitInterval ↦ (r : ℝ)) hr
      change 1 - |p.2.1| = 1 - |q.2.1| at habs
      rw [abs_of_nonneg hp, abs_of_nonneg hq] at habs
      exact Prod.ext (Subtype.ext (congrArg (fun t : unitInterval ↦ (t : ℝ)) hsame.2))
        (Subtype.ext (by linarith))
    · exact False.elim (mate_ne k hmate.2.1.symm)
  · exact False.elim (band_cross_ne k ha hb p q (lt_of_not_ge hq) h)
  · exact False.elim (band_cross_ne k ha hb q p (lt_of_not_ge hp) h.symm)
  · rcases (sector_projection_eq_iff (heightRadius_pos p.2) (hts p) (hts q)).mp h
        with ⟨hr, hsame | hmate⟩
    · have habs := congrArg (fun r : unitInterval ↦ (r : ℝ)) hr
      change 1 - |p.2.1| = 1 - |q.2.1| at habs
      rw [abs_of_neg (lt_of_not_ge hp), abs_of_neg (lt_of_not_ge hq)] at habs
      have htime := congrArg unitInterval.symm hsame.2
      simp only [unitInterval.symm_symm] at htime
      exact Prod.ext (Subtype.ext (congrArg (fun t : unitInterval ↦ (t : ℝ)) htime))
        (Subtype.ext (by linarith))
    · exact False.elim (mate_ne (mate k) hmate.2.1.symm)

theorem edgeBandMap_isClosedEmbedding {a b : ℝ} (k : Fin 8)
    (ha : 0 < a) (hb : b < 1) : IsClosedEmbedding (edgeBandMap k ha hb) :=
  (edgeBandMap_continuous k ha hb).isClosedEmbedding (edgeBandMap_injective k ha hb)

def edgeBandHomeomorph {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1) :
    EdgeBand a b ≃ₜ Set.range (edgeBandMap k ha hb) :=
  (edgeBandMap_isClosedEmbedding k ha hb).isEmbedding.toHomeomorph

theorem edgeBandMap_of_nonpos {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1)
    (p : EdgeBand a b) (hp : p.2.1 ≤ 0) :
    edgeBandMap k ha hb p = projection (sectorPoint (mate k) (heightRadius p.2)
      (unitInterval.symm (bandTime ha hb p.1))) := by
  unfold edgeBandMap
  split_ifs with h
  · have hp0 : p.2.1 = 0 := le_antisymm hp h
    rw [(heightRadius_one_iff _).mpr hp0, sectorPoint_one, sectorPoint_one]
    exact Paired.projection_eq ⟨k, bandTime ha hb p.1, rfl, rfl⟩
  · rfl

end Topo.GenusTwo
