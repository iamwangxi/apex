import Topo.OctagonRootChartCompatibility

/-! Identity/inversion alternatives for overlaps of actual edge bands. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwo.AnalyticTransitions
open HolomorphicCoordinates

theorem seamFactor_mate (k : Fin 8) : seamFactor (mate k) = seamFactor k := by
  unfold seamFactor
  rw [mate_involutive]
  congr 1
  push_cast
  ring

theorem seamExchange_mate (k : Fin 8) : seamExchange (mate k) = seamExchange k := by
  funext z
  rw [seamExchange, seamExchange, seamFactor_mate]

theorem strict_symm (t : unitInterval) (ht : (0 : ℝ) < t ∧ (t : ℝ) < 1) :
    (0 : ℝ) < unitInterval.symm t ∧ (unitInterval.symm t : ℝ) < 1 := by
  rw [unitInterval.coe_symm_eq]
  constructor <;> linarith

theorem bandCoordinate_ne_zero {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1)
    (p : EdgeBand a b) : bandComplexCoordinate k ha hb p ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [bandComplexCoordinate_norm]
  exact ne_of_gt (foldedRadius_pos p.2)

theorem bandCoordinate_not_fixed {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1)
    (p : EdgeBand a b) :
    seamExchange k (bandComplexCoordinate k ha hb p) ≠ bandComplexCoordinate k ha hb p := by
  intro h
  have hn := congrArg norm h
  rw [seamExchange_norm, bandComplexCoordinate_norm] at hn
  have hR : foldedRadius p.2 = 1 := by
    have hp := foldedRadius_pos p.2
    have hm := mul_inv_cancel₀ (ne_of_gt hp)
    rw [hn] at hm
    nlinarith
  let h0 : BandHeight := ⟨0, by norm_num⟩
  have hH : p.2 = h0 := foldedRadius_injective (hR.trans (by simp [h0, foldedRadius]))
  have hc : bandComplexCoordinate k ha hb p = (edge k (bandTime ha hb p.1)).1 := by
    rw [bandComplexCoordinate, hH]
    simp [h0, foldedRadius]
  rw [hc, seamExchange_edge] at h
  have he : edge (mate k) (unitInterval.symm (bandTime ha hb p.1)) =
      edge k (bandTime ha hb p.1) := Subtype.ext h
  exact mate_ne k (edge_interior_unique
    (strict_symm _ (bandTime_strict ha hb p.1)) he).1

theorem bandCoordinate_overlap {a b c d : ℝ} (k l : Fin 8)
    (ha : 0 < a) (hb : b < 1) (hc : 0 < c) (hd : d < 1)
    (p : EdgeBand a b) (q : EdgeBand c d)
    (h : edgeBandMap k ha hb p = edgeBandMap l hc hd q) :
    bandComplexCoordinate l hc hd q = bandComplexCoordinate k ha hb p ∨
      bandComplexCoordinate l hc hd q = seamExchange k (bandComplexCoordinate k ha hb p) := by
  by_cases hp : 0 ≤ p.2.1 <;> by_cases hq : 0 ≤ q.2.1
  · rw [edgeBandMap, ite_eq_left hp, edgeBandMap, ite_eq_left hq] at h
    rw [bandComplexCoordinate_primary k ha hb p hp, bandComplexCoordinate_primary l hc hd q hq]
    obtain ⟨hr, hsame | hpair⟩ :=
      (sector_projection_eq_iff (heightRadius_pos p.2) (bandTime_strict ha hb p.1)
        (bandTime_strict hc hd q.1)).mp h
    · left
      rw [hr, hsame.1, hsame.2]
    · right
      rw [hpair.1, sectorPoint_one]
      have hrq : heightRadius q.2 = 1 := hr.symm.trans hpair.1
      rw [hrq, sectorPoint_one, hpair.2.1, hpair.2.2, seamExchange_edge]
  · have hqneg := lt_of_not_ge hq
    rw [edgeBandMap, ite_eq_left hp, edgeBandMap, ite_eq_right hq] at h
    rw [bandComplexCoordinate_primary k ha hb p hp,
      bandComplexCoordinate_mate l hc hd q hqneg]
    obtain ⟨hr, hsame | hpair⟩ :=
      (sector_projection_eq_iff (heightRadius_pos p.2) (bandTime_strict ha hb p.1)
        (strict_symm _ (bandTime_strict hc hd q.1))).mp h
    · right
      have hl : l = mate k := by
        have he := congrArg mate hsame.1
        rw [mate_involutive l] at he
        exact he.symm
      have he : sectorPoint k (heightRadius p.2) (bandTime ha hb p.1) =
          sectorPoint (mate l) (heightRadius q.2) (unitInterval.symm (bandTime hc hd q.1)) := by
        rw [hr, hsame.1, hsame.2]
      rw [← he, hl, seamExchange_mate]
    · have hrq : heightRadius q.2 = 1 := hr.symm.trans hpair.1
      have hz := (heightRadius_one_iff q.2).mp hrq
      exfalso
      linarith
  · have hpneg := lt_of_not_ge hp
    rw [edgeBandMap, ite_eq_right hp, edgeBandMap, ite_eq_left hq] at h
    rw [bandComplexCoordinate_mate k ha hb p hpneg,
      bandComplexCoordinate_primary l hc hd q hq]
    obtain ⟨hr, hsame | hpair⟩ :=
      (sector_projection_eq_iff (heightRadius_pos p.2)
        (strict_symm _ (bandTime_strict ha hb p.1)) (bandTime_strict hc hd q.1)).mp h
    · right
      have he : sectorPoint (mate k) (heightRadius p.2) (unitInterval.symm (bandTime ha hb p.1)) =
          sectorPoint l (heightRadius q.2) (bandTime hc hd q.1) := by
        rw [hr, hsame.1, hsame.2]
      rw [← he, seamExchange_involutive]
    · have hz := (heightRadius_one_iff p.2).mp hpair.1
      exact (hp (by rw [hz])).elim
  · have hpneg := lt_of_not_ge hp
    have hqneg := lt_of_not_ge hq
    rw [edgeBandMap, ite_eq_right hp, edgeBandMap, ite_eq_right hq] at h
    rw [bandComplexCoordinate_mate k ha hb p hpneg,
      bandComplexCoordinate_mate l hc hd q hqneg]
    obtain ⟨hr, hsame | hpair⟩ :=
      (sector_projection_eq_iff (heightRadius_pos p.2)
        (strict_symm _ (bandTime_strict ha hb p.1))
        (strict_symm _ (bandTime_strict hc hd q.1))).mp h
    · left
      have hkl : k = l := mate_involutive.injective hsame.1
      have he : sectorPoint (mate k) (heightRadius p.2) (unitInterval.symm (bandTime ha hb p.1)) =
          sectorPoint (mate l) (heightRadius q.2) (unitInterval.symm (bandTime hc hd q.1)) := by
        rw [hr, hsame.1, hsame.2]
      rw [he, hkl]
    · have hz := (heightRadius_one_iff p.2).mp hpair.1
      exact (hp (by rw [hz])).elim

theorem edge_target_representation {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1)
    (hab : a < b) (w : ℂ) (hw : w ∈ (conformalEdgeChart k ha hb hab).target) :
    ∃ p : conformalBandDomain k ha hb,
      (conformalEdgeChart k ha hb hab).symm w = conformalSourceMap k ha hb p ∧
      w = bandComplexCoordinate k ha hb p.1.1 := by
  have hx := (conformalEdgeChart k ha hb hab).map_target hw
  rw [conformalEdgeChart_source] at hx
  obtain ⟨p, hp⟩ := hx
  refine ⟨p, hp.symm, ?_⟩
  have he := conformalEdgeChart_apply k ha hb hab p
  rw [hp, (conformalEdgeChart k ha hb hab).right_inv hw] at he
  exact he

end Topo.GenusTwo.AnalyticTransitions
