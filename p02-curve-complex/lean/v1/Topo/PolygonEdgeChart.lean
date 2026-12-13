import Topo.PolygonEdgePatch

/-! Complex charts at all strict edge points. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwo

def edgeBandInterior (a b : ℝ) : Set (EdgeBand a b) :=
  {p | a < p.1.1 ∧ p.1.1 < b ∧ |p.2.1| < 1 / 2}

theorem edgeBandInterior_nonempty {a b : ℝ} (hab : a < b) :
    Nonempty (edgeBandInterior a b) := by
  refine ⟨⟨(⟨(a + b) / 2, by constructor <;> linarith⟩,
    ⟨0, by constructor <;> norm_num⟩), ?_⟩⟩
  exact ⟨by linarith, by linarith, by norm_num⟩

def edgeBandCoordinate {a b : ℝ} (p : edgeBandInterior a b) : ℝ × ℝ :=
  (p.1.1.1, p.1.2.1)

theorem edgeBandCoordinate_isEmbedding {a b : ℝ} : IsEmbedding (@edgeBandCoordinate a b) := by
  have ht : IsEmbedding (Subtype.val : Icc a b → ℝ) := IsEmbedding.subtypeVal
  have hh : IsEmbedding (Subtype.val : BandHeight → ℝ) := IsEmbedding.subtypeVal
  exact (ht.prodMap hh).comp IsEmbedding.subtypeVal

theorem edgeBandCoordinate_range {a b : ℝ} : Set.range (@edgeBandCoordinate a b) =
    {p : ℝ × ℝ | a < p.1 ∧ p.1 < b ∧ |p.2| < 1 / 2} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact q.2
  · intro hp
    refine ⟨⟨(⟨p.1, hp.1.le, hp.2.1.le⟩, ⟨p.2, ?_⟩), hp⟩, rfl⟩
    have hh := abs_lt.mp hp.2.2
    constructor <;> linarith [hh.1, hh.2]

theorem edgeBandCoordinate_isOpenEmbedding {a b : ℝ} :
    IsOpenEmbedding (@edgeBandCoordinate a b) := by
  refine ⟨edgeBandCoordinate_isEmbedding, ?_⟩
  rw [edgeBandCoordinate_range]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const))

def edgeBandInteriorMap {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1) :
    edgeBandInterior a b → Space := edgeBandMap k ha hb ∘ Subtype.val

theorem edgeBandInteriorMap_isEmbedding {a b : ℝ} (k : Fin 8)
    (ha : 0 < a) (hb : b < 1) : IsEmbedding (edgeBandInteriorMap k ha hb) :=
  (edgeBandMap_isClosedEmbedding k ha hb).isEmbedding.comp IsEmbedding.subtypeVal

theorem edgeBandInteriorMap_range {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1) :
    Set.range (edgeBandInteriorMap k ha hb) = projection '' edgePatch k a b := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    have hr : (1 / 2 : ℝ) < heightRadius p.1.2 := by
      change 1 / 2 < 1 - |p.1.2.1|
      linarith [p.2.2.2]
    change edgeBandMap k ha hb p.1 ∈ projection '' edgePatch k a b
    unfold edgeBandMap
    split_ifs
    · exact ⟨sectorPoint k (heightRadius p.1.2) (bandTime ha hb p.1.1),
        (edgePatch_sector_iff ha hb (heightRadius p.1.2, bandTime ha hb p.1.1)).mpr
        ⟨hr, Or.inl ⟨rfl, p.2.1, p.2.2.1⟩⟩, rfl⟩
    · exact ⟨sectorPoint (mate k) (heightRadius p.1.2)
        (unitInterval.symm (bandTime ha hb p.1.1)),
        (edgePatch_sector_iff ha hb (heightRadius p.1.2,
          unitInterval.symm (bandTime ha hb p.1.1))).mpr
        ⟨hr, Or.inr ⟨rfl, by simpa only [unitInterval.symm_symm, bandTime] using p.2.1,
          by simpa only [unitInterval.symm_symm, bandTime] using p.2.2.1⟩⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hxall : x ∈ ⋃ l : Fin 8, Set.range
        (fun p : unitInterval × unitInterval ↦ sectorPoint l p.1 p.2) := by
      rw [← disk_eq_sectors]
      trivial
    obtain ⟨l, ⟨r, t⟩, rfl⟩ := Set.mem_iUnion.mp hxall
    have hg := (edgePatch_sector_iff ha hb (r, t)).mp hx
    rcases hg.2 with ⟨hl, hat, htb⟩ | ⟨hl, hat, htb⟩
    · subst l
      let T : Icc a b := ⟨t, hat.le, htb.le⟩
      let H : BandHeight := ⟨1 - r, by constructor <;> linarith [r.2.2, hg.1]⟩
      have hpos : 0 ≤ H.1 := by dsimp [H]; linarith [r.2.2]
      let p : edgeBandInterior a b := ⟨(T, H), hat, htb, by
        rw [abs_of_nonneg hpos]
        dsimp [H]
        linarith [hg.1]⟩
      have hrad : heightRadius H = r := Subtype.ext (by
        change 1 - |H.1| = r
        rw [abs_of_nonneg hpos]
        dsimp [H]
        ring)
      refine ⟨p, ?_⟩
      change edgeBandMap k ha hb (T, H) = projection (sectorPoint k r t)
      simp only [edgeBandMap, hpos, ↓reduceIte, hrad]
      rfl
    · subst l
      let T : Icc a b := ⟨unitInterval.symm t, hat.le, htb.le⟩
      let H : BandHeight := ⟨(r : ℝ) - 1, by constructor <;> linarith [r.2.2, hg.1]⟩
      have hneg : H.1 ≤ 0 := by dsimp [H]; linarith [r.2.2]
      let p : edgeBandInterior a b := ⟨(T, H), hat, htb, by
        rw [abs_of_nonpos hneg]
        dsimp [H]
        linarith [hg.1]⟩
      have hrad : heightRadius H = r := Subtype.ext (by
        change 1 - |H.1| = r
        rw [abs_of_nonpos hneg]
        dsimp [H]
        ring)
      refine ⟨p, ?_⟩
      change edgeBandMap k ha hb (T, H) = projection (sectorPoint (mate k) r t)
      rw [edgeBandMap_of_nonpos k ha hb (T, H) hneg, hrad]
      have ht : bandTime ha hb T = unitInterval.symm t := Subtype.ext rfl
      rw [ht, unitInterval.symm_symm]

theorem edgeBandInteriorMap_isOpenEmbedding {a b : ℝ} (k : Fin 8)
    (ha : 0 < a) (hb : b < 1) : IsOpenEmbedding (edgeBandInteriorMap k ha hb) := by
  refine ⟨edgeBandInteriorMap_isEmbedding k ha hb, ?_⟩
  rw [edgeBandInteriorMap_range]
  exact quotient_edgePatch_isOpen ha hb

def edgeChart {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1) (hab : a < b) :
    OpenPartialHomeomorph Space ℂ := by
  letI := edgeBandInterior_nonempty hab
  let e := edgeBandCoordinate_isOpenEmbedding.toOpenPartialHomeomorph
    (@edgeBandCoordinate a b)
  exact (edgeBandInteriorMap_isOpenEmbedding k ha hb |>.toOpenPartialHomeomorph
    (edgeBandInteriorMap k ha hb)).symm.trans
      (e.transHomeomorph Complex.equivRealProdCLM.toHomeomorph.symm)

theorem edgeChart_source {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1) (hab : a < b) :
    (edgeChart k ha hb hab).source = projection '' edgePatch k a b := by
  simp [edgeChart, edgeBandInteriorMap_range]

theorem edgeChart_contains {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1) (hab : a < b)
    (t : unitInterval) (hat : a < t) (htb : (t : ℝ) < b) :
    projection (edge k t) ∈ (edgeChart k ha hb hab).source := by
  rw [edgeChart_source]
  refine ⟨edge k t, ?_, rfl⟩
  have hg : GoodSector k a b k (1, t) := ⟨by norm_num, Or.inl ⟨rfl, hat, htb⟩⟩
  simpa only [sectorPoint_one] using (edgePatch_sector_iff ha hb (1, t)).mpr hg

end Topo.GenusTwo
