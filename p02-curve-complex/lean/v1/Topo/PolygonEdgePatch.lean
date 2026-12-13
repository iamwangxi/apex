import Topo.PolygonEdgeBand

/-! Open saturated neighborhoods of the interiors of the paired edges. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwo

def GoodSector (k : Fin 8) (a b : ℝ) (l : Fin 8)
    (p : unitInterval × unitInterval) : Prop :=
  (1 / 2 : ℝ) < p.1 ∧
    ((l = k ∧ a < p.2 ∧ (p.2 : ℝ) < b) ∨
      (l = mate k ∧ a < unitInterval.symm p.2 ∧ (unitInterval.symm p.2 : ℝ) < b))

theorem goodSector_isOpen (k : Fin 8) (a b : ℝ) (l : Fin 8) :
    IsOpen {p | GoodSector k a b l p} := by
  have hr : Continuous (fun p : unitInterval × unitInterval ↦ (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have ht : Continuous (fun p : unitInterval × unitInterval ↦ (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hs : Continuous (fun p : unitInterval × unitInterval ↦ (unitInterval.symm p.2 : ℝ)) :=
    continuous_subtype_val.comp (unitInterval.continuous_symm.comp continuous_snd)
  exact (isOpen_lt continuous_const hr).inter
    ((isOpen_const.inter ((isOpen_lt continuous_const ht).inter (isOpen_lt ht continuous_const))).union
      (isOpen_const.inter ((isOpen_lt continuous_const hs).inter (isOpen_lt hs continuous_const))))

def edgePatch (k : Fin 8) (a b : ℝ) : Set Disk :=
  (⋃ l : Fin 8, (fun p : unitInterval × unitInterval ↦ sectorPoint l p.1 p.2) ''
    {p | ¬ GoodSector k a b l p})ᶜ

theorem edgePatch_isOpen (k : Fin 8) (a b : ℝ) : IsOpen (edgePatch k a b) := by
  unfold edgePatch
  rw [isOpen_compl_iff]
  apply isClosed_iUnion_of_finite
  intro l
  exact (((goodSector_isOpen k a b l).isClosed_compl.isCompact).image
    (sectorPoint_continuous l)).isClosed

theorem goodSector_strict {k l : Fin 8} {a b : ℝ} {p : unitInterval × unitInterval}
    (ha : 0 < a) (hb : b < 1) (h : GoodSector k a b l p) :
    (0 : ℝ) < p.1 ∧ (0 : ℝ) < p.2 ∧ (p.2 : ℝ) < 1 := by
  refine ⟨by linarith [h.1], ?_⟩
  rcases h.2 with ⟨_, hat, htb⟩ | ⟨_, hat, htb⟩
  · constructor <;> linarith
  · rw [unitInterval.coe_symm_eq] at hat htb
    constructor <;> linarith

theorem edgePatch_sector_iff {k l : Fin 8} {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    (p : unitInterval × unitInterval) :
    sectorPoint l p.1 p.2 ∈ edgePatch k a b ↔ GoodSector k a b l p := by
  constructor
  · intro h
    by_contra hp
    exact h (Set.mem_iUnion.mpr ⟨l, p, hp, rfl⟩)
  · intro hp hbad
    obtain ⟨m, q, hq, he⟩ := Set.mem_iUnion.mp hbad
    have hstrict := goodSector_strict ha hb hp
    obtain ⟨hr, het⟩ := sectorPoint_eq hstrict.1 he.symm
    obtain ⟨hl, ht⟩ := edge_interior_unique hstrict.2 het
    subst m
    have hpq : p = q := Prod.ext hr ht
    exact hq (hpq ▸ hp)

theorem goodSector_mate {k l : Fin 8} {a b : ℝ} {r t : unitInterval}
    (h : GoodSector k a b l (r, t)) :
    GoodSector k a b (mate l) (r, unitInterval.symm t) := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with ⟨rfl, hat, htb⟩ | ⟨rfl, hat, htb⟩
  · right
    exact ⟨rfl, by simpa only [unitInterval.symm_symm] using hat,
      by simpa only [unitInterval.symm_symm] using htb⟩
  · left
    exact ⟨mate_involutive k, hat, htb⟩

theorem edgePatch_saturated {k : Fin 8} {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    projection ⁻¹' (projection '' edgePatch k a b) = edgePatch k a b := by
  ext x
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hyall : y ∈ ⋃ l : Fin 8, Set.range
        (fun p : unitInterval × unitInterval ↦ sectorPoint l p.1 p.2) := by
      rw [← disk_eq_sectors]
      trivial
    obtain ⟨l, ⟨r, t⟩, rfl⟩ := Set.mem_iUnion.mp hyall
    have hg := (edgePatch_sector_iff ha hb (r, t)).mp hy
    have hs := goodSector_strict ha hb hg
    rcases (projection_eq_normalForm _ _).mp hyx with he | he | he
    · exact he ▸ hy
    · obtain ⟨m, u, he, rfl⟩ := he
      have hr : r = 1 := Subtype.ext (by
        have hn := congrArg (fun z : Disk ↦ ‖z.1‖) he
        rw [sectorPoint_norm] at hn
        exact hn.trans (edge_on_boundary m u))
      subst r
      simp only [sectorPoint_one] at he
      obtain ⟨rfl, rfl⟩ := edge_interior_unique hs.2 he
      have hgm := goodSector_mate hg
      simpa only [sectorPoint_one] using (edgePatch_sector_iff ha hb
        (1, unitInterval.symm t)).mpr hgm
    · obtain ⟨m, hm⟩ := he.1
      have hr : r = 1 := Subtype.ext (by
        have hn := congrArg (fun z : Disk ↦ ‖z.1‖) hm
        rw [sectorPoint_norm] at hn
        exact hn.symm.trans (edge_on_boundary m 0))
      subst r
      simp only [sectorPoint_one] at he
      have hn := (edge_mem_vertices_iff l t).mp he.1
      rcases hn with rfl | rfl <;> norm_num at hs
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem quotient_edgePatch_isOpen {k : Fin 8} {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    IsOpen (projection '' edgePatch k a b) := by
  apply isQuotientMap_quotient_mk'.isCoinducing.isOpen_preimage.mp
  change IsOpen (projection ⁻¹' (projection '' edgePatch k a b))
  rw [edgePatch_saturated ha hb]
  exact edgePatch_isOpen k a b

end Topo.GenusTwo
