import Topo.CappedTorusSectors

/-! Radial coordinates from the circular four-gon to the unit square.
The vertices are sent to (1,1), (0,1), (0,0), (1,0), in order. -/
noncomputable section
open Set Topology
namespace Topo.CappedTorusModel.CappedPolygon

abbrev Square := unitInterval × unitInterval
abbrev SectorParameters := Fin 4 × (unitInterval × unitInterval)

def squareEdge (k : Fin 4) (t : unitInterval) : ℝ × ℝ :=
  ![(1 - (t : ℝ), 1), (0, 1 - (t : ℝ)), ((t : ℝ), 0), (1, (t : ℝ))] k

theorem squareEdge_mem (k : Fin 4) (t : unitInterval) :
    (squareEdge k t).1 ∈ Icc (0 : ℝ) 1 ∧ (squareEdge k t).2 ∈ Icc (0 : ℝ) 1 := by
  have ht0 := t.2.1
  have ht1 := t.2.2
  fin_cases k <;> norm_num [squareEdge] <;> constructor <;> linarith

theorem radial_coordinate_mem (r : unitInterval) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    1 / 2 + r * (x - 1 / 2) ∈ Icc (0 : ℝ) 1 := by
  constructor
  · nlinarith [mul_nonneg r.2.1 hx.1, r.2.2]
  · nlinarith [mul_nonneg r.2.1 (sub_nonneg.mpr hx.2), r.2.2]

def squarePlot (k : Fin 4) (r t : unitInterval) : ℝ × ℝ :=
  (1 / 2 + r * ((squareEdge k t).1 - 1 / 2),
   1 / 2 + r * ((squareEdge k t).2 - 1 / 2))

def sectorSquare (p : SectorParameters) : Square :=
  (⟨(squarePlot p.1 p.2.1 p.2.2).1,
    radial_coordinate_mem _ (squareEdge_mem _ _).1⟩,
   ⟨(squarePlot p.1 p.2.1 p.2.2).2,
    radial_coordinate_mem _ (squareEdge_mem _ _).2⟩)

theorem sectorSquare_continuous : Continuous sectorSquare := by
  apply continuous_prod_of_discrete_left.mpr
  intro k
  fin_cases k <;> unfold sectorSquare squarePlot squareEdge <;> fun_prop

theorem squareEdge_of_edge_eq {k l : Fin 4} {t s : unitInterval}
    (h : edge k t = edge l s) : squareEdge k t = squareEdge l s := by
  have he := edge_eq_coordinates h
  have ht0 := t.2.1
  have ht1 := t.2.2
  have hs0 := s.2.1
  have hs1 := s.2.2
  rcases he with he | ⟨he₁, he₂⟩ | ⟨he₁, he₂⟩
  all_goals apply Prod.ext <;> fin_cases k <;> fin_cases l <;>
    dsimp [squareEdge] at * <;> norm_num only at * <;> linarith

def sectorDisk (p : SectorParameters) : Disk := sectorPoint p.1 p.2.1 p.2.2

theorem sectorDisk_continuous : Continuous sectorDisk := by
  apply continuous_prod_of_discrete_left.mpr
  exact sectorPoint_continuous

theorem sectorDisk_surjective : Function.Surjective sectorDisk := by
  intro x
  have hx : x ∈ ⋃ k : Fin 4,
      Set.range (fun p : unitInterval × unitInterval ↦ sectorPoint k p.1 p.2) := by
    rw [← disk_eq_sectors]
    trivial
  obtain ⟨k, p, hp⟩ := Set.mem_iUnion.mp hx
  exact ⟨(k, p), hp⟩

theorem sectorSquare_of_sectorDisk_eq {p q : SectorParameters} (h : sectorDisk p = sectorDisk q) :
    sectorSquare p = sectorSquare q := by
  rcases p with ⟨k, r, t⟩
  rcases q with ⟨l, s, u⟩
  have hrs : r = s := Subtype.ext (by
    have hn := congrArg (fun z : Disk ↦ ‖z.1‖) h
    simpa only [sectorDisk, sectorPoint_norm] using hn)
  subst s
  by_cases hr : r = 0
  · subst r
    apply Prod.ext <;> apply Subtype.ext <;> simp [sectorSquare, squarePlot]
  · have hrp : (0 : ℝ) < r := lt_of_le_of_ne r.2.1
      (fun h0 ↦ hr (Subtype.ext h0.symm))
    have he := squareEdge_of_edge_eq (sectorPoint_eq hrp h).2
    apply Prod.ext <;> apply Subtype.ext <;> simp only [sectorSquare, squarePlot, he]

def diskToSquare (x : Disk) : Square :=
  sectorSquare (Classical.choose (sectorDisk_surjective x))

theorem diskToSquare_sectorDisk (p : SectorParameters) :
    diskToSquare (sectorDisk p) = sectorSquare p :=
  sectorSquare_of_sectorDisk_eq (Classical.choose_spec (sectorDisk_surjective (sectorDisk p)))

theorem diskToSquare_continuous : Continuous diskToSquare := by
  have hq := IsQuotientMap.of_surjective_continuous sectorDisk_surjective sectorDisk_continuous
  apply hq.continuous_iff.mpr
  exact sectorSquare_continuous.congr (fun p ↦ (diskToSquare_sectorDisk p).symm)

end Topo.CappedTorusModel.CappedPolygon
