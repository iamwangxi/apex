import Topo.CappedTorusSquareHomeomorph
import Topo.CappedTorusPointCorrection
import Topo.CappedTorusGluing
import Mathlib.Topology.Instances.AddCircle.Real

/-! Identifying the literal capped polygon with (R/Z)^2. -/
noncomputable section
open Set Topology
namespace Topo.CappedTorusModel.CappedPolygon

def edgeSquare (k : Fin 4) (t : unitInterval) : Square :=
  (⟨(squareEdge k t).1, (squareEdge_mem k t).1⟩,
   ⟨(squareEdge k t).2, (squareEdge_mem k t).2⟩)

theorem diskSquare_edge (k : Fin 4) (t : unitInterval) :
    diskSquareHomeomorph (edge k t) = edgeSquare k t := by
  change diskToSquare (edge k t) = _
  rw [show edge k t = sectorDisk (k, 1, t) by simp [sectorDisk], diskToSquare_sectorDisk]
  apply Prod.ext <;> apply Subtype.ext <;> dsimp [sectorSquare, squarePlot, edgeSquare] <;> ring

def squareToPolygon : Square → Space := projection ∘ diskSquareHomeomorph.symm

theorem squareToPolygon_horizontal (y : unitInterval) :
    squareToPolygon (0, y) = squareToPolygon (1, y) := by
  have hl : diskSquareHomeomorph (edge 1 (unitInterval.symm y)) = (0, y) := by
    rw [diskSquare_edge]
    apply Prod.ext <;> apply Subtype.ext <;>
      simp [edgeSquare, squareEdge, unitInterval.coe_symm_eq]
  have hr : diskSquareHomeomorph (edge 3 y) = (1, y) := by
    rw [diskSquare_edge]
    rfl
  rw [← hl, ← hr]
  change projection (diskSquareHomeomorph.symm (diskSquareHomeomorph _)) =
    projection (diskSquareHomeomorph.symm (diskSquareHomeomorph _))
  rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  convert paired_edges 1 (unitInterval.symm y) using 1 <;> norm_num

theorem squareToPolygon_vertical (x : unitInterval) :
    squareToPolygon (x, 0) = squareToPolygon (x, 1) := by
  have hb : diskSquareHomeomorph (edge 2 x) = (x, 0) := by
    rw [diskSquare_edge]
    rfl
  have ht : diskSquareHomeomorph (edge 0 (unitInterval.symm x)) = (x, 1) := by
    rw [diskSquare_edge]
    apply Prod.ext <;> apply Subtype.ext <;>
      simp [edgeSquare, squareEdge, unitInterval.coe_symm_eq]
  rw [← hb, ← ht]
  change projection (diskSquareHomeomorph.symm (diskSquareHomeomorph _)) =
    projection (diskSquareHomeomorph.symm (diskSquareHomeomorph _))
  rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
  convert (paired_edges 0 (unitInterval.symm x)).symm using 1 <;> norm_num

theorem interval_coe_eq_cases (x y : unitInterval)
    (h : ((x : ℝ) : AddCircle (1 : ℝ)) = ((y : ℝ) : AddCircle (1 : ℝ))) :
    x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by
  have hz : (((x : ℝ) - (y : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hz
  have hn' : (n : ℝ) = (x : ℝ) - y := by simpa only [zsmul_eq_mul, mul_one] using hn
  have hnlo : (-1 : ℝ) ≤ n := by linarith [x.2.1, y.2.2]
  have hnhi : (n : ℝ) ≤ 1 := by linarith [x.2.2, y.2.1]
  have hlo : (-1 : ℤ) ≤ n := by exact_mod_cast hnlo
  have hhi : n ≤ (1 : ℤ) := by exact_mod_cast hnhi
  have hc : n = -1 ∨ n = 0 ∨ n = 1 := by omega
  rcases hc with rfl | rfl | rfl
  · right; left
    norm_num at hn'
    constructor
    · apply Subtype.ext
      change (x : ℝ) = 0
      linarith [x.2.1, y.2.2]
    · apply Subtype.ext
      change (y : ℝ) = 1
      linarith [x.2.1, y.2.2]
  · left
    apply Subtype.ext
    norm_num at hn'
    linarith
  · right; right
    norm_num at hn'
    constructor
    · apply Subtype.ext
      change (x : ℝ) = 1
      linarith [x.2.2, y.2.1]
    · apply Subtype.ext
      change (y : ℝ) = 0
      linarith [x.2.2, y.2.1]

def squareToStandard (x : Square) : Topo.CappedTorusModel.StandardTorus :=
  (((x.1 : ℝ) : AddCircle (1 : ℝ)), ((x.2 : ℝ) : AddCircle (1 : ℝ)))

theorem squareToStandard_continuous : Continuous squareToStandard := by
  unfold squareToStandard
  fun_prop

theorem squareToPolygon_eq_of_standard_eq (x y : Square)
    (h : squareToStandard x = squareToStandard y) : squareToPolygon x = squareToPolygon y := by
  have h₁ := interval_coe_eq_cases x.1 y.1 (congrArg Prod.fst h)
  have h₂ := interval_coe_eq_cases x.2 y.2 (congrArg Prod.snd h)
  have hx : squareToPolygon x = squareToPolygon (y.1, x.2) := by
    rcases x with ⟨a, b⟩
    rcases h₁ with he | ⟨he₁, he₂⟩ | ⟨he₁, he₂⟩
    · dsimp only at he
      change squareToPolygon (a, b) = squareToPolygon (y.1, b)
      rw [he]
    · simp only at he₁ he₂
      rw [he₁, he₂]
      exact squareToPolygon_horizontal b
    · simp only at he₁ he₂
      rw [he₁, he₂]
      exact (squareToPolygon_horizontal b).symm
  have hy : squareToPolygon (y.1, x.2) = squareToPolygon y := by
    rcases y with ⟨a, b⟩
    rcases h₂ with he | ⟨he₁, he₂⟩ | ⟨he₁, he₂⟩
    · dsimp only at he
      rw [he]
    · simp only at he₁ he₂
      rw [he₁, he₂]
      exact squareToPolygon_vertical a
    · simp only at he₁ he₂
      rw [he₁, he₂]
      exact (squareToPolygon_vertical a).symm
  exact hx.trans hy

def diskToStandard : Disk → Topo.CappedTorusModel.StandardTorus := squareToStandard ∘ diskSquareHomeomorph

theorem diskToStandard_rel {x y : Disk} (h : edgeRelation x y) :
    diskToStandard x = diskToStandard y := by
  obtain ⟨j, t, rfl, rfl⟩ := h
  dsimp only [diskToStandard, Function.comp_def]
  rw [diskSquare_edge, diskSquare_edge]
  fin_cases j
  · apply Prod.ext
    · apply congrArg (fun r : ℝ ↦ (r : AddCircle (1 : ℝ)))
      change 1 - (t : ℝ) = (unitInterval.symm t : ℝ)
      exact (unitInterval.coe_symm_eq t).symm
    · exact (AddCircle.coe_period (p := (1 : ℝ)))
  · apply Prod.ext
    · exact (AddCircle.coe_period (p := (1 : ℝ))).symm
    · apply congrArg (fun r : ℝ ↦ (r : AddCircle (1 : ℝ)))
      change 1 - (t : ℝ) = (unitInterval.symm t : ℝ)
      exact (unitInterval.coe_symm_eq t).symm

def toStandard : Space → Topo.CappedTorusModel.StandardTorus := Quotient.lift diskToStandard (by
  intro x y h
  induction h with
  | rel x y h => exact diskToStandard_rel h
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂)

theorem toStandard_continuous : Continuous toStandard :=
  continuous_quot_lift _ (squareToStandard_continuous.comp diskSquareHomeomorph.continuous)

theorem toStandard_injective : Function.Injective toStandard := by
  intro a b
  induction a using Quotient.inductionOn with | _ x =>
  induction b using Quotient.inductionOn with | _ y =>
  intro h
  have he := squareToPolygon_eq_of_standard_eq (diskSquareHomeomorph x) (diskSquareHomeomorph y) h
  simpa only [squareToPolygon, Function.comp_def, Homeomorph.symm_apply_apply, projection] using he

theorem squareToStandard_surjective : Function.Surjective squareToStandard := by
  rintro ⟨a, b⟩
  obtain ⟨x, hx, hxa⟩ := AddCircle.eq_coe_Ico a
  obtain ⟨y, hy, hyb⟩ := AddCircle.eq_coe_Ico b
  refine ⟨(⟨x, hx.1, hx.2.le⟩, ⟨y, hy.1, hy.2.le⟩), ?_⟩
  exact Prod.ext hxa hyb

theorem toStandard_surjective : Function.Surjective toStandard := by
  intro y
  obtain ⟨x, rfl⟩ := squareToStandard_surjective y
  exact ⟨projection (diskSquareHomeomorph.symm x), by
    change squareToStandard (diskSquareHomeomorph (diskSquareHomeomorph.symm x)) = _
    rw [Homeomorph.apply_symm_apply]⟩

def standardHomeomorph : Space ≃ₜ Topo.CappedTorusModel.StandardTorus :=
  (Equiv.ofBijective toStandard ⟨toStandard_injective, toStandard_surjective⟩).toHomeomorphOfContinuousClosed
     toStandard_continuous toStandard_continuous.isClosedMap

/-- The specified disk attachment, followed by the explicit square coordinates. -/
def cappedStandardHomeomorph : Glued ≃ₜ Topo.CappedTorusModel.StandardTorus :=
  gluingHomeomorph.trans standardHomeomorph

end Topo.CappedTorusModel.CappedPolygon
