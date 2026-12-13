import Topo.OctahedralArcGeometry
import Topo.ObjectFaceDegree

/-! Finite unions and marked points remain finite octahedral PL supports. -/

noncomputable section
open Set Topology

namespace Topo.FinitePLSupports
open MarkedSphere ClassicalInputs OctahedralArcGeometry BranchRadialNormalizationPLRoute RealRibbon

theorem finite_union {E : Type} [Fintype E] (Z : E → Set Space)
    (hPL : ∀ e, OctahedralPL (Z e)) : OctahedralPL (⋃ e, Z e) := by
  classical
  choose n p q hp hZ using hPL
  let I := Σ e : E, Fin (n e)
  let a := Fintype.equivFin I
  refine ⟨Fintype.card I, (fun k ↦ p (a.symm k).1 (a.symm k).2),
    (fun k ↦ q (a.symm k).1 (a.symm k).2), (fun k ↦ hp _ _), ?_⟩
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨e, hx⟩
    rw [hZ e] at hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    refine ⟨a ⟨e, i⟩, ?_⟩
    have ha : a.symm (a (⟨e, i⟩ : I)) = ⟨e, i⟩ := a.symm_apply_apply _
    rw [ha]
    exact hi
  · rintro ⟨k, hk⟩
    refine ⟨(a.symm k).1, ?_⟩
    rw [hZ (a.symm k).1]
    exact Set.mem_iUnion.mpr ⟨(a.symm k).2, hk⟩

theorem union {Z W : Set Space} (hZ : OctahedralPL Z) (hW : OctahedralPL W) :
    OctahedralPL (Z ∪ W) := by
  have h := finite_union (fun b : Bool ↦ if b then Z else W) (by
    intro b
    cases b
    · exact hW
    · exact hZ)
  have heq : (⋃ b : Bool, if b then Z else W) = Z ∪ W := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨b, hb⟩
      cases b
      · exact Or.inr hb
      · exact Or.inl hb
    · rintro (hx | hx)
      · exact ⟨true, hx⟩
      · exact ⟨false, hx⟩
  rwa [heq] at h

theorem mark_singleton (p : Mark) : OctahedralPL {mark p} := by
  have hn : ‖markVector p‖ = 1 := by fin_cases p <;> simp [markVector]
  have hp : OctahedralFacePair (markVector p) (markVector p) := by
    refine ⟨mark_octNorm p, mark_octNorm p,
      (fun i ↦ if markVector p i < 0 then (-1 : ℝ) else 1), ?_, ?_, ?_⟩
    · intro i
      dsimp
      split <;> simp
    · intro i
      fin_cases p <;> fin_cases i <;> norm_num [markVector, PiLp.single_apply]
    · intro i
      fin_cases p <;> fin_cases i <;> norm_num [markVector, PiLp.single_apply]
  refine ⟨1, (fun _ ↦ markVector p), (fun _ ↦ markVector p), (fun _ ↦ hp), ?_⟩
  simp only [Set.iUnion_const]
  ext x
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hx
    subst x
    refine ⟨0, ?_⟩
    simp [hn]
    rfl
  · intro hx
    obtain ⟨t, ht⟩ := hx
    have hmix : (1 - (t : ℝ)) • markVector p + (t : ℝ) • markVector p = markVector p := by
      rw [← add_smul]
      simp
    rw [hmix, hn, one_smul] at ht
    exact Subtype.ext ht

theorem marks_PL : OctahedralPL marks := by
  have h := finite_union (fun p : Mark ↦ ({mark p} : Set Space)) mark_singleton
  simpa only [Set.iUnion_singleton_eq_range, marks] using h

theorem graph_and_marks_PL {E : Type} [Fintype E] (G : ArcSystem E)
    (hG : G.vertices = usedMarks G Finset.univ) (hPL : ∀ e, OctahedralPL (G.arc e).1) :
    OctahedralPL (G.graph ∪ marks) := by
  apply union _ marks_PL
  rw [tight_graph_eq_arcs G hG]
  exact finite_union _ hPL

end Topo.FinitePLSupports
