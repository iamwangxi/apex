import Topo.SeparatingCurveGeometry
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Hausdorff

/-! Relations in the fixed octagon quotient. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwo

theorem projection_eq_iff (x y : Disk) :
    projection x = projection y ↔ Relation.EqvGen edgeRelation x y := Quotient.eq

theorem edgeRelation_boundary {x y : Disk} (h : edgeRelation x y) :
    x ∈ diskBoundary ∧ y ∈ diskBoundary := by
  obtain ⟨j, t, rfl, rfl⟩ := h
  exact ⟨edge_on_boundary _ _, edge_on_boundary _ _⟩

theorem related_eq_or_boundary {x y : Disk} (h : Relation.EqvGen edgeRelation x y) :
    x = y ∨ (x ∈ diskBoundary ∧ y ∈ diskBoundary) := by
  induction h with
  | rel x y h => exact Or.inr (edgeRelation_boundary h)
  | refl x => exact Or.inl rfl
  | symm x y _ ih =>
    rcases ih with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  | trans x y z _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | h₁
    · exact ih₂
    rcases ih₂ with rfl | h₂
    · exact Or.inr h₁
    · exact Or.inr ⟨h₁.1, h₂.2⟩

theorem interior_fiber {x y : Disk} (hx : ‖x.1‖ < 1) :
    projection x = projection y ↔ x = y := by
  constructor
  · intro h
    rcases related_eq_or_boundary ((projection_eq_iff x y).mp h) with h | h
    · exact h
    · exact False.elim ((ne_of_lt hx) h.1)
  · rintro rfl
    rfl

theorem edge_continuous (k : Fin 8) : Continuous (edge k) := by
  unfold edge boundaryPoint
  fun_prop

def vertex (k : Fin 8) : Disk := edge k 0
def vertices : Set Disk := Set.range vertex

theorem edge_one (k : Fin 8) : edge k 1 = vertex (k + 1) := by
  apply Subtype.ext
  change (Circle.exp _ : ℂ) = (Circle.exp _ : ℂ)
  apply congrArg (fun z : Circle ↦ (z : ℂ))
  by_cases hk : k = 7
  · subst k
    norm_num [vertex, edge, boundaryPoint]
  · have hval : (k + 1).val = k.val + 1 := by omega
    congr 1
    change 2 * Real.pi * ((k : ℝ) + 1) / 8 =
      2 * Real.pi * (((k + 1 : Fin 8) : ℝ) + 0) / 8
    simp only [hval]
    push_cast
    ring

theorem vertex_projection (k : Fin 8) : projection (vertex k) = projection (vertex 0) := by
  have h0 := paired_edges 0 0
  have h1 := paired_edges 0 1
  have h2 := paired_edges 1 0
  have h3 := paired_edges 1 1
  have h4 := paired_edges 2 0
  have h5 := paired_edges 2 1
  have h6 := paired_edges 3 0
  have h7 := paired_edges 3 1
  simp only [positiveSide, negativeSide, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, unitInterval.symm_zero,
    unitInterval.symm_one] at h0 h1 h2 h3 h4 h5 h6 h7
  rw [edge_one] at h0 h2 h4 h6
  rw [edge_one] at h1 h3 h5 h7
  change projection (vertex 0) = projection (vertex 3) at h0
  change projection (vertex 1) = projection (vertex 2) at h1
  change projection (vertex 1) = projection (vertex 4) at h2
  change projection (vertex 2) = projection (vertex 3) at h3
  change projection (vertex 4) = projection (vertex 7) at h4
  change projection (vertex 5) = projection (vertex 6) at h5
  change projection (vertex 5) = projection (vertex 0) at h6
  change projection (vertex 6) = projection (vertex 7) at h7
  fin_cases k <;> grind

theorem vertices_identified {x y : Disk} (hx : x ∈ vertices) (hy : y ∈ vertices) :
    projection x = projection y := by
  obtain ⟨k, rfl⟩ := hx
  obtain ⟨l, rfl⟩ := hy
  exact (vertex_projection k).trans (vertex_projection l).symm

theorem octagon_exp_eq {r s : ℝ} (hr : r ∈ Icc (0 : ℝ) 8)
    (hs : s ∈ Icc (0 : ℝ) 8) :
    Circle.exp (2 * Real.pi * r / 8) = Circle.exp (2 * Real.pi * s / 8) ↔
      r = s ∨ (r = 0 ∧ s = 8) ∨ (r = 8 ∧ s = 0) := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
    have he : r = s + (m : ℝ) * 8 := by
      have hz : (2 * Real.pi) * (r - s - (m : ℝ) * 8) = 0 := by
        linear_combination 8 * hm
      have hp : 2 * Real.pi ≠ 0 := ne_of_gt (by positivity)
      have := (mul_eq_zero.mp hz).resolve_left hp
      linarith
    have hml : (-1 : ℝ) ≤ m := by linarith [hr.1, hs.2]
    have hmu : (m : ℝ) ≤ 1 := by linarith [hr.2, hs.1]
    have hml' : (-1 : ℤ) ≤ m := by exact_mod_cast hml
    have hmu' : m ≤ (1 : ℤ) := by exact_mod_cast hmu
    have hm' : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rcases hm' with rfl | rfl | rfl
    · right; left; norm_num at he; constructor <;> linarith [hr.1, hs.2]
    · left; simpa using he
    · right; right; norm_num at he; constructor <;> linarith [hr.2, hs.1]
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · norm_num [Circle.exp_two_pi]
    · norm_num [Circle.exp_two_pi]

theorem edge_eq_coordinates {k l : Fin 8} {t s : unitInterval}
    (h : edge k t = edge l s) :
    (k : ℝ) + t = (l : ℝ) + s ∨
      ((k : ℝ) + t = 0 ∧ (l : ℝ) + s = 8) ∨
      ((k : ℝ) + t = 8 ∧ (l : ℝ) + s = 0) := by
  have h' : Circle.exp (2 * Real.pi * ((k : ℝ) + t) / 8) =
      Circle.exp (2 * Real.pi * ((l : ℝ) + s) / 8) := by
    apply Circle.ext
    exact congrArg (fun z : Disk ↦ z.1) h
  have hk : (k : ℝ) ≤ 7 := by exact_mod_cast (show k.val ≤ 7 by omega)
  have hl : (l : ℝ) ≤ 7 := by exact_mod_cast (show l.val ≤ 7 by omega)
  apply (octagon_exp_eq ?_ ?_).mp h'
  · constructor
    · exact add_nonneg (Nat.cast_nonneg _) t.2.1
    · linarith [t.2.2]
  · constructor
    · exact add_nonneg (Nat.cast_nonneg _) s.2.1
    · linarith [s.2.2]

theorem edge_interior_unique {k l : Fin 8} {t s : unitInterval}
    (ht : (0 : ℝ) < t ∧ (t : ℝ) < 1) (h : edge k t = edge l s) :
    k = l ∧ t = s := by
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hk7 : (k : ℝ) ≤ 7 := by exact_mod_cast (show k.val ≤ 7 by omega)
  rcases edge_eq_coordinates h with he | he | he
  · have hkl : (k : ℝ) < (l : ℝ) + 1 := by linarith [s.2.2]
    have hlk : (l : ℝ) < (k : ℝ) + 1 := by linarith [s.2.1]
    have hkl' : k.val < l.val + 1 := by exact_mod_cast hkl
    have hlk' : l.val < k.val + 1 := by exact_mod_cast hlk
    have hki : k = l := Fin.ext (by omega)
    subst l
    exact ⟨rfl, Subtype.ext (by linarith)⟩
  · exfalso; linarith [he.1]
  · exfalso; linarith [he.1]

theorem edge_mem_vertices_iff (k : Fin 8) (t : unitInterval) :
    edge k t ∈ vertices ↔ t = 0 ∨ t = 1 := by
  constructor
  · rintro ⟨l, hl⟩
    by_contra h
    have ht0 : t ≠ 0 := fun ht ↦ h (Or.inl ht)
    have ht1 : t ≠ 1 := fun ht ↦ h (Or.inr ht)
    have ht : (0 : ℝ) < t ∧ (t : ℝ) < 1 := by
      constructor
      · exact lt_of_le_of_ne t.2.1 (fun he ↦ ht0 (Subtype.ext he.symm))
      · exact lt_of_le_of_ne t.2.2 (fun he ↦ ht1 (Subtype.ext he))
    exact ht0 (edge_interior_unique ht hl.symm).2
  · rintro (rfl | rfl)
    · exact ⟨k, rfl⟩
    · exact ⟨k + 1, (edge_one k).symm⟩

def mate : Fin 8 → Fin 8 := ![2, 3, 0, 1, 6, 7, 4, 5]

theorem mate_involutive : Function.Involutive mate := by
  intro k
  fin_cases k <;> rfl

theorem mate_positive (j : Fin 4) : mate (positiveSide j) = negativeSide j := by
  fin_cases j <;> rfl

def Paired (x y : Disk) : Prop :=
  ∃ k : Fin 8, ∃ t : unitInterval,
    x = edge k t ∧ y = edge (mate k) (unitInterval.symm t)

theorem Paired.symm {x y : Disk} (h : Paired x y) : Paired y x := by
  obtain ⟨k, t, rfl, rfl⟩ := h
  refine ⟨mate k, unitInterval.symm t, rfl, ?_⟩
  rw [mate_involutive, unitInterval.symm_symm]

theorem Paired.vertices_iff {x y : Disk} (h : Paired x y) :
    x ∈ vertices ↔ y ∈ vertices := by
  obtain ⟨k, t, rfl, rfl⟩ := h
  rw [edge_mem_vertices_iff, edge_mem_vertices_iff]
  constructor
  · rintro (rfl | rfl) <;> simp
  · rintro (h | h)
    · right
      have := congrArg unitInterval.symm h
      simpa using this
    · left
      have := congrArg unitInterval.symm h
      simpa using this

theorem Paired.projection_eq {x y : Disk} (h : Paired x y) :
    projection x = projection y := by
  obtain ⟨k, t, rfl, rfl⟩ := h
  fin_cases k
  · exact paired_edges 0 t
  · exact paired_edges 1 t
  · simpa [mate, positiveSide, negativeSide] using (paired_edges 0 (unitInterval.symm t)).symm
  · simpa [mate, positiveSide, negativeSide] using (paired_edges 1 (unitInterval.symm t)).symm
  · exact paired_edges 2 t
  · exact paired_edges 3 t
  · simpa [mate, positiveSide, negativeSide] using (paired_edges 2 (unitInterval.symm t)).symm
  · simpa [mate, positiveSide, negativeSide] using (paired_edges 3 (unitInterval.symm t)).symm

def NormalForm (x y : Disk) : Prop :=
  x = y ∨ Paired x y ∨ (x ∈ vertices ∧ y ∈ vertices)

theorem Paired.trans_cases {x y z : Disk} (h : Paired x y) (h' : Paired y z) :
    x = z ∨ (x ∈ vertices ∧ z ∈ vertices) := by
  by_cases hy : y ∈ vertices
  · exact Or.inr ⟨h.vertices_iff.mpr hy, h'.vertices_iff.mp hy⟩
  · obtain ⟨k, t, rfl, rfl⟩ := h
    obtain ⟨l, s, he, rfl⟩ := h'
    have ht : (0 : ℝ) < unitInterval.symm t ∧ (unitInterval.symm t : ℝ) < 1 := by
      have hn := (edge_mem_vertices_iff (mate k) (unitInterval.symm t)).not.mp hy
      constructor
      · exact lt_of_le_of_ne (unitInterval.symm t).2.1
          (fun hh ↦ hn (Or.inl (Subtype.ext hh.symm)))
      · exact lt_of_le_of_ne (unitInterval.symm t).2.2
          (fun hh ↦ hn (Or.inr (Subtype.ext hh)))
    obtain ⟨hk, hs⟩ := edge_interior_unique ht he
    subst l
    subst s
    left
    rw [mate_involutive, unitInterval.symm_symm]

theorem NormalForm.symm {x y : Disk} (h : NormalForm x y) : NormalForm y x := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr h.symm)

theorem NormalForm.trans {x y z : Disk} (h : NormalForm x y) (h' : NormalForm y z) :
    NormalForm x z := by
  rcases h with rfl | h | h
  · exact h'
  · rcases h' with rfl | h' | h'
    · exact Or.inr (Or.inl h)
    · rcases h.trans_cases h' with h'' | h''
      · exact Or.inl h''
      · exact Or.inr (Or.inr h'')
    · exact Or.inr (Or.inr ⟨h.vertices_iff.mpr h'.1, h'.2⟩)
  · rcases h' with rfl | h' | h'
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inr ⟨h.1, h'.vertices_iff.mp h.2⟩)
    · exact Or.inr (Or.inr ⟨h.1, h'.2⟩)

/-- No identifications other than equality, the specified edge mate, and the vertices. -/
theorem projection_eq_normalForm (x y : Disk) :
    projection x = projection y ↔ NormalForm x y := by
  constructor
  · intro h
    have h' := (projection_eq_iff x y).mp h
    clear h
    induction h' with
    | rel x y h =>
      obtain ⟨j, t, rfl, rfl⟩ := h
      exact Or.inr (Or.inl ⟨positiveSide j, t, rfl, by rw [mate_positive]⟩)
    | refl x => exact Or.inl rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · rintro (rfl | h | h)
    · rfl
    · exact h.projection_eq
    · exact vertices_identified h.1 h.2

theorem edge_interior_fiber (k : Fin 8) (t : unitInterval)
    (ht : (0 : ℝ) < t ∧ (t : ℝ) < 1) (y : Disk) :
    projection (edge k t) = projection y ↔
      y = edge k t ∨ y = edge (mate k) (unitInterval.symm t) := by
  rw [projection_eq_normalForm]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h.symm
    · obtain ⟨l, s, he, hy⟩ := h
      obtain ⟨rfl, rfl⟩ := edge_interior_unique ht he
      exact Or.inr hy
    · have hn : ¬ (t = 0 ∨ t = 1) := by
        rintro (rfl | rfl) <;> norm_num at ht
      exact False.elim (hn ((edge_mem_vertices_iff k t).mp h.1))
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨k, t, rfl, rfl⟩)

theorem vertex_fiber (k : Fin 8) (y : Disk) :
    projection (vertex k) = projection y ↔ y ∈ vertices := by
  rw [projection_eq_normalForm]
  have hk : vertex k ∈ vertices := ⟨k, rfl⟩
  constructor
  · rintro (h | h | h)
    · exact h ▸ hk
    · exact h.vertices_iff.mp hk
    · exact h.2
  · intro hy
    exact Or.inr (Or.inr ⟨hk, hy⟩)

end Topo.GenusTwo
