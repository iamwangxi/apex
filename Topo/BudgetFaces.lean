import Topo.BudgetTheorem

/-! Whole-system faces are exactly the region labels with their unused marks.
This proves the total mark budget, including regions with several boundary walks. -/

namespace Topo.Budget.Map

variable {E F : Type*} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
variable (M : Map E F)

def faceAtoms (f : F) : Finset (Atom E F) :=
  {Atom.face f} ∪ (M.unused.filter (fun v ↦ M.unusedFace v = f)).image Atom.mark

@[simp] theorem mark_mem_faceAtoms (f : F) (v : Mark) :
    Atom.mark v ∈ M.faceAtoms f ↔ v ∈ M.unused ∧ M.unusedFace v = f := by
  simp [faceAtoms]

@[simp] theorem face_mem_faceAtoms (f h : F) :
    Atom.face h ∈ M.faceAtoms f ↔ h = f := by simp [faceAtoms]

@[simp] theorem edge_not_mem_faceAtoms (f : F) (e : E) :
    Atom.edge e ∉ M.faceAtoms f := by simp [faceAtoms]

theorem faceAtoms_region (f : F) : M.IsFace (M.faceAtoms f) := by
  have hr : Atom.face f ∈ M.faceAtoms f := (M.face_mem_faceAtoms ..).mpr rfl
  have hconn : Connected M.adj (M.faceAtoms f) := by
    apply connected_of_rank M.adj M.adj_symm (M.faceAtoms f) (.face f)
      (fun a ↦ match a with | .face _ => 0 | _ => 1) hr
    intro a ha hne
    cases a with
    | edge e => exact False.elim (M.edge_not_mem_faceAtoms f e ha)
    | face h => exact False.elim (hne (congrArg Atom.face ((M.face_mem_faceAtoms ..).mp ha)))
    | mark v =>
        obtain ⟨hv, hvf⟩ := (M.mark_mem_faceAtoms ..).mp ha
        have hvn := (Finset.mem_sdiff.mp hv).2
        exact ⟨.face f, hr, by simp, Or.inl ⟨hvn, hvf⟩⟩
  have hactive : M.faceAtoms f ⊆ M.active Finset.univ := by
    intro a ha
    cases a with
    | edge e => exact False.elim (M.edge_not_mem_faceAtoms f e ha)
    | face h => exact M.mem_active_face ..
    | mark v =>
        exact (M.mem_active_mark ..).mpr
          (Finset.mem_sdiff.mp ((M.mark_mem_faceAtoms ..).mp ha).1).2
  refine ⟨hconn, hactive, ?_⟩
  intro a ha b hb hab
  cases b with
  | edge e => exact False.elim ((M.mem_active_edge ..).mp hb (Finset.mem_univ _))
  | mark v =>
      cases a with
      | edge e => exact False.elim (M.edge_not_mem_faceAtoms f e ha)
      | mark w => simp [adj, directed] at hab
      | face h =>
          have hh : h = f := (M.face_mem_faceAtoms ..).mp ha
          have hv : v ∉ M.used Finset.univ ∧ M.unusedFace v = h := by
            simpa [adj, directed] using hab
          exact (M.mark_mem_faceAtoms ..).mpr ⟨by simp [unused, hv.1], hv.2.trans hh⟩
  | face h =>
      cases a with
      | edge e => exact False.elim (M.edge_not_mem_faceAtoms f e ha)
      | face k => simp [adj, directed] at hab
      | mark v =>
          have hvf := ((M.mark_mem_faceAtoms ..).mp ha).2
          have hvh : M.unusedFace v = h := by
            exact (show v ∉ M.used Finset.univ ∧ M.unusedFace v = h from
              by simpa [adj, directed] using hab).2
          exact (M.face_mem_faceAtoms ..).mpr (hvh.symm.trans hvf)

theorem face_classification {r : Finset (Atom E F)} (hr : M.IsFace r) :
    ∃ f, r = M.faceAtoms f := by
  obtain ⟨a, ha⟩ := hr.1.1
  cases a with
  | edge e => exact False.elim ((M.mem_active_edge ..).mp (hr.2.1 ha) (Finset.mem_univ _))
  | face f => exact ⟨f, regions_eq_of_inter hr (M.faceAtoms_region f) ha
      ((M.face_mem_faceAtoms ..).mpr rfl)⟩
  | mark v =>
      have hvn := (M.mem_active_mark ..).mp (hr.2.1 ha)
      exact ⟨M.unusedFace v, regions_eq_of_inter hr (M.faceAtoms_region _) ha
        ((M.mark_mem_faceAtoms ..).mpr ⟨by simp [unused, hvn], rfl⟩)⟩

theorem faceAtoms_injective : Function.Injective M.faceAtoms := by
  intro f h heq
  have hf : Atom.face f ∈ M.faceAtoms h := heq ▸ ((M.face_mem_faceAtoms ..).mpr rfl)
  exact (M.face_mem_faceAtoms ..).mp hf

theorem inside_faceAtoms (f : F) :
    inside (M.faceAtoms f) = M.unused.filter (fun v ↦ M.unusedFace v = f) := by
  ext v
  simp [inside]

/-- Definition 9.4: n is the sum of all face-interior marked-point counts. -/
theorem total_face_budget : ∑ f : F, k (M.faceAtoms f) = M.unused.card := by
  simp only [k, M.inside_faceAtoms]
  exact (Finset.card_eq_sum_card_fiberwise (s := M.unused) (t := Finset.univ)
    (f := M.unusedFace) (by intro v hv; exact Finset.mem_univ _)).symm

end Topo.Budget.Map
