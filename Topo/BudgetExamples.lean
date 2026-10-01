import Topo.BudgetFiniteness

/-! Explicit disconnected sharp example and an essential-loop example.
Connectivity certificates are spanning trees checked by the Lean kernel. -/

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Topo.Budget.Examples

open Map

variable {E F : Type*} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

theorem region_of_rank (M : Map E F) (q : Finset E) (r : Finset (Atom E F))
    (root : Atom E F) (depth : Atom E F → ℕ)
    (hroot : root ∈ r)
    (hparent : ∀ a ∈ r, a ≠ root → ∃ b ∈ r, depth b < depth a ∧ M.adj a b)
    (hactive : r ⊆ M.active q)
    (hclosed : ∀ a ∈ r, ∀ b ∈ M.active q, M.adj a b → b ∈ r) : M.IsRegion q r :=
  ⟨connected_of_rank M.adj M.adj_symm r root depth hroot hparent, hactive, hclosed⟩

theorem region_eq_two (M : Map E F) (q : Finset E) (r s : Finset (Atom E F))
    (hr : M.IsRegion q r) (hs : M.IsRegion q s) (hcover : M.active q ⊆ r ∪ s)
    {t : Finset (Atom E F)} (ht : M.IsRegion q t) : t = r ∨ t = s := by
  obtain ⟨a, ha⟩ := ht.1.1
  rcases Finset.mem_union.mp (hcover (ht.2.1 ha)) with har | has
  · exact Or.inl (regions_eq_of_inter ht hr ha har)
  · exact Or.inr (regions_eq_of_inter ht hs ha has)

namespace Sharp

def mate : Fin 4 → Fin 4 := ![1, 0, 3, 2]

def rotation : Equiv.Perm (Dart (Fin 4)) where
  toFun d := (mate d.1, d.2)
  invFun d := (mate d.1, d.2)
  left_inv := by rintro ⟨e, b⟩; fin_cases e <;> rfl
  right_inv := by rintro ⟨e, b⟩; fin_cases e <;> rfl

/-- Marks 0,1 and 2,3 carry two parallel families. Mark 5 is in the exterior
of the first family; mark 4 is in the interior of the second family. -/
def map : Map (Fin 4) (Fin 3) where
  tail := ![0, 0, 2, 2]
  head := ![1, 1, 3, 3]
  rotation := rotation
  side d := if d.2 then ![1, 0, 2, 1] d.1 else ![0, 1, 1, 2] d.1
  unusedFace := ![1, 1, 1, 1, 2, 0]

abbrev A := Atom (Fin 4) (Fin 3)
def oa : Finset (Fin 4) := {0, 1}
def ob : Finset (Fin 4) := {2, 3}

def aOutside : Finset A := {.face 0, .mark 5}
def aInside : Finset A := {.face 1, .face 2, .edge 2, .edge 3, .mark 2, .mark 3, .mark 4}
def bInside : Finset A := {.face 2, .mark 4}
def bOutside : Finset A := {.face 0, .face 1, .edge 0, .edge 1, .mark 0, .mark 1, .mark 5}

def depthA : A → ℕ
  | .face f => if f = 1 then 0 else 2
  | .edge _ => 1
  | .mark v => if v = 4 then 3 else 2

def depthB : A → ℕ
  | .face f => if f = 1 then 0 else 2
  | .edge _ => 1
  | .mark v => if v = 5 then 3 else 2

def shallow : A → ℕ
  | .face _ => 0
  | _ => 1

theorem aOutside_region : map.IsRegion oa aOutside := by
  apply region_of_rank map oa aOutside (.face 0) shallow <;> decide
theorem aInside_region : map.IsRegion oa aInside := by
  apply region_of_rank map oa aInside (.face 1) depthA <;> decide
theorem bInside_region : map.IsRegion ob bInside := by
  apply region_of_rank map ob bInside (.face 2) shallow <;> decide
theorem bOutside_region : map.IsRegion ob bOutside := by
  apply region_of_rank map ob bOutside (.face 1) depthB <;> decide

theorem a_regions {r : Finset A} (hr : map.IsRegion oa r) : r = aOutside ∨ r = aInside :=
  region_eq_two map oa aOutside aInside aOutside_region aInside_region (by decide) hr
theorem b_regions {r : Finset A} (hr : map.IsRegion ob r) : r = bInside ∨ r = bOutside :=
  region_eq_two map ob bInside bOutside bInside_region bOutside_region (by decide) hr

theorem no_loops : ∀ e, ¬ map.Loop e := by decide
theorem family0 : map.family 0 = oa := by decide
theorem family1 : map.family 1 = oa := by decide
theorem family2 : map.family 2 = ob := by decide
theorem family3 : map.family 3 = ob := by decide

theorem object_cases (o : map.Object) : o.1 = oa ∨ o.1 = ob := by
  rcases o.2 with ⟨e, he, _⟩ | ⟨e, _, _, ho⟩
  · exact False.elim (no_loops e he)
  · fin_cases e
    · exact Or.inl (ho.trans family0)
    · exact Or.inl (ho.trans family1)
    · exact Or.inr (ho.trans family2)
    · exact Or.inr (ho.trans family3)

def objectA : map.Object := ⟨oa, Or.inr ⟨0, by decide, by decide, family0.symm⟩⟩
def objectB : map.Object := ⟨ob, Or.inr ⟨2, by decide, by decide, family2.symm⟩⟩

theorem planar : map.ObjectPlanarity where
  separates o := by
    rcases object_cases o with ho | ho
    · exact ⟨aOutside, aInside, ho.symm ▸ aOutside_region,
        ho.symm ▸ aInside_region, by decide⟩
    · exact ⟨bInside, bOutside, ho.symm ▸ bInside_region,
        ho.symm ▸ bOutside_region, by decide⟩
  boundary_shape o r hr := by
    rcases object_cases o with ho | ho
    · have hr' : map.IsRegion oa r := ho ▸ hr
      rcases a_regions hr' with rfl | rfl
      · exact Or.inr ⟨0, 1, by decide, by decide, by decide,
          by simp [ho, oa], by simp [ho, oa], by rw [ho]; decide⟩
      · exact Or.inr ⟨0, 1, by decide, by decide, by decide,
          by simp [ho, oa], by simp [ho, oa], by rw [ho]; decide⟩
    · have hr' : map.IsRegion ob r := ho ▸ hr
      rcases b_regions hr' with rfl | rfl
      · exact Or.inr ⟨2, 3, by decide, by decide, by decide,
          by simp [ho, ob], by simp [ho, ob], by rw [ho]; decide⟩
      · exact Or.inr ⟨2, 3, by decide, by decide, by decide,
          by simp [ho, ob], by simp [ho, ob], by rw [ho]; decide⟩

theorem pure : map.PureBad := by
  intro e
  fin_cases e
  · exact Or.inr ⟨1, by decide, by decide, by decide, by decide⟩
  · exact Or.inr ⟨0, by decide, by decide, by decide, by decide⟩
  · exact Or.inr ⟨3, by decide, by decide, by decide, by decide⟩
  · exact Or.inr ⟨2, by decide, by decide, by decide, by decide⟩

theorem legal : map.Legal := by
  constructor
  · intro e he; exact False.elim (no_loops e he)
  · intro e f hne hep r hr _
    have hp : {e, f} = oa ∨ {e, f} = ob := by
      exact (by decide : ∀ e f : Fin 4, e ≠ f → map.ends e = map.ends f →
        {e, f} = oa ∨ {e, f} = ob) e f hne hep
    rcases hp with hp | hp
    · rcases a_regions (hp ▸ hr) with rfl | rfl <;> decide
    · rcases b_regions (hp ▸ hr) with rfl | rfl <;> decide

def fullDepth : A → ℕ
  | .face f => if f = 1 then 0 else 2
  | .edge _ => 1
  | .mark v => if v < 4 then 2 else 3

theorem spherical : map.Spherical where
  rotation_origin := by decide
  vertex_cycle := by decide
  side_cycle := by decide
  face_incident := by decide
  connected := connected_of_rank map.adj map.adj_symm Finset.univ (.face 1)
    fullDepth (by decide) (by decide)
  euler := by decide
  objects := planar

def gapA : map.Gap := ⟨objectA, aOutside, aOutside_region⟩
def gapB : map.Gap := ⟨objectB, bInside, bInside_region⟩

theorem gapA_free : map.Free gapA := by
  intro o hne hall
  rcases object_cases o with ho | ho
  · exact hne (Subtype.ext ho)
  · have h := hall 2 (by simp [ho, ob])
    exact (by decide : Atom.edge (2 : Fin 4) ∉ aOutside) h

theorem gapB_free : map.Free gapB := by
  intro o hne hall
  rcases object_cases o with ho | ho
  · have h := hall 0 (by simp [ho, oa])
    exact (by decide : Atom.edge (0 : Fin 4) ∉ bInside) h
  · exact hne (Subtype.ext ho)

theorem values : (map.used Finset.univ).card = 4 ∧ map.unused.card = 2 ∧
    k aOutside = 1 ∧ k aInside = 3 ∧ k bInside = 1 ∧ k bOutside = 3 := by decide

theorem goodA : map.GoodFace aOutside :=
  ⟨map.free_is_face pure (g := gapA) gapA_free, gapA, rfl, gapA_free,
    map.free_clean pure (g := gapA) gapA_free,
    Or.inl (by decide)⟩

theorem goodB : map.GoodFace bInside :=
  ⟨map.free_is_face pure (g := gapB) gapB_free, gapB, rfl, gapB_free,
    map.free_clean pure (g := gapB) gapB_free,
    Or.inl (by decide)⟩

theorem budget_nonvacuous : ∃ r, map.GoodFace r := map.spherical_budget spherical legal pure
theorem corollary_sharp : (map.used Finset.univ).card = 4 := values.1

theorem aInside_not_free : ¬ map.Free ⟨objectA, aInside, aInside_region⟩ := by
  intro hf
  exact hf objectB (by
    intro h
    exact (by decide : objectB.1 ≠ objectA.1) (congrArg Subtype.val h)) (by decide)

theorem bOutside_not_free : ¬ map.Free ⟨objectB, bOutside, bOutside_region⟩ := by
  intro hf
  exact hf objectA (by
    intro h
    exact (by decide : objectA.1 ≠ objectB.1) (congrArg Subtype.val h)) (by decide)

def middle : Finset A := {.face 1}
theorem middle_face : map.IsFace middle := by
  apply region_of_rank map Finset.univ middle (.face 1) shallow <;> decide
theorem middle_values : map.boundaryCount 0 = 1 ∧ map.boundaryCount 1 = 2 ∧
    map.boundaryCount 2 = 1 ∧ k middle = 0 ∧ ¬ map.Clean Finset.univ middle := by decide

end Sharp

namespace Loop

def map : Map (Fin 1) (Fin 2) where
  tail _ := 0
  head _ := 0
  rotation := Map.flip
  side d := if d.2 then 1 else 0
  unusedFace v := if v < 3 then 0 else 1

abbrev A := Atom (Fin 1) (Fin 2)
def inner : Finset A := {.face 0, .mark 1, .mark 2}
def outer : Finset A := {.face 1, .mark 3, .mark 4, .mark 5}
def depth : A → ℕ
  | .face _ => 0
  | _ => 1

theorem inner_region : map.IsRegion {0} inner := by
  apply region_of_rank map {0} inner (.face 0) depth <;> decide
theorem outer_region : map.IsRegion {0} outer := by
  apply region_of_rank map {0} outer (.face 1) depth <;> decide
theorem regions {r : Finset A} (hr : map.IsRegion {0} r) : r = inner ∨ r = outer :=
  region_eq_two map {0} inner outer inner_region outer_region (by decide) hr

theorem object_eq (o : map.Object) : o.1 = {0} := by
  rcases o.2 with ⟨e, _, ho⟩ | ⟨e, he, _, _⟩
  · fin_cases e; exact ho
  · exact False.elim (he rfl)

def object : map.Object := ⟨{0}, Or.inl ⟨0, rfl, rfl⟩⟩

theorem planar : map.ObjectPlanarity where
  separates o := ⟨inner, outer, (object_eq o).symm ▸ inner_region,
    (object_eq o).symm ▸ outer_region, by decide⟩
  boundary_shape o r hr := by
    have hr' : map.IsRegion {0} r := object_eq o ▸ hr
    rcases regions hr' with rfl | rfl
    · exact Or.inl ⟨0, rfl, object_eq o, by rw [object_eq o]; decide⟩
    · exact Or.inl ⟨0, rfl, object_eq o, by rw [object_eq o]; decide⟩

theorem legal : map.Legal := by
  constructor
  · intro e _ r hr
    fin_cases e
    rcases regions hr with rfl | rfl <;> decide
  · intro e f hne
    fin_cases e; fin_cases f
    exact False.elim (hne rfl)

theorem pure : map.PureBad := fun _ ↦ Or.inl rfl

def fullDepth : A → ℕ
  | .edge _ => 0
  | .face _ => 1
  | .mark v => if v = 0 then 1 else 2

theorem spherical : map.Spherical where
  rotation_origin := by decide
  vertex_cycle := by decide
  side_cycle := by decide
  face_incident := by decide
  connected := connected_of_rank map.adj map.adj_symm Finset.univ (.edge 0)
    fullDepth (by decide) (by decide)
  euler := by decide
  objects := planar

def gap : map.Gap := ⟨object, inner, inner_region⟩
theorem free : map.Free gap := by
  intro o hne _
  exact hne (Subtype.ext (object_eq o))
theorem values : (map.used Finset.univ).card = 1 ∧ map.unused.card = 5 ∧
    k inner = 2 ∧ k outer = 3 := by decide
theorem good : map.GoodFace inner :=
  ⟨map.free_is_face pure (g := gap) free, gap, rfl, free,
    map.free_clean pure (g := gap) free,
    Or.inr (by decide)⟩
theorem budget_nonvacuous : ∃ r, map.GoodFace r := map.spherical_budget spherical legal pure

theorem boundary_and_gap_counts : map.X {0} inner = {0} ∧ map.mu object = 2 :=
  ⟨by decide, map.loop_mu_eq_two planar object rfl⟩

end Loop
end Topo.Budget.Examples
