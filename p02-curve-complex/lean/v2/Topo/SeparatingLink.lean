import Topo.SeparatingLinkGeometry

/-! Simplicial assembly of the geometrically derived side/slope coordinates. -/
noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.SurfaceCurves
universe u
variable {X : Type u} [TopologicalSpace X]
local instance (priority := 10000) linkClassDecidableEq : DecidableEq (Class X) := Classical.decEq _

theorem link_faces_iff (a : Class X) (s : Finset (Class X)) :
    s ∈ ((C1 X).link a (C1_singleton a)).faces ↔
      (∀ b ∈ s, a ≠ b ∧ intersection a b ≤ 1) ∧
      ∀ b ∈ s, ∀ c ∈ s, b ≠ c → intersection b c ≤ 1 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro b hb
      exact ⟨fun he ↦ h.1 (he ▸ hb),
        h.2 a (by simp) b (Finset.mem_insert_of_mem hb) (fun he ↦ h.1 (he ▸ hb))⟩
    · intro b hb c hc hbc
      exact h.2 b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc) hbc
  · rintro ⟨hv, he⟩
    refine ⟨fun ha ↦ (hv a ha).1 rfl, ?_⟩
    intro b hb c hc hbc
    rcases Finset.mem_insert.mp hb with rfl | hbS
    · rcases Finset.mem_insert.mp hc with rfl | hcS
      · exact (hbc rfl).elim
      · exact (hv c hcS).2
    · rcases Finset.mem_insert.mp hc with rfl | hcS
      · rw [intersection_symm]; exact (hv b hbS).2
      · exact he b hbS c hcS hbc

end Topo.SurfaceCurves

namespace Topo.Farey
abbrev SumVertex := Vertex ⊕ Vertex
local instance (priority := 10000) vertexDecidableEq : DecidableEq Vertex := Classical.decEq _
local instance (priority := 10000) sumDecidableEq : DecidableEq SumVertex := Classical.decEq _

def JoinAdjacent : SumVertex → SumVertex → Prop
  | .inl v, .inl w => Adjacent v w
  | .inr v, .inr w => Adjacent v w
  | .inl _, .inr _ => True
  | .inr _, .inl _ => True

theorem join_faces_iff (s : Finset SumVertex) :
    s ∈ (complex.join complex).faces ↔
      ∀ v ∈ s, ∀ w ∈ s, v ≠ w → JoinAdjacent v w := by
  constructor
  · intro h v hv w hw hvw
    cases v with
    | inl v =>
      cases w with
      | inl w =>
        exact h.1 v (Finset.mem_toLeft.mpr hv) w (Finset.mem_toLeft.mpr hw)
          (fun he ↦ hvw (congrArg Sum.inl he))
      | inr w => trivial
    | inr v =>
      cases w with
      | inl w => trivial
      | inr w =>
        exact h.2 v (Finset.mem_toRight.mpr hv) w (Finset.mem_toRight.mpr hw)
          (fun he ↦ hvw (congrArg Sum.inr he))
  · intro h
    refine ⟨?_, ?_⟩
    · intro v hv w hw hvw
      exact h (.inl v) (Finset.mem_toLeft.mp hv) (.inl w) (Finset.mem_toLeft.mp hw)
        (fun he ↦ hvw (Sum.inl.inj he))
    · intro v hv w hw hvw
      exact h (.inr v) (Finset.mem_toRight.mp hv) (.inr w) (Finset.mem_toRight.mp hw)
        (fun he ↦ hvw (Sum.inr.inj he))

end Topo.Farey

namespace Topo.GenusTwo
open SurfaceCurves GenusTwoInputs
local instance (priority := 10000) vertexDecidableEq : DecidableEq Vertex := Classical.decEq _
local instance (priority := 10000) sumDecidableEq : DecidableEq Topo.Farey.SumVertex :=
  Classical.decEq _

variable {a : Curve} (D : Cut a)

def Cut.fromSlope (hI : IncompressibleEssential) (S : TorusSlopes) :
    Topo.Farey.SumVertex → Vertex
  | .inl v => D.liftVertex hI false (S.slope.symm v)
  | .inr v => D.liftVertex hI true (S.slope.symm v)

theorem Cut.fromSlope_injective (hI : IncompressibleEssential)
    (hL : IncompressibleIsotopy) (S : TorusSlopes) :
    Function.Injective (D.fromSlope hI S) := by
  intro v w h
  cases v with
  | inl v =>
    cases w with
    | inl w => exact congrArg Sum.inl (S.slope.symm.injective (D.lift_injective hI hL h).2)
    | inr w => exact Bool.false_ne_true (D.lift_injective hI hL h).1 |>.elim
  | inr v =>
    cases w with
    | inl w => exact Bool.false_ne_true (D.lift_injective hI hL h).1.symm |>.elim
    | inr w => exact congrArg Sum.inr (S.slope.symm.injective (D.lift_injective hI hL h).2)

theorem Cut.fromSlope_in_link (hI : IncompressibleEssential) (hT : TorusDichotomy)
    (ha : Separates a.1) (S : TorusSlopes) (v : Topo.Farey.SumVertex) :
    {D.fromSlope hI S v} ∈ (K.link (classOf a) (C1_singleton _)).faces := by
  cases v with
  | inl v => exact D.lift_in_link hI hT ha false _
  | inr v => exact D.lift_in_link hI hT ha true _

theorem Cut.fromSlope_surjective (hG : GeneralPosition) (hP : SeparatingParity)
    (hA : AnnulusIsotopy) (hI : IncompressibleEssential) (hL : IncompressibleIsotopy)
    (ha : Separates a.1) (S : TorusSlopes) (x : Vertex)
    (hx : {x} ∈ (K.link (classOf a) (C1_singleton _)).faces) :
    ∃ v, D.fromSlope hI S v = x := by
  obtain ⟨b, v, hv⟩ := D.link_vertex_localization hG hP hA hI hL ha x hx
  cases b
  · exact ⟨.inl (S.slope v), by simpa only [Cut.fromSlope, Equiv.symm_apply_apply] using hv⟩
  · exact ⟨.inr (S.slope v), by simpa only [Cut.fromSlope, Equiv.symm_apply_apply] using hv⟩

theorem Cut.fromSlope_edges (hI : IncompressibleEssential) (_hL : IncompressibleIsotopy)
    (hN : SubsurfaceIntersection) (S : TorusSlopes)
    (v w : Topo.Farey.SumVertex) (hne : v ≠ w) :
    intersection (D.fromSlope hI S v) (D.fromSlope hI S w) ≤ 1 ↔
      Topo.Farey.JoinAdjacent v w := by
  cases v with
  | inl v =>
    cases w with
    | inl w =>
      rw [Cut.fromSlope, Cut.fromSlope, D.same_side_intersection hI hN]
      have hn : S.slope.symm v ≠ S.slope.symm w := fun h ↦
        hne (congrArg Sum.inl (S.slope.symm.injective h))
      simpa only [Equiv.apply_symm_apply, Topo.Farey.JoinAdjacent] using
        OneHoledTorus.slope_edge S hn
    | inr w =>
      rw [Cut.fromSlope, Cut.fromSlope, D.opposite_side_intersection hI]
      simp only [zero_le, Topo.Farey.JoinAdjacent]
  | inr v =>
    cases w with
    | inl w =>
      rw [Cut.fromSlope, Cut.fromSlope, intersection_symm, D.opposite_side_intersection hI]
      simp only [zero_le, Topo.Farey.JoinAdjacent]
    | inr w =>
      rw [Cut.fromSlope, Cut.fromSlope, D.same_side_intersection hI hN]
      have hn : S.slope.symm v ≠ S.slope.symm w := fun h ↦
        hne (congrArg Sum.inr (S.slope.symm.injective h))
      simpa only [Equiv.apply_symm_apply, Topo.Farey.JoinAdjacent] using
        OneHoledTorus.slope_edge S hn

/-- A general assembly step with TOTAL functions on the ambient vertex types.
Unused vertices are sent to an arbitrary fixed slope; inverses are asserted
only on actual vertices, exactly as required by FareyAndDeletion.SimplicialEquiv. -/
def linkEquivOfCoordinates (a : Vertex) (f : Topo.Farey.SumVertex → Vertex)
    (hinj : Function.Injective f)
    (hmem : ∀ v, {f v} ∈ (K.link a (C1_singleton _)).faces)
    (hsurj : ∀ x, {x} ∈ (K.link a (C1_singleton _)).faces → ∃ v, f v = x)
    (hedge : ∀ v w, v ≠ w →
      (intersection (f v) (f w) ≤ 1 ↔ Topo.Farey.JoinAdjacent v w)) :
    Topo.Complex.SimplicialEquiv (K.link a (C1_singleton _))
      (Topo.Farey.complex.join Topo.Farey.complex) := by
  let L := K.link a (C1_singleton a)
  let g : Topo.Farey.SumVertex → {x : Vertex // {x} ∈ L.faces} := fun v ↦ ⟨f v, hmem v⟩
  have hg : Function.Bijective g := by
    refine ⟨fun v w h ↦ hinj (congrArg Subtype.val h), ?_⟩
    intro x
    obtain ⟨v, hv⟩ := hsurj x.1 x.2
    exact ⟨v, Subtype.ext hv⟩
  let E := Equiv.ofBijective g hg
  let decode : Vertex → Topo.Farey.SumVertex := fun x ↦
    if hx : {x} ∈ L.faces then E.symm ⟨x, hx⟩ else .inl Topo.Farey.zero
  have hfd (x : Vertex) (hx : {x} ∈ L.faces) : f (decode x) = x := by
    have h := congrArg Subtype.val (E.apply_symm_apply ⟨x, hx⟩)
    change f (E.symm ⟨x, hx⟩) = x at h
    simpa only [decode, dite_eq_left hx] using h
  have hdf (v : Topo.Farey.SumVertex) : decode (f v) = v := by
    dsimp only [decode]
    rw [dite_eq_left (hmem v)]
    exact E.symm_apply_apply v
  refine ⟨decode, f, ?_, ?_, hfd, fun v _ ↦ hdf v⟩
  · intro s hs
    apply (Topo.Farey.join_faces_iff _).mpr
    intro v hv w hw hvw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    have hxv : {x} ∈ L.faces := L.downward (Finset.singleton_subset_iff.mpr hx) hs
    have hyv : {y} ∈ L.faces := L.downward (Finset.singleton_subset_iff.mpr hy) hs
    have hxy : x ≠ y := fun h ↦ hvw (congrArg decode h)
    apply (hedge _ _ hvw).mp
    rw [hfd x hxv, hfd y hyv]
    exact (link_faces_iff a s).mp hs |>.2 x hx y hy hxy
  · intro s hs
    apply (link_faces_iff a _).mpr
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
      exact (link_vertex_iff a (f v)).mp (hmem v)
    · intro x hx y hy hxy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      have hvw : v ≠ w := fun h ↦ hxy (congrArg f h)
      exact (hedge _ _ hvw).mpr ((Topo.Farey.join_faces_iff _).mp hs v hv w hw hvw)

/-- Lemma 6.6 from the frozen individual-curve inputs, with no link theorem
or curve-complex dictionary supplied as a premise. -/
def Cut.fareyLink (hG : GeneralPosition) (hP : SeparatingParity) (hA : AnnulusIsotopy)
    (hT : TorusDichotomy) (hI : IncompressibleEssential) (hL : IncompressibleIsotopy)
    (hN : SubsurfaceIntersection) (ha : Separates a.1) (S : TorusSlopes) :
    Topo.Complex.SimplicialEquiv (K.link (classOf a) (C1_singleton _))
      (Topo.Farey.complex.join Topo.Farey.complex) :=
  linkEquivOfCoordinates (classOf a) (D.fromSlope hI S)
    (D.fromSlope_injective hI hL S) (D.fromSlope_in_link hI hT ha S)
    (D.fromSlope_surjective hG hP hA hI hL ha S) (D.fromSlope_edges hI hL hN S)

end Topo.GenusTwo
