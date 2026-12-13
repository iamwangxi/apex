import Topo.DiskArcCertificates

/-!
# Primitive geometric dictionary for the two-mark word model

The local disjointness dictionary can be discharged from a base two-edge tree,
a group action preserving disjointness and the homotopy normal-form dictionary.
There is no assumption about the core being adjacent to all arc classes.
The record is not instantiated with an ambient-isotopy quotient in this task.
-/

noncomputable section

namespace Topo.DiskArc

universe u v w

/-- Input granularity for a geometric interpretation: ordinary group action,
one base tree per boundary leaf/endpoint, and the separate class dictionary.
The action should be full twists, and the normal-class field is established by
fundamental-groupoid classification and homotopy-to-isotopy, not by Cone.
For a marked disk the core uses C4d's exact two-interior-mark hypothesis;
the boundary-to-interior spokes use C4m, not C4i or C4d. -/
structure TwoInterpretation (B : Type u) (C : Type v) where
  Representative : Type w
  classOf : Representative → C
  disjoint : Representative → Representative → Prop
  disjoint_symm : ∀ a b, disjoint a b → disjoint b a
  act : TwistWord → Representative → Representative
  act_one : ∀ a, act 1 a = a
  act_mul : ∀ g h a, act (g * h) a = act g (act h a)
  disjoint_act : ∀ g a b, disjoint a b → disjoint (act g a) (act g b)
  base : Seed B → Representative
  base_tree : ∀ x i, disjoint (base .inner) (base (.spoke x i))
  classMap : TwoArc B ↪ C
  normal_class : ∀ g seed, classOf (act g (base seed)) = classMap (TwoRep.arc ⟨seed, g⟩)

variable {B : Type u} {C : Type v} (J : TwoInterpretation.{u, v, w} B C)

def TwoInterpretation.interpret (a : TwoRep B) : J.Representative :=
  J.act a.chart (J.base a.seed)

theorem TwoInterpretation.class_interpret (a : TwoRep B) :
    J.classOf (J.interpret a) = J.classMap a.arc := J.normal_class a.chart a.seed

/-- Soundness is derived from the base tree and common action. -/
theorem TwoInterpretation.rep_certificate_sound {a b : TwoRep B} (h : RepDisjoint a b) :
    J.disjoint (J.interpret a) (J.interpret b) := by
  obtain ⟨x, i, g, s, t, hst, rfl, rfl⟩ := h
  cases s <;> cases t
  · exact False.elim (hst rfl)
  · exact J.disjoint_act g _ _ (J.base_tree x i)
  · exact J.disjoint_act g _ _ (J.disjoint_symm _ _ (J.base_tree x i))
  · exact False.elim (hst rfl)

theorem TwoInterpretation.certificate_sound {a b : TwoArc B} (h : TwoCompatible a b) :
    ∃ ra rb : J.Representative,
      J.classOf ra = J.classMap a ∧ J.classOf rb = J.classMap b ∧ J.disjoint ra rb := by
  obtain ⟨ra, rb, ha, hb, hd⟩ := h
  exact ⟨J.interpret ra, J.interpret rb, by rw [J.class_interpret, ha],
    by rw [J.class_interpret, hb], J.rep_certificate_sound hd⟩

/-- The conclusion for every reduced-word class follows; it is not a record
field. The apex is always `classMap core`. -/
theorem TwoInterpretation.core_avoids (w : TwoArc B) (hw : w ≠ core) :
    ∃ ra rb : J.Representative,
      J.classOf ra = J.classMap core ∧ J.classOf rb = J.classMap w ∧ J.disjoint ra rb := by
  obtain ⟨r, hr, hd⟩ := core_disjoint_rep (liftArc w) (by simpa using hw)
  exact J.certificate_sound ⟨r, liftArc w, hr, arc_lift w, hd⟩

theorem TwoInterpretation.winding_classes_distinct (x : B) (i : Bool) {n m : ℤ}
    (hnm : n ≠ m) : J.classMap (windingArc x i n) ≠ J.classMap (windingArc x i m) :=
  fun h ↦ windingArc_ne x i hnm (J.classMap.injective h)

end Topo.DiskArc
