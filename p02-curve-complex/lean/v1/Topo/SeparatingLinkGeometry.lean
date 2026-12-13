import Topo.OneHoledTorusFarey

/-! Actual representatives and side/slope coordinates of a separating link.
This is derived geometry, not another classical input package.
-/
noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.OneHoledTorus
open SurfaceCurves

def Vertex.rep (v : Vertex) : SurfaceCurves.Curve Space := Classical.choose v.2
theorem Vertex.rep_class (v : Vertex) : classOf v.rep = v.1 :=
  (Classical.choose_spec v.2).1
theorem Vertex.rep_proper (v : Vertex) : Proper v.rep := (Classical.choose_spec v.2).2

end Topo.OneHoledTorus

namespace Topo.GenusTwo
open SurfaceCurves GenusTwoInputs
variable {a : Curve} (D : Cut a)

def Cut.liftCurve (hI : IncompressibleEssential) (b : Bool) (v : OneHoledTorus.Vertex) :
    Curve := ⟨D.include b '' v.rep.1, by
  obtain ⟨w⟩ := v.rep.2.1
  exact ⟨⟨D.include b ∘ w.param, (D.include_embedding b).comp w.embedding,
    by simpa only [Set.range_comp] using congrArg (Set.image (D.include b)) w.image⟩⟩,
    hI a D b v.rep v.rep_proper⟩

def Cut.liftVertex (hI : IncompressibleEssential) (b : Bool) (v : OneHoledTorus.Vertex) :
    Vertex := classOf (D.liftCurve hI b v)

theorem Cut.lift_side (hI : IncompressibleEssential) (b : Bool) (v : OneHoledTorus.Vertex) :
    (D.liftCurve hI b v).1 ⊆ D.side b := by
  rw [← D.include_inside]
  exact Set.image_mono v.rep_proper.1

theorem Cut.lift_nonseparating (hI : IncompressibleEssential) (hT : TorusDichotomy)
    (b : Bool) (v : OneHoledTorus.Vertex) : ¬ Separating (D.liftVertex hI b v) := by
  change ¬ Separates (D.include b '' v.rep.1)
  intro hs
  apply hs
  apply D.complement_preconnected b v.rep v.rep_proper.1
  exact (hT v.rep v.rep_proper.1).resolve_left v.rep_proper.2

theorem Cut.lift_injective (hI : IncompressibleEssential) (hL : IncompressibleIsotopy)
    {b e : Bool} {v w : OneHoledTorus.Vertex}
    (h : D.liftVertex hI b v = D.liftVertex hI e w) : b = e ∧ v = w := by
  have hiso := (classOf_eq_iff (D.liftCurve hI b v) (D.liftCurve hI e w)).mp h
  have he := (hL a D b e v.rep w.rep v.rep_proper w.rep_proper).mp hiso
  refine ⟨he.1, Subtype.ext ?_⟩
  have hc := (classOf_eq_iff v.rep w.rep).mpr he.2
  simpa only [v.rep_class, w.rep_class] using hc

theorem Cut.lift_disjoint (hI : IncompressibleEssential) (b : Bool)
    (v : OneHoledTorus.Vertex) : Disjoint a.1 (D.liftCurve hI b v).1 := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact D.side_avoids b (D.lift_side hI b v hy) hx

theorem Cut.lift_in_link (hI : IncompressibleEssential) (hT : TorusDichotomy)
    (ha : Separates a.1) (b : Bool) (v : OneHoledTorus.Vertex) :
    {D.liftVertex hI b v} ∈ (K.link (classOf a) (C1_singleton _)).faces := by
  apply (link_vertex_iff _ _).mpr
  refine ⟨?_, ?_⟩
  · intro h
    have hsa : Separating (classOf a) := ha
    exact D.lift_nonseparating hI hT b v (h ▸ hsa)
  · have hi : intersection (classOf a) (D.liftVertex hI b v) = 0 :=
      (intersection_zero_iff _ _).mpr
        ⟨a, D.liftCurve hI b v, rfl, rfl, D.lift_disjoint hI b v⟩
    rw [hi]
    exact zero_le

theorem Cut.link_vertex_localization (hG : GeneralPosition) (hP : SeparatingParity)
    (hA : AnnulusIsotopy) (hI : IncompressibleEssential) (hL : IncompressibleIsotopy)
    (ha : Separates a.1) (x : Vertex)
    (hx : {x} ∈ (K.link (classOf a) (C1_singleton _)).faces) :
    ∃ b v, D.liftVertex hI b v = x := by
  obtain ⟨hne, hi⟩ := (link_vertex_iff _ _).mp hx
  have hsa : Separating (classOf a) := (separating_classOf a).mpr ha
  have hzero := adjacent_separating_intersection_zero hG hP hsa hi
  obtain ⟨c, hc, hdis⟩ := disjoint_fixed_representative a x hzero
  obtain ⟨b, hb⟩ := D.localize hdis
  obtain ⟨d, hdi, hd⟩ := subsurfacePullback a c D b hb
  have hdp : OneHoledTorus.Proper d := by
    refine ⟨hdi, ?_⟩
    intro hpar
    have hm := annulus_map (D.include_embedding b) hpar
    rw [hd, D.include_boundary] at hm
    have he := (classOf_eq_iff c a).mpr (hA c a hm)
    exact hne (he.symm.trans hc)
  let v : OneHoledTorus.Vertex := ⟨classOf d, d, rfl, hdp⟩
  have hrep : Isotopic v.rep.1 d.1 := (classOf_eq_iff v.rep d).mp v.rep_class
  have himage := (hL a D b b v.rep d v.rep_proper hdp).mpr ⟨rfl, hrep⟩
  refine ⟨b, v, ?_⟩
  have heq : Isotopic (D.liftCurve hI b v).1 c.1 := by
    simpa only [Cut.liftCurve, hd] using himage
  exact ((classOf_eq_iff _ _).mpr heq).trans hc

theorem Cut.same_side_intersection (hI : IncompressibleEssential)
    (hN : SubsurfaceIntersection) (b : Bool) (v w : OneHoledTorus.Vertex) :
    intersection (D.liftVertex hI b v) (D.liftVertex hI b w) = intersection v.1 w.1 := by
  have h := hN a D b v.rep w.rep (D.liftCurve hI b v) (D.liftCurve hI b w)
    v.rep_proper w.rep_proper rfl rfl
  simpa only [Cut.liftVertex, v.rep_class, w.rep_class] using h

theorem Cut.opposite_side_intersection (hI : IncompressibleEssential)
    (v w : OneHoledTorus.Vertex) :
    intersection (D.liftVertex hI false v) (D.liftVertex hI true w) = 0 := by
  apply (intersection_zero_iff _ _).mpr
  exact ⟨D.liftCurve hI false v, D.liftCurve hI true w, rfl, rfl,
    D.disjoint.mono (D.lift_side hI false v) (D.lift_side hI true w)⟩

end Topo.GenusTwo
