import Topo.SphereEssential
import Topo.EndpointBadFaces

/-! The actual ambient-isotopy quotient and the simultaneous-representative complex. -/

noncomputable section
open Set Topology Classical

namespace Topo.MarkedSphere

def arcSetoid : Setoid Arc where
  r a b := AmbientIsotopic marks a.1 b.1
  iseqv := ⟨fun a ↦ AmbientIsotopic.refl marks a.1,
    fun {_ _} ↦ AmbientIsotopic.symm, fun {_ _ _} ↦ AmbientIsotopic.trans⟩

abbrev ArcClass := Quotient arcSetoid

def ArcClass.mk (a : Arc) : ArcClass := Quotient.mk arcSetoid a

theorem ArcClass.mk_eq_iff (a b : Arc) :
    ArcClass.mk a = ArcClass.mk b ↔ AmbientIsotopic marks a.1 b.1 := Quotient.eq

def ArcClass.ends : ArcClass → Finset Mark :=
  Quotient.lift Arc.ends (fun _ _ h ↦ isotopic_endpoints h)

def ArcClass.Loop (c : ArcClass) : Prop := c.ends.card = 1

def ArcClass.Essential : ArcClass → Prop :=
  Quotient.lift (fun a : Arc ↦ Topo.MarkedSphere.Essential a.1)
    (fun _ _ h ↦ propext (isotopic_essential h))

@[simp] theorem ArcClass.mk_ends (a : Arc) : (ArcClass.mk a).ends = a.ends := rfl
@[simp] theorem ArcClass.mk_loop (a : Arc) : (ArcClass.mk a).Loop ↔ a.Loop := Iff.rfl
@[simp] theorem ArcClass.mk_essential (a : Arc) :
    (ArcClass.mk a).Essential ↔ Topo.MarkedSphere.Essential a.1 := Iff.rfl

abbrev EssentialArc := {a : Arc // Essential a.1}

/-- Vertices are essential classes, including essential based circles. -/
abbrev Vertex := {c : ArcClass // c.Essential}

def classOf (a : EssentialArc) : Vertex := ⟨ArcClass.mk a.1, a.2⟩
def Vertex.ends (v : Vertex) : Finset Mark := v.1.ends
def Vertex.Loop (v : Vertex) : Prop := v.1.Loop

@[simp] theorem classOf_ends (a : EssentialArc) : (classOf a).ends = a.1.ends := rfl
@[simp] theorem classOf_loop (a : EssentialArc) : (classOf a).Loop ↔ a.1.Loop := Iff.rfl

theorem classOf_eq_iff (a b : EssentialArc) :
    classOf a = classOf b ↔ AmbientIsotopic marks a.1.1 b.1.1 := by
  rw [Subtype.ext_iff]
  exact ArcClass.mk_eq_iff a.1 b.1

theorem Vertex.exists_rep (v : Vertex) : ∃ a : EssentialArc, classOf a = v := by
  obtain ⟨a, ha⟩ := Quotient.mk_surjective v.1
  have he : Essential a.1 := by
    have hv := v.2
    rw [← ha] at hv
    exact hv
  exact ⟨⟨a, he⟩, Subtype.ext ha⟩

def Vertex.rep (v : Vertex) : EssentialArc := Classical.choose v.exists_rep

@[simp] theorem Vertex.rep_class (v : Vertex) : classOf v.rep = v :=
  Classical.choose_spec v.exists_rep

theorem Vertex.ends_card (v : Vertex) : v.ends.card = 1 ∨ v.ends.card = 2 := by
  rw [← v.rep_class]
  exact v.rep.1.ends_card

theorem Vertex.loop_iff_circle (v : Vertex) :
    v.Loop ↔ Nonempty (CircleWitness v.rep.1.1) := by
  have he : v.rep.1.ends = v.ends := congrArg Vertex.ends v.rep_class
  have hl : v.Loop ↔ v.rep.1.Loop := by
    change v.ends.card = 1 ↔ v.rep.1.ends.card = 1
    rw [he]
  exact hl.trans v.rep.1.loop_iff_circle

/-- A single choice of representatives for the whole finite system.
Finite-set vertices already enforce distinct classes; this is not a clique definition. -/
def IsFace (s : Finset Vertex) : Prop :=
  ∃ r : Vertex → EssentialArc,
    (∀ v ∈ s, classOf (r v) = v) ∧
    ∀ v ∈ s, ∀ w ∈ s, v ≠ w → Disjoint (r v).1.interior (r w).1.interior

def arcComplex : Topo.Complex Vertex where
  faces := {s | IsFace s}
  empty_mem := ⟨Vertex.rep, by simp, by simp⟩
  downward := by
    intro s t hst ht
    obtain ⟨r, hr, hd⟩ := ht
    exact ⟨r, fun v hv ↦ hr v (hst hv),
      fun v hv w hw hn ↦ hd v (hst hv) w (hst hw) hn⟩

/-- The complex denoted `A` in Definition 2.5. -/
abbrev A := arcComplex

@[simp] theorem mem_arcComplex (s : Finset Vertex) :
    s ∈ arcComplex.faces ↔ IsFace s := Iff.rfl

theorem singleton_face (v : Vertex) : {v} ∈ arcComplex.faces := by
  refine ⟨Vertex.rep, fun w _ ↦ w.rep_class, ?_⟩
  intro a ha b hb hn
  simp only [Finset.mem_singleton] at ha hb
  exact False.elim (hn (ha.trans hb.symm))

/-- The explicit non-isotopy requirement in Definition 2.5 follows from the
class labels, and does not identify vertices by their endpoint pairs. -/
theorem representatives_nonisotopic {s : Finset Vertex} {r : Vertex → EssentialArc}
    (hr : ∀ v ∈ s, classOf (r v) = v) {v w : Vertex}
    (hv : v ∈ s) (hw : w ∈ s) (hne : v ≠ w) :
    ¬ AmbientIsotopic marks (r v).1.1 (r w).1.1 := by
  intro hi
  have he := (classOf_eq_iff (r v) (r w)).mpr hi
  rw [hr v hv, hr w hw] at he
  exact hne he

/-- Intersection away from `B` is exactly intersection of arc interiors. -/
theorem interiors_disjoint_iff (a b : Arc) :
    Disjoint a.interior b.interior ↔ a.1 ∩ b.1 ⊆ marks := by
  constructor
  · intro hd x hx
    by_contra hm
    exact Set.disjoint_left.mp hd ⟨hx.1, hm⟩ ⟨hx.2, hm⟩
  · intro hs
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hx.2 (hs ⟨hx.1, hy.1⟩)

/-- The original StratifiedContraction filtration, now on genuine sphere ambient-isotopy classes. -/
def badFiltration : Topo.BadFiltration arcComplex :=
  Topo.BadFiltration.ofEndpoints arcComplex Vertex.Loop Vertex.ends

theorem stage_zero (s : Finset Vertex) :
    s ∈ (badFiltration.stage 0).faces ↔
      s ∈ arcComplex.faces ∧ (∀ v ∈ s, ¬ v.Loop) ∧
        ∀ v ∈ s, ∀ w ∈ s, v.ends = w.ends → v = w :=
  Topo.BadFiltration.mem_stage_zero_ofEndpoints arcComplex Vertex.Loop Vertex.ends s

theorem bad_vertices (s : Finset Vertex) (v : Vertex) :
    v ∈ badFiltration.bv s ↔ v ∈ s ∧
      (v.Loop ∨ (¬ v.Loop ∧ ∃ w ∈ s, w ≠ v ∧ ¬ w.Loop ∧ w.ends = v.ends)) :=
  Topo.BadFiltration.mem_bv_ofEndpoints arcComplex Vertex.Loop Vertex.ends s v

end Topo.MarkedSphere
