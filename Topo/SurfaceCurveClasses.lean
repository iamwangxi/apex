import Topo.GenusTwoPolygon
import Topo.FareyLinkRetraction
import Mathlib.Data.ENat.Lattice

/-! Unoriented ambient classes, topological normal crossings, and the infimum
definition of intersection number. No existence of general position is assumed.+-/
noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.SurfaceCurves
universe u
variable {X : Type u} [TopologicalSpace X]
local instance (priority := 10000) classDecidableEq : DecidableEq (Class X) := Classical.decEq _

/-- A local chart straightens both curves to the two coordinate axes.
The chart domain is OPEN; no assertion about its closure is made. -/
def CrossesAt (Z W : Set X) (x : X) : Prop :=
  ∃ U : Set X, IsOpen U ∧ ∃ hx : x ∈ U, ∃ e : U ≃ₜ (ℝ × ℝ),
    e ⟨x, hx⟩ = (0, 0) ∧
    (∀ y : U, y.1 ∈ Z ↔ (e y).2 = 0) ∧
    (∀ y : U, y.1 ∈ W ↔ (e y).1 = 0)

theorem CrossesAt.symm {Z W : Set X} {x : X} (h : CrossesAt Z W x) :
    CrossesAt W Z x := by
  obtain ⟨U, ho, hx, e, he, hZ, hW⟩ := h
  refine ⟨U, ho, hx, e.trans (Homeomorph.prodComm ℝ ℝ), ?_, hW, hZ⟩
  change Prod.swap (e ⟨x, hx⟩) = (0, 0)
  rw [he]
  rfl

def Transverse (Z W : Set X) : Prop :=
  (Z ∩ W).Finite ∧ ∀ x ∈ Z ∩ W, CrossesAt Z W x

theorem Transverse.symm {Z W : Set X} (h : Transverse Z W) : Transverse W Z := by
  rw [Transverse, Set.inter_comm]
  exact ⟨h.1, fun x hx ↦ (h.2 x hx).symm⟩

/-- Values are extended naturals: the infimum of an empty spectrum is ∞,
not the misleading natural-number infimum 0. -/
def intersectionSpectrum (a b : Class X) : Set ℕ∞ :=
  {n | ∃ c d : Curve X, classOf c = a ∧ classOf d = b ∧
    Transverse c.1 d.1 ∧ n = ((c.1 ∩ d.1).ncard : ℕ∞)}

def intersection (a b : Class X) : ℕ∞ := sInf (intersectionSpectrum a b)

theorem spectrum_symm (a b : Class X) :
    intersectionSpectrum a b = intersectionSpectrum b a := by
  ext n
  constructor <;> rintro ⟨c, d, hc, hd, ht, hn⟩
  · exact ⟨d, c, hd, hc, ht.symm, by simpa [Set.inter_comm] using hn⟩
  · exact ⟨d, c, hd, hc, ht.symm, by simpa [Set.inter_comm] using hn⟩

theorem intersection_symm (a b : Class X) : intersection a b = intersection b a := by
  unfold intersection
  rw [spectrum_symm]

theorem intersection_le_count (c d : Curve X) (h : Transverse c.1 d.1) :
    intersection (classOf c) (classOf d) ≤ ((c.1 ∩ d.1).ncard : ℕ∞) :=
  sInf_le ⟨c, d, rfl, rfl, h, rfl⟩

/-- Well-ordering supplies attainment once general position supplies ONE pair. -/
theorem intersection_attained {a b : Class X}
    (h : (intersectionSpectrum a b).Nonempty) :
    ∃ c d : Curve X, classOf c = a ∧ classOf d = b ∧
      Transverse c.1 d.1 ∧ intersection a b = ((c.1 ∩ d.1).ncard : ℕ∞) :=
  csInf_mem h

theorem intersection_zero_iff (a b : Class X) :
    intersection a b = 0 ↔ ∃ c d : Curve X,
      classOf c = a ∧ classOf d = b ∧ Disjoint c.1 d.1 := by
  rw [intersection, ENat.sInf_eq_zero]
  constructor
  · rintro ⟨c, d, hc, hd, ht, hn⟩
    have hn0 : (c.1 ∩ d.1).ncard = 0 := by exact_mod_cast hn.symm
    exact ⟨c, d, hc, hd, Set.disjoint_iff_inter_eq_empty.mpr
      ((Set.ncard_eq_zero ht.1).mp hn0)⟩
  · rintro ⟨c, d, hc, hd, hdis⟩
    have he := Set.disjoint_iff_inter_eq_empty.mp hdis
    refine ⟨c, d, hc, hd, ?_, ?_⟩
    · exact ⟨by rw [he]; exact Set.finite_empty, by simp [he]⟩
    · simp [he]

/-- This is the paper's C₁, a clique complex rather than a simultaneous
minimum-representative complex. Distinctness excludes diagonal conditions. -/
def C1 (X : Type u) [TopologicalSpace X] : Topo.Complex (Class X) where
  faces := {s | ∀ a ∈ s, ∀ b ∈ s, a ≠ b → intersection a b ≤ 1}
  empty_mem := by simp
  downward hst ht := fun a ha b hb hab ↦ ht a (hst ha) b (hst hb) hab

theorem C1_singleton (a : Class X) : {a} ∈ (C1 X).faces := by
  intro c hc d hd hcd
  simp only [Finset.mem_singleton] at hc hd
  exact (hcd (hc.trans hd.symm)).elim

theorem C1_flag : (C1 X).IsFlag := by
  intro s hs a ha b hb hab
  exact hs a ha b hb a (by simp) b (by simp) hab

theorem C1_edge_iff {a b : Class X} (hab : a ≠ b) :
    {a, b} ∈ (C1 X).faces ↔ intersection a b ≤ 1 := by
  constructor
  · exact fun h ↦ h a (by simp) b (by simp) hab
  · intro h c hc d hd hcd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · exact (hcd rfl).elim
    · exact h
    · rw [intersection_symm]; exact h
    · exact (hcd rfl).elim

def separatingVertices (X : Type u) [TopologicalSpace X] : Set (Class X) :=
  {a | Separating a}

def KPrime (X : Type u) [TopologicalSpace X] : Topo.Complex (Class X) :=
  (C1 X).deletion (separatingVertices X)

theorem KPrime_full : KPrime X = (C1 X).full {a | ¬ Separating a} := rfl

theorem KPrime_mem (s : Finset (Class X)) :
    s ∈ (KPrime X).faces ↔ s ∈ (C1 X).faces ∧ ∀ a ∈ s, ¬ Separating a := Iff.rfl

theorem KPrime_flag : (KPrime X).IsFlag := C1_flag.full _

theorem link_vertex_iff (a b : Class X) :
    {b} ∈ ((C1 X).link a (C1_singleton a)).faces ↔
      a ≠ b ∧ intersection a b ≤ 1 := by
  classical
  simp only [Topo.Complex.link, Set.mem_ofPred_eq]
  simp only [Finset.mem_singleton]
  constructor
  · exact fun h ↦ ⟨h.1, (C1_edge_iff h.1).mp h.2⟩
  · exact fun h ↦ ⟨h.1, (C1_edge_iff h.1).mpr h.2⟩

end Topo.SurfaceCurves

namespace Topo.GenusTwo
abbrev Curve := SurfaceCurves.Curve Space
abbrev Vertex := SurfaceCurves.Class Space
abbrev geometricIntersection := @SurfaceCurves.intersection Space _
abbrev K := SurfaceCurves.C1 Space
abbrev KPrime := SurfaceCurves.KPrime Space
abbrev Sep := SurfaceCurves.separatingVertices Space

/-- The three identities of Corollary 6.5 are already available once
the geometrical nonadjacency claim has been proved. -/
theorem link_in_KPrime (hsep : K.IndependentVertices Sep) (a : Vertex) (ha : a ∈ Sep) :
    (K.link a (SurfaceCurves.C1_singleton a)).faces ⊆ KPrime.faces :=
  Topo.Complex.link_subset_deletion hsep a ha _

theorem star_inter_KPrime (hsep : K.IndependentVertices Sep) (a : Vertex) (ha : a ∈ Sep) :
    ((K.closedStar a (SurfaceCurves.C1_singleton a)).inter KPrime).faces =
      (K.link a (SurfaceCurves.C1_singleton a)).faces :=
  Topo.Complex.closedStar_inter_deletion hsep a ha _

theorem star_inter_star (hsep : K.IndependentVertices Sep) (a b : Vertex)
    (ha : a ∈ Sep) (hb : b ∈ Sep) (hab : a ≠ b) :
    ((K.closedStar a (SurfaceCurves.C1_singleton a)).inter
      (K.closedStar b (SurfaceCurves.C1_singleton b))).faces =
    ((K.link a (SurfaceCurves.C1_singleton a)).inter
      (K.link b (SurfaceCurves.C1_singleton b))).faces :=
  Topo.Complex.closedStar_inter_closedStar hsep a b ha hb _ _ hab

end Topo.GenusTwo
