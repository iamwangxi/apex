import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Geometry.Convex.ConvexSpace.Topology
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.UnitInterval
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Int.GCD
import Mathlib.Tactic

/-! Independent statements. This file imports only Mathlib, defines the weak
realization explicitly, and imports no project proof or assumed final result.
See docs/STATEMENTS.md for the premise-by-premise correspondence. -/

noncomputable section
open scoped Classical
open Topology Convexity
namespace CurveCoreStatement
universe u v

structure Complex (V : Type u) where
  faces : Set (Finset V)
  empty_mem : ∅ ∈ faces
  downward : ∀ {s t}, s ⊆ t → t ∈ faces → s ∈ faces

namespace Complex
variable {V : Type u} {W : Type v}
abbrev Face (K : Complex V) := {s : Finset V // s ∈ K.faces}
def Realization (K : Complex V) :=
  {w : StdSimplex ℝ V // w.weights.support ∈ K.faces}

private theorem support_map_subset (s : Finset V) (w : StdSimplex ℝ s) :
    (w.map (Subtype.val : s → V)).weights.support ⊆ s := by
  classical
  intro a ha
  by_contra h
  have hz : (w.map (Subtype.val : s → V)).weights a = 0 :=
    Finsupp.mapDomain_of_notMem_range w.weights a (by simpa using h)
  exact (Finsupp.mem_support_iff.mp ha) hz

def faceInclusion (K : Complex V) (s : K.Face) (w : StdSimplex ℝ s.1) :
    K.Realization := ⟨w.map Subtype.val, K.downward (support_map_subset s.1 w) s.2⟩

instance realizationTopology (K : Complex V) : TopologicalSpace K.Realization :=
  ⨆ s : K.Face, TopologicalSpace.coinduced (K.faceInclusion s) inferInstance

def full (K : Complex V) (S : Set V) : Complex V where
  faces := {s | s ∈ K.faces ∧ ∀ a ∈ s, a ∈ S}
  empty_mem := ⟨K.empty_mem, by simp⟩
  downward hst ht := ⟨K.downward hst ht.1, fun a ha ↦ ht.2 a (hst ha)⟩

def link (K : Complex V) (a : V) (ha : {a} ∈ K.faces) : Complex V where
  faces := {s | a ∉ s ∧ insert a s ∈ K.faces}
  empty_mem := ⟨by simp, by simpa using ha⟩
  downward hst ht := ⟨fun h ↦ ht.1 (hst h),
    K.downward (Finset.insert_subset_insert a hst) ht.2⟩

def join (K : Complex V) (L : Complex W) : Complex (V ⊕ W) where
  faces := {s | s.toLeft ∈ K.faces ∧ s.toRight ∈ L.faces}
  empty_mem := ⟨by convert K.empty_mem using 1; ext a; simp,
    by convert L.empty_mem using 1; ext a; simp⟩
  downward hst ht := ⟨K.downward (Finset.toLeft_subset_toLeft hst) ht.1,
    L.downward (Finset.toRight_subset_toRight hst) ht.2⟩

/-- Full spatial and relative conclusion, including joint continuity. -/
def StrongRetracts (K L : Complex V) : Prop :=
  ∃ H : K.Realization × unitInterval → K.Realization,
    Continuous H ∧ (∀ x, H (x, 0) = x) ∧
    (∀ x, (H (x, 1)).1.weights.support ∈ L.faces) ∧
    (∀ x t, x.1.weights.support ∈ L.faces → H (x, t) = x)
end Complex

/-- Abstract §6.2 / Theorem 6.8: independence and contractible links are inputs.
No flagness, cardinality, local finiteness, cone vertex, or final retraction is assumed. -/
def IndependentDeletion : Prop :=
  ∀ (V : Type u) (K : Complex V) (S : Set V),
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → {a, b} ∉ K.faces) →
    (∀ a (_hSa : a ∈ S) (ha : {a} ∈ K.faces),
      ContractibleSpace (K.link a ha).Realization) →
    K.StrongRetracts (K.full Sᶜ)

def JoinContractible : Prop :=
  ∀ (V : Type u) (W : Type v) (K : Complex V) (L : Complex W),
    ContractibleSpace K.Realization → ContractibleSpace (K.join L).Realization

namespace Farey
abbrev Vec := ℤ × ℤ
def det (a b : Vec) : ℤ := a.1 * b.2 - a.2 * b.1
def Primitive (a : Vec) : Prop := ∃ b : Vec, det a b = 1
def Normalized (a : Vec) : Prop := 0 ≤ a.2 ∧ (a.2 = 0 → a.1 = 1)
def Vertex := {a : Vec // Primitive a ∧ Normalized a}
def complex : Complex Vertex where
  faces := {s | ∀ a ∈ s, ∀ b ∈ s, a ≠ b → (det a.1 b.1).natAbs = 1}
  empty_mem := by simp
  downward hst ht := fun a ha b hb hne ↦ ht a (hst ha) b (hst hb) hne
end Farey

def FareyContractible : Prop := ContractibleSpace Farey.complex.Realization

namespace Disk
abbrev PuncturedDisk := {z : ℂ // z ≠ 0 ∧ ‖z‖ ≤ 1}
def boundaryPoint : PuncturedDisk := ⟨1, by norm_num⟩
def targetPoint : PuncturedDisk := ⟨(1 / 4 : ℂ), by norm_num [Complex.norm_def]⟩
def radius (t : unitInterval) : ℝ := 1 - 3 / 4 * (t : ℝ)
def profile (r : ℝ) : ℝ := max 0 (min 1 (3 - 4 * r))
def representative (n : ℤ) (t : unitInterval) : ℂ :=
  Complex.exp (((2 * Real.pi * (n : ℝ) * profile ‖(radius t : ℂ)‖ : ℝ) : ℂ) *
    Complex.I) * (radius t : ℂ)
end Disk

/-- Ordinary relative path homotopy, with two distinct fixed endpoints.
This does not assert ambient-isotopy classification on a marked sphere. -/
def PuncturedDiskClassification : Prop :=
  ∃ reps : ℤ → Path Disk.boundaryPoint Disk.targetPoint,
    (∀ n t, (reps n t).1 = Disk.representative n t) ∧
    Function.Bijective (fun n ↦ Path.Homotopic.Quotient.mk (reps n))

end CurveCoreStatement
end

/-! The finite ribbon incidence definitions are frozen here, before any proof.
The proof modules import these definitions; no theorem is imported back. -/

namespace Topo.Budget
universe u
variable {A : Type u} [Fintype A] [DecidableEq A]

def Step (adj : A → A → Prop) (r : Finset A) (a b : A) : Prop :=
  a ∈ r ∧ b ∈ r ∧ adj a b

def Connected (adj : A → A → Prop) (r : Finset A) : Prop :=
  r.Nonempty ∧ ∀ a ∈ r, ∀ b ∈ r, Relation.ReflTransGen (Step adj r) a b

def Region (adj : A → A → Prop) (active r : Finset A) : Prop :=
  Connected adj r ∧ r ⊆ active ∧
    ∀ a ∈ r, ∀ b ∈ active, adj a b → b ∈ r

end Topo.Budget

namespace Topo.Budget

abbrev Mark := Fin 6
abbrev Dart (E : Type*) := E × Bool

inductive Atom (E F : Type*)
  | mark : Mark → Atom E F
  | edge : E → Atom E F
  | face : F → Atom E F
  deriving DecidableEq, Fintype

structure Map (E F : Type*) where
  tail : E → Mark
  head : E → Mark
  rotation : Equiv.Perm (Dart E)
  side : Dart E → F
  unusedFace : Mark → F

variable {E F : Type*} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

namespace Map

def ends (M : Map E F) (e : E) : Finset Mark := {M.tail e, M.head e}
def Loop (M : Map E F) (e : E) : Prop := M.tail e = M.head e
instance (M : Map E F) (e : E) : Decidable (M.Loop e) := inferInstanceAs (Decidable (_ = _))

def used (M : Map E F) (q : Finset E) : Finset Mark := q.biUnion M.ends
def family (M : Map E F) (e : E) : Finset E := Finset.univ.filter (fun f ↦ M.ends f = M.ends e)

def IsObject (M : Map E F) (o : Finset E) : Prop :=
  (∃ e, M.Loop e ∧ o = {e}) ∨
  ∃ e, ¬ M.Loop e ∧ 2 ≤ (M.family e).card ∧ o = M.family e

abbrev Object (M : Map E F) := {o : Finset E // M.IsObject o}

def PureBad (M : Map E F) : Prop :=
  ∀ e, M.Loop e ∨ ∃ f, f ≠ e ∧ ¬ M.Loop e ∧ ¬ M.Loop f ∧ M.ends f = M.ends e

def Active (M : Map E F) (q : Finset E) : Atom E F → Prop
    | .mark v => v ∉ M.used q
    | .edge e => e ∉ q
    | .face _ => True

instance (M : Map E F) (q : Finset E) (a : Atom E F) : Decidable (M.Active q a) := by
  cases a <;> unfold Active <;> infer_instance

def active (M : Map E F) (q : Finset E) : Finset (Atom E F) :=
  Finset.univ.filter (M.Active q)

def directed (M : Map E F) : Atom E F → Atom E F → Prop
  | .mark v, .edge e => v ∈ M.ends e
  | .edge e, .face f => M.side (e, false) = f ∨ M.side (e, true) = f
  | .mark v, .face f => v ∉ M.used Finset.univ ∧ M.unusedFace v = f
  | _, _ => False

def adj (M : Map E F) (a b : Atom E F) : Prop := M.directed a b ∨ M.directed b a
instance (M : Map E F) (a b : Atom E F) : Decidable (M.adj a b) := by
  cases a <;> cases b <;> unfold adj directed <;> infer_instance

theorem adj_symm (M : Map E F) : Symmetric M.adj := fun _ _ ↦ Or.symm

def IsRegion (M : Map E F) (q : Finset E) (r : Finset (Atom E F)) : Prop :=
  Region M.adj (M.active q) r

def boundary (M : Map E F) (q : Finset E) (r : Finset (Atom E F)) : Finset E :=
  q.filter fun e ↦ Atom.face (M.side (e, false)) ∈ r ∨ Atom.face (M.side (e, true)) ∈ r

def X (M : Map E F) (q : Finset E) (r : Finset (Atom E F)) : Finset Mark :=
  M.used (M.boundary q r)

def inside (r : Finset (Atom E F)) : Finset Mark :=
  Finset.univ.filter fun v ↦ Atom.mark v ∈ r

def k (r : Finset (Atom E F)) : ℕ := (inside r).card

def repeatedPairs (M : Map E F) : Finset (Finset Mark) :=
  (Finset.univ.filter fun e ↦ ¬ M.Loop e ∧ 2 ≤ (M.family e).card).image M.ends

def Clean (M : Map E F) (q : Finset E) (r : Finset (Atom E F)) : Prop :=
  ∀ a ∈ M.X q r, ∀ b ∈ M.X q r, a ≠ b → {a, b} ∈ M.repeatedPairs

instance (M : Map E F) (q : Finset E) (r : Finset (Atom E F)) :
    Decidable (M.Clean q r) := by unfold Clean; infer_instance

structure Gap (M : Map E F) where
  owner : M.Object
  atoms : Finset (Atom E F)
  region : M.IsRegion owner.1 atoms

def Free (M : Map E F) (g : M.Gap) : Prop :=
  ∀ o : M.Object, o ≠ g.owner → ¬ (∀ e ∈ o.1, Atom.edge e ∈ g.atoms)

def IsFace (M : Map E F) (r : Finset (Atom E F)) : Prop := M.IsRegion Finset.univ r

def GoodFace (M : Map E F) (r : Finset (Atom E F)) : Prop :=
  M.IsFace r ∧ ∃ g : M.Gap, g.atoms = r ∧ M.Free g ∧
    M.Clean Finset.univ r ∧ (k r = 1 ∨ k r = 2)

/-- Definition 2.3 for loops: neither side of the single loop is empty of marks. -/
def Essential (M : Map E F) : Prop :=
  ∀ e, M.Loop e → ∀ r, M.IsRegion {e} r → 0 < k r

/-- Empty bigon exclusion. For same-basepoint loops, only a mixed region whose
boundary uses both edges is tested. This does not classify loops by mark sets. -/
def DistinctArcs (M : Map E F) : Prop :=
  ∀ e f, e ≠ f → M.ends e = M.ends f → ∀ r,
    M.IsRegion {e, f} r → M.boundary {e, f} r = {e, f} → 0 < k r

def Legal (M : Map E F) : Prop := M.Essential ∧ M.DistinctArcs

/-- The remaining local sphere-map facts. These are separation and boundary
degree statements for one object, with no freeness or budget in the fields. -/
structure ObjectPlanarity (M : Map E F) : Prop where
  separates : ∀ o : M.Object, ∃ r s,
    M.IsRegion o.1 r ∧ M.IsRegion o.1 s ∧ r ≠ s
  boundary_shape : ∀ o : M.Object, ∀ r, M.IsRegion o.1 r →
    (∃ e, M.Loop e ∧ o.1 = {e} ∧ M.boundary o.1 r = {e}) ∨
    (∃ e f, e ≠ f ∧ ¬ M.Loop e ∧ M.ends e = M.ends f ∧
      e ∈ o.1 ∧ f ∈ o.1 ∧ M.boundary o.1 r = {e, f})

def flip : Equiv.Perm (Dart E) where
  toFun d := (d.1, !d.2)
  invFun d := (d.1, !d.2)
  left_inv := by intro d; cases d with | mk e b => cases b <;> rfl
  right_inv := by intro d; cases d with | mk e b => cases b <;> rfl

def origin (M : Map E F) (d : Dart E) : Mark := if d.2 then M.head d.1 else M.tail d.1
def facePerm (M : Map E F) : Equiv.Perm (Dart E) := flip.trans M.rotation

def orbit (p : Equiv.Perm (Dart E)) (d : Dart E) : Finset (Dart E) :=
  (Finset.range (Fintype.card (Dart E))).image fun n ↦ (p ^ n) d

def boundaryCount (M : Map E F) (f : F) : ℕ :=
  ((Finset.univ.filter fun d ↦ M.side d = f).image (orbit M.facePerm)).card

/-- Gluing the ribbon graph to genus-zero complementary pieces. Boundary
cycles grouped by `side` can belong to distinct graph components. -/
structure Spherical (M : Map E F) : Prop where
  rotation_origin : ∀ d, M.origin (M.rotation d) = M.origin d
  vertex_cycle : ∀ d d', M.origin d = M.origin d' →
    ∃ n < Fintype.card (Dart E), (M.rotation ^ n) d = d'
  side_cycle : ∀ d, M.side (M.facePerm d) = M.side d
  face_incident : ∀ f, Fintype.card E = 0 ∨ ∃ d, M.side d = f
  connected : Connected M.adj Finset.univ
  euler : (M.used Finset.univ).card +
    (∑ f : F, (2 - (M.boundaryCount f : ℤ))) = (Fintype.card E : ℤ) + 2
  objects : M.ObjectPlanarity

end Map
end Topo.Budget

namespace CurveCoreStatement

/-- Lemma 9.15 in the finite ribbon incidence model. Both local planarity
clauses, both legality clauses, pure badness, and a nonempty edge set are premises.
A good face is solely the conclusion. No spherical/Euler package is assumed. -/
def RibbonBudget : Prop :=
  ∀ (E F : Type) [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    [Nonempty E] (M : Topo.Budget.Map E F),
    M.ObjectPlanarity → M.Legal → M.PureBad → ∃ r, M.GoodFace r

end CurveCoreStatement
