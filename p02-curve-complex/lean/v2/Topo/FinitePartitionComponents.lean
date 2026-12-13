import Topo.BudgetRegions
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homeomorph.Lemmas

/-! A finite incidence partition determines the actual connected components
provided adjacent atoms connect and region supports are relatively open.
This file has no surface, arc, or ribbon hypotheses. -/

noncomputable section
open Set Topology

namespace Topo.FinitePartition

universe u v
variable {X : Type u} [TopologicalSpace X]
variable {A : Type v} [Fintype A] [DecidableEq A]

def support (atom : A → Set X) (r : Finset A) : Set X :=
  ⋃ a ∈ (r : Set A), atom a

def Regions (adj : A → A → Prop) (active : Finset A) :=
  {r : Finset A // Budget.Region adj active r}

def Components (S : Set X) :=
  {C : Set X // ∃ x ∈ S, connectedComponentIn S x = C}

/-- All geometric assumptions are explicit. In particular openness is an
assumption about entire graph components, not about individual atoms. -/
structure ComponentPartition (S : Set X) (active : Finset A)
    (adj : A → A → Prop) (atom : A → Set X) : Prop where
  symmetric : Symmetric adj
  cover : support atom active = S
  disjoint : ∀ a ∈ active, ∀ b ∈ active, a ≠ b → Disjoint (atom a) (atom b)
  connected : ∀ a ∈ active, IsConnected (atom a)
  adjacent : ∀ a ∈ active, ∀ b ∈ active, adj a b → IsPreconnected (atom a ∪ atom b)
  open_support : ∀ r, Budget.Region adj active r →
    IsOpen ((Subtype.val : S → X) ⁻¹' support atom r)

theorem mem_support {atom : A → Set X} {r : Finset A} {x : X} :
    x ∈ support atom r ↔ ∃ a ∈ r, x ∈ atom a := by
  simp only [support, Set.mem_iUnion, Finset.mem_coe, exists_prop]

theorem support_mono (atom : A → Set X) {r s : Finset A} (h : r ⊆ s) :
    support atom r ⊆ support atom s := by
  rintro x hx
  obtain ⟨a, ha, hx⟩ := mem_support.mp hx
  exact mem_support.mpr ⟨a, h ha, hx⟩

/-- The graph-walk argument uses connected unions of adjacent atoms; it
does not pretend that disjoint atoms have nonempty intersections. -/
theorem support_connected {atom : A → Set X} {adj : A → A → Prop}
    {r : Finset A} (hr : Budget.Connected adj r)
    (hc : ∀ a ∈ r, IsConnected (atom a))
    (he : ∀ a ∈ r, ∀ b ∈ r, adj a b → IsPreconnected (atom a ∪ atom b)) :
    IsConnected (support atom r) := by
  obtain ⟨a, ha⟩ := hr.1
  obtain ⟨x, hx⟩ := (hc a ha).nonempty
  have hxs : x ∈ support atom r := mem_support.mpr ⟨a, ha, hx⟩
  have hs (b : A) (hb : b ∈ r) : atom b ⊆ support atom r :=
    fun y hy ↦ mem_support.mpr ⟨b, hb, hy⟩
  have walk {b : A} (hab : Relation.ReflTransGen (Budget.Step adj r) a b) :
      atom b ⊆ connectedComponentIn (support atom r) x := by
    induction hab with
    | refl => exact (hc a ha).isPreconnected.subset_connectedComponentIn hx (hs a ha)
    | @tail b c _ hbc ih =>
        obtain ⟨y, hy⟩ := (hc b hbc.1).nonempty
        have hyc := ih hy
        have hu := (he b hbc.1 c hbc.2.1 hbc.2.2).subset_connectedComponentIn
          (Set.mem_union_left _ hy)
          (Set.union_subset (hs b hbc.1) (hs c hbc.2.1))
        intro z hz
        rw [connectedComponentIn_eq hyc]
        exact hu (Set.mem_union_right _ hz)
  have hEq : connectedComponentIn (support atom r) x = support atom r := by
    apply Set.Subset.antisymm (connectedComponentIn_subset _ _)
    rintro y hy
    obtain ⟨b, hb, hy⟩ := mem_support.mp hy
    exact walk (hr.2 a ha b hb) hy
  rw [← hEq]
  exact (isConnected_connectedComponentIn_iff).mpr hxs

namespace ComponentPartition
variable {S : Set X} {active : Finset A} {adj : A → A → Prop} {atom : A → Set X}
variable (P : ComponentPartition S active adj atom)

include P

theorem support_subset {r : Finset A} (hr : Budget.Region adj active r) :
    support atom r ⊆ S := P.cover ▸ support_mono atom hr.2.1

theorem region_connected {r : Finset A} (hr : Budget.Region adj active r) :
    IsConnected (support atom r) :=
  support_connected hr.1 (fun a ha ↦ P.connected a (hr.2.1 ha))
    (fun a ha b hb ↦ P.adjacent a (hr.2.1 ha) b (hr.2.1 hb))

theorem region_exists {x : X} (hx : x ∈ S) :
    ∃ r : Regions adj active, x ∈ support atom r.1 := by
  rw [← P.cover] at hx
  obtain ⟨a, ha, hx⟩ := mem_support.mp hx
  obtain ⟨r, hr, har⟩ := Budget.exists_region adj P.symmetric active ha
  exact ⟨⟨r, hr⟩, mem_support.mpr ⟨a, har, hx⟩⟩

theorem region_eq_of_inter {r s : Regions adj active} {x : X}
    (hr : x ∈ support atom r.1) (hs : x ∈ support atom s.1) : r = s := by
  obtain ⟨a, ha, hxa⟩ := mem_support.mp hr
  obtain ⟨b, hb, hxb⟩ := mem_support.mp hs
  have hab : a = b := by
    by_contra hn
    exact Set.disjoint_left.mp (P.disjoint a (r.2.2.1 ha) b (s.2.2.1 hb) hn) hxa hxb
  subst b
  exact Subtype.ext (Budget.regions_eq_of_inter r.2 s.2 ha hb)

/-- The complement of a region support is the union of the other relatively
open supports. This is the missing maximality input in a mere finite partition. -/
theorem region_clopen (r : Regions adj active) :
    IsClopen ((Subtype.val : S → X) ⁻¹' support atom r.1) := by
  have hcompl : ((Subtype.val : S → X) ⁻¹' support atom r.1)ᶜ =
      ⋃ s : {s : Regions adj active // s ≠ r},
        (Subtype.val : S → X) ⁻¹' support atom s.1.1 := by
    ext x
    constructor
    · intro hx
      obtain ⟨s, hs⟩ := P.region_exists x.2
      have hsr : s ≠ r := by rintro rfl; exact hx hs
      exact Set.mem_iUnion.mpr ⟨⟨s, hsr⟩, hs⟩
    · intro hx
      obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hx
      intro hr
      exact s.2 (P.region_eq_of_inter hs hr)
  exact ⟨isOpen_compl_iff.mp (hcompl ▸ isOpen_iUnion
    (fun s ↦ P.open_support s.1.1 s.1.2)), P.open_support r.1 r.2⟩

/-- Literal equality with a maximal connected subset, in the ambient space. -/
theorem component_eq (r : Regions adj active) {x : X}
    (hx : x ∈ support atom r.1) : connectedComponentIn S x = support atom r.1 := by
  have hxs := P.support_subset r.2 hx
  have hsub := connectedComponentIn_subset S x
  have hpre : IsPreconnected ((Subtype.val : S → X) ⁻¹' connectedComponentIn S x) := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [Set.image_preimage_eq_of_subset (by simpa only [Subtype.range_val] using hsub)]
    exact isPreconnected_connectedComponentIn
  have hle := hpre.subset_isClopen (P.region_clopen r)
    ⟨⟨x, hxs⟩, mem_connectedComponentIn hxs, hx⟩
  apply Set.Subset.antisymm
  · intro y hy
    exact hle (show (⟨y, hsub hy⟩ : S) ∈
      (Subtype.val : S → X) ⁻¹' connectedComponentIn S x from hy)
  · exact (P.region_connected r.2).isPreconnected.subset_connectedComponentIn
      hx (P.support_subset r.2)

theorem maximal (r : Regions adj active) {T : Set X}
    (hT : IsPreconnected T) (hTS : T ⊆ S)
    (hinter : (T ∩ support atom r.1).Nonempty) : T ⊆ support atom r.1 := by
  obtain ⟨x, hxT, hxr⟩ := hinter
  rw [← P.component_eq r hxr]
  exact hT.subset_connectedComponentIn hxT hTS

def dictionary : Regions adj active ≃ Components S :=
  Equiv.ofBijective (fun r ↦ ⟨support atom r.1, by
    obtain ⟨x, hx⟩ := (P.region_connected r.2).nonempty
    exact ⟨x, P.support_subset r.2 hx, P.component_eq r hx⟩⟩)
    ⟨by
      intro r s h
      obtain ⟨x, hx⟩ := (P.region_connected r.2).nonempty
      have he : support atom r.1 = support atom s.1 := congrArg Subtype.val h
      exact P.region_eq_of_inter hx (he ▸ hx), by
      rintro ⟨C, x, hx, hC⟩
      obtain ⟨r, hr⟩ := P.region_exists hx
      exact ⟨r, Subtype.ext ((P.component_eq r hr).symm.trans hC)⟩⟩

@[simp] theorem dictionary_support (r : Regions adj active) :
    (P.dictionary r).1 = support atom r.1 := rfl

/-- Transport all hypotheses through a homeomorphism, including relative
openness on the source subspace. -/
def preimage {Y : Type*} [TopologicalSpace Y] (h : Y ≃ₜ X) :
    ComponentPartition (h ⁻¹' S) active adj (fun a ↦ h ⁻¹' atom a) where
  symmetric := P.symmetric
  cover := by simpa only [support, ← Set.preimage_iUnion₂] using congrArg (h ⁻¹' ·) P.cover
  disjoint := fun a ha b hb hn ↦ (P.disjoint a ha b hb hn).preimage h
  connected := fun a ha ↦ h.isConnected_preimage.mpr (P.connected a ha)
  adjacent := fun a ha b hb hab ↦ by
    rw [← Set.preimage_union]
    exact h.isPreconnected_preimage.mpr (P.adjacent a ha b hb hab)
  open_support := by
    intro r hr
    let f : (h ⁻¹' S) → S := fun x ↦ ⟨h x.1, x.2⟩
    have hf : Continuous f := (h.continuous.comp continuous_subtype_val).subtype_mk _
    have ho := (P.open_support r hr).preimage hf
    simpa only [support, ← Set.preimage_iUnion₂, Set.preimage_preimage,
      Function.comp_def, f] using ho

end ComponentPartition

/-- A useful adjacency criterion: the actual union contains a limit point
of one connected atom lying in the other. Intersecting closures alone is
deliberately not used. -/
theorem connected_union_of_mem_closure {U V : Set X}
    (hU : IsConnected U) (hV : IsConnected V)
    (h : (U ∩ closure V).Nonempty) : IsConnected (U ∪ V) := by
  obtain ⟨x, hxU, hxV⟩ := h
  have hVi : IsConnected (insert x V) := hV.subset_closure
    (Set.subset_insert _ _) (Set.insert_subset hxV subset_closure)
  have hc := hU.union ⟨x, hxU, Set.mem_insert _ _⟩ hVi
  have he : U ∪ insert x V = U ∪ V := by
    ext y
    simp only [Set.mem_union, Set.mem_insert_iff]
    constructor
    · rintro (hy | rfl | hy)
      · exact Or.inl hy
      · exact Or.inl hxU
      · exact Or.inr hy
    · rintro (hy | hy)
      · exact Or.inl hy
      · exact Or.inr (Or.inr hy)
  rwa [he] at hc

end Topo.FinitePartition
