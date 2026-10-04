import Topo.FiniteSurgeryChainContiguity
import Topo.IndependentDeletion

/-! The analytic and termination part of a finite simplicial surgery argument.
The descending geometric replacement is deliberately not asserted here. -/

noncomputable section
open Topology Convexity

namespace Topo.Complex.FiniteSurgeryChain
universe u v
variable {V : Type u} {W : Type v} {K : Complex V} {L : Complex W}
local instance finiteSurgeryChainFiniteSurgeryDecidableEqV : DecidableEq V := Classical.decEq V
local instance finiteSurgeryChainFiniteSurgeryDecidableEqW : DecidableEq W := Classical.decEq W

namespace VertexMap

def ofInclusion {F A : Complex V} (h : F.faces ⊆ A.faces) : VertexMap F A where
  toFun := id
  map_face s hs := by simpa using h hs

@[simp] theorem continuousMap_ofInclusion {F A : Complex V} (h : F.faces ⊆ A.faces) :
    (ofInclusion h).continuousMap =
      (⟨inclusion h, continuous_inclusion h⟩ : C(F.Realization, A.Realization)) := by
  ext x
  exact Subtype.ext (StdSimplex.map_id x.1)

def constant (a : W) (ha : {a} ∈ L.faces) : VertexMap K L where
  toFun _ := a
  map_face s _hs := L.downward (by
    rintro y hy
    obtain ⟨w, _hw, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_singleton_self a) ha

@[simp] theorem continuousMap_constant (a : W) (ha : {a} ∈ L.faces) :
    (constant (K := K) a ha).continuousMap =
      ContinuousMap.const K.Realization (L.vertex a ha) := by
  ext x
  exact Subtype.ext (StdSimplex.map_const x.1 a)

/-- The terminal image is contained in the closed star of the chosen arc. -/
def InStar (f : VertexMap K L) (a : W) : Prop :=
  ∀ s ∈ K.faces, insert a (s.image f.toFun) ∈ L.faces

theorem InStar.nullhomotopic {f : VertexMap K L} {a : W} (h : f.InStar a) :
    f.continuousMap.Nullhomotopic := by
  have ha : {a} ∈ L.faces := by simpa using h ∅ K.empty_mem
  have hc : f.Contiguous (constant a ha) := by
    intro s hs
    apply L.downward _ (h s hs)
    apply Finset.union_subset (Finset.subset_insert _ _)
    rintro y hy
    obtain ⟨w, _hw, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_insert_self _ _
  exact ⟨L.vertex a ha, by simpa using hc.homotopic⟩

/-- A finite string of contiguous maps can be concatenated in the weak topology. -/
theorem homotopic_of_chain {f g : VertexMap K L}
    (h : Relation.ReflTransGen Contiguous f g) :
    f.continuousMap.Homotopic g.continuousMap := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.trans hstep.homotopic

theorem nullhomotopic_of_chain_to_star {f g : VertexMap K L} {a : W}
    (h : Relation.ReflTransGen Contiguous f g) (hg : g.InStar a) :
    f.continuousMap.Nullhomotopic := by
  obtain ⟨y, hy⟩ := hg.nullhomotopic
  exact ⟨y, (homotopic_of_chain h).trans hy⟩

/-- Only the image of one source vertex changes. The hypothesis concerns all
source faces containing that vertex, including singleton faces. -/
def replace (f : VertexMap K L) (v : V) (b : W)
    (h : ∀ s ∈ K.faces, v ∈ s → insert b (s.image f.toFun) ∈ L.faces) :
    VertexMap K L where
  toFun w := if w = v then b else f.toFun w
  map_face s hs := by
    by_cases hv : v ∈ s
    · apply L.downward _ (h s hs hv)
      rintro y hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      by_cases hwv : w = v <;> simp [hwv, Finset.mem_image.mpr ⟨w, hw, rfl⟩]
    · have he : s.image (fun w ↦ if w = v then b else f.toFun w) = s.image f.toFun :=
        Finset.image_congr (fun w hw ↦ by
          have hwv : w ≠ v := fun he ↦ hv (he ▸ hw)
          simp [hwv])
      rw [he]
      exact f.map_face s hs

theorem contiguous_replace (f : VertexMap K L) (v : V) (b : W)
    (h : ∀ s ∈ K.faces, v ∈ s → insert b (s.image f.toFun) ∈ L.faces) :
    f.Contiguous (f.replace v b h) := by
  intro s hs
  by_cases hv : v ∈ s
  · apply L.downward _ (h s hs hv)
    apply Finset.union_subset (Finset.subset_insert _ _)
    rintro y hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    change (if w = v then b else f.toFun w) ∈ insert b (s.image f.toFun)
    by_cases hwv : w = v <;> simp [hwv, Finset.mem_image.mpr ⟨w, hw, rfl⟩]
  · have he : s.image (f.replace v b h).toFun = s.image f.toFun :=
      Finset.image_congr (fun w hw ↦ by
        have hwv : w ≠ v := fun he ↦ hv (he ▸ hw)
        simp [replace, hwv])
    simpa [he] using f.map_face s hs

/-- Sum over source labels: repeated target vertices retain separate terms. -/
def complexity (U : Finset V) (r : W → ℕ) (f : VertexMap K L) : ℕ :=
  ∑ v ∈ U, r (f.toFun v)

theorem complexity_replace_lt (U : Finset V) (r : W → ℕ)
    (f : VertexMap K L) (v : V) (b : W)
    (h : ∀ s ∈ K.faces, v ∈ s → insert b (s.image f.toFun) ∈ L.faces)
    (hv : v ∈ U) (hlt : r b < r (f.toFun v)) :
    complexity U r (f.replace v b h) < complexity U r f := by
  apply Finset.sum_lt_sum
  · intro w _hw
    change r (if w = v then b else f.toFun w) ≤ r (f.toFun w)
    by_cases hwv : w = v
    · simpa [hwv] using hlt.le
    · simp [hwv]
  · exact ⟨v, hv, by simpa [replace] using hlt⟩

/-- Natural-valued descent supplies a finite chain, rather than an infinite
concatenation whose continuity at a limit would need another proof. -/
theorem exists_chain_to_star (a : W) (rank : VertexMap K L → ℕ)
    (step : ∀ f : VertexMap K L, ¬ f.InStar a →
      ∃ g : VertexMap K L, f.Contiguous g ∧ rank g < rank f)
    (f : VertexMap K L) :
    ∃ g : VertexMap K L, Relation.ReflTransGen Contiguous f g ∧ g.InStar a := by
  have solve : ∀ n : ℕ, ∀ f : VertexMap K L, rank f = n →
      ∃ g : VertexMap K L, Relation.ReflTransGen Contiguous f g ∧ g.InStar a := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro f hf
      by_cases hdone : f.InStar a
      · exact ⟨f, .refl, hdone⟩
      obtain ⟨f', hh, hlt⟩ := step f hdone
      obtain ⟨g, hg, hstar⟩ := ih (rank f') (by simpa only [hf] using hlt) f' rfl
      exact ⟨g, hg.head hh, hstar⟩
  exact solve (rank f) f rfl

theorem nullhomotopic_of_descent (a : W) (rank : VertexMap K L → ℕ)
    (step : ∀ f : VertexMap K L, ¬ f.InStar a →
      ∃ g : VertexMap K L, f.Contiguous g ∧ rank g < rank f)
    (f : VertexMap K L) : f.continuousMap.Nullhomotopic := by
  obtain ⟨g, hg, hs⟩ := exists_chain_to_star a rank step f
  exact nullhomotopic_of_chain_to_star hg hs

end VertexMap

/-- The star characterization keeps this checkpoint on the existing complex
and realization definitions. -/
theorem mem_closedStar_iff {A : Complex V} (a : V) (ha : {a} ∈ A.faces)
    (s : Finset V) : s ∈ (A.closedStar a ha).faces ↔ insert a s ∈ A.faces := by
  have he : insert a (s.erase a) = insert a s := by ext v; simp
  change a ∉ s.erase a ∧ insert a (s.erase a) ∈ A.faces ↔ _
  simp [he]

theorem closedStar_contractible {A : Complex V} (a : V) (ha : {a} ∈ A.faces) :
    ContractibleSpace (A.closedStar a ha).Realization :=
  (A.closedStar a ha).contractible_of_coneVertex ((A.link a ha).coneAt_isConeVertex a)

end Topo.Complex.FiniteSurgeryChain
