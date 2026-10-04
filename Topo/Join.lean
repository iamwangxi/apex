import Topo.ConeAttachment
import Topo.FlagSuccessor
import Topo.DirectedUnion
import Mathlib.Data.Finset.Sum

/-! Simplicial joins on a disjoint sum; contractibility via finite cone attachments. -/
noncomputable section
open Topology Convexity
namespace Topo.Complex
universe u v
variable {V : Type u} {W : Type v}
local instance joinDecidableEqV : DecidableEq V := Classical.decEq V
local instance joinDecidableEqW : DecidableEq W := Classical.decEq W
local instance (priority := 10000) joinDecidableEqSum : DecidableEq (V ⊕ W) := Classical.decEq _

@[simp] theorem toLeft_empty : (∅ : Finset (V ⊕ W)).toLeft = ∅ := by ext x; simp
@[simp] theorem toRight_empty : (∅ : Finset (V ⊕ W)).toRight = ∅ := by ext x; simp

def join (X : Topo.Complex V) (Y : Topo.Complex W) : Topo.Complex (V ⊕ W) where
  faces := {s | s.toLeft ∈ X.faces ∧ s.toRight ∈ Y.faces}
  empty_mem := ⟨by simpa using X.empty_mem, by simpa using Y.empty_mem⟩
  downward hst ht := ⟨X.downward (Finset.toLeft_subset_toLeft hst) ht.1,
    Y.downward (Finset.toRight_subset_toRight hst) ht.2⟩

@[simp] theorem mem_join (X : Topo.Complex V) (Y : Topo.Complex W) (s) :
    s ∈ (X.join Y).faces ↔ s.toLeft ∈ X.faces ∧ s.toRight ∈ Y.faces := Iff.rfl

@[simp] theorem toLeft_erase_inr (s : Finset (V ⊕ W)) (a : W) :
    (s.erase (.inr a)).toLeft = s.toLeft := by ext x; simp

@[simp] theorem toRight_erase_inr (s : Finset (V ⊕ W)) (a : W) :
    (s.erase (.inr a)).toRight = s.toRight.erase a := by ext x; simp

@[simp] theorem image_inl_toLeft (s : Finset V) :
    (s.image (Sum.inl : V → V ⊕ W)).toLeft = s := by ext x; simp

@[simp] theorem image_inl_toRight (s : Finset V) :
    (s.image (Sum.inl : V → V ⊕ W)).toRight = ∅ := by ext x; simp

def leftDecode (a : V) : V ⊕ W → V := Sum.elim id (fun _ ↦ a)

theorem image_leftDecode (a : V) (s : Finset (V ⊕ W)) (hs : s.toRight = ∅) :
    s.image (leftDecode a) = s.toLeft := by
  ext x
  constructor
  · rintro hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    cases z with
    | inl v => simpa [leftDecode] using hz
    | inr w =>
      have : w ∈ s.toRight := Finset.mem_toRight.mpr hz
      simp [hs] at this
  · intro hx
    exact Finset.mem_image.mpr ⟨.inl x, Finset.mem_toLeft.mp hx, rfl⟩

def joinEmptyHomeomorph (X : Topo.Complex V) (Y : Topo.Complex W) (a : V) :
    (X.join (Y.full ∅)).Realization ≃ₜ X.Realization := by
  have hr (s : Finset (V ⊕ W)) (hs : s ∈ (X.join (Y.full ∅)).faces) :
      s.toRight = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun w hw ↦ hs.2.2 w hw
  let f : (X.join (Y.full ∅)).Realization → X.Realization :=
    mapRealization (leftDecode a) (fun s hs ↦ by rw [image_leftDecode a s (hr s hs)]; exact hs.1)
  let g : X.Realization → (X.join (Y.full ∅)).Realization :=
    mapRealization (Sum.inl : V → V ⊕ W) (fun s hs ↦ by
      change (s.image Sum.inl).toLeft ∈ X.faces ∧ _
      rw [image_inl_toLeft, image_inl_toRight]
      exact ⟨hs, Y.empty_mem, by simp⟩)
  refine { toEquiv := { toFun := f, invFun := g, left_inv := ?_, right_inv := ?_ }
           continuous_toFun := continuous_mapRealization _ _
           continuous_invFun := continuous_mapRealization _ _ }
  · intro x
    apply Subtype.ext
    change (x.1.map (leftDecode a)).map Sum.inl = x.1
    rw [StdSimplex.map_map]
    calc
      _ = x.1.map id := by
        apply StdSimplex.ext
        change Finsupp.mapDomain (fun z ↦ Sum.inl (leftDecode a z)) x.1.weights =
          Finsupp.mapDomain id x.1.weights
        exact Finsupp.mapDomain_congr (fun z hz ↦ by
          cases z with
          | inl v => rfl
          | inr w =>
            have : w ∈ x.1.weights.support.toRight := Finset.mem_toRight.mpr hz
            simp [hr _ x.2] at this)
      _ = x.1 := StdSimplex.map_id x.1
  · intro x
    apply Subtype.ext
    change (x.1.map Sum.inl).map (leftDecode a) = x.1
    rw [StdSimplex.map_map]
    exact StdSimplex.map_id x.1

theorem join_full_mono (X : Topo.Complex V) (Y : Topo.Complex W)
    {S T : Finset W} (hST : S ⊆ T) :
    (X.join (Y.full (S : Set W))).faces ⊆ (X.join (Y.full (T : Set W))).faces :=
  fun _ h ↦ ⟨h.1, h.2.1, fun w hw ↦ hST (h.2.2 w hw)⟩

theorem join_full_insert_of_unused (X : Topo.Complex V) (Y : Topo.Complex W)
    (S : Finset W) (a : W) (ha : {a} ∉ Y.faces) :
    X.join (Y.full ((insert a S : Finset W) : Set W)) = X.join (Y.full (S : Set W)) := by
  apply ext_faces
  ext s
  constructor
  · rintro ⟨hl, hy, hS⟩
    refine ⟨hl, hy, fun w hw ↦ ?_⟩
    rcases Finset.mem_insert.mp (hS w hw) with rfl | hm
    · exact (ha (Y.downward (Finset.singleton_subset_iff.mpr hw) hy)).elim
    · exact hm
  · exact fun hs ↦ join_full_mono X Y (Finset.subset_insert a S) hs

theorem join_full_insert_eq_attach (X : Topo.Complex V) (Y : Topo.Complex W)
    (S : Finset W) (a : W) (_haS : a ∉ S) (ha : {a} ∈ Y.faces) :
    X.join (Y.full ((insert a S : Finset W) : Set W)) =
      (X.join (Y.full (S : Set W))).attachCone
        (X.join ((Y.link a ha).full (S : Set W))) (.inr a) := by
  apply ext_faces
  ext s
  constructor
  · rintro ⟨hl, hy, hS⟩
    by_cases has : a ∈ s.toRight
    · right
      change (s.erase (.inr a)).toLeft ∈ X.faces ∧
        (s.erase (.inr a)).toRight ∈ ((Y.link a ha).full (S : Set W)).faces
      simp only [toLeft_erase_inr, toRight_erase_inr]
      refine ⟨hl, ⟨Finset.notMem_erase _ _, by simpa [Finset.insert_erase has] using hy⟩, ?_⟩
      intro w hw
      exact (Finset.mem_insert.mp (hS w (Finset.mem_erase.mp hw).2)).resolve_left
        (Finset.mem_erase.mp hw).1
    · left
      refine ⟨hl, hy, fun w hw ↦ ?_⟩
      exact (Finset.mem_insert.mp (hS w hw)).resolve_left (fun he ↦ has (he ▸ hw))
  · intro hs
    rcases hs with ⟨hl, hy, hS⟩ | hs
    · exact ⟨hl, hy, fun w hw ↦ Finset.mem_insert_of_mem (hS w hw)⟩
    · change (s.erase (.inr a)).toLeft ∈ X.faces ∧
        (s.erase (.inr a)).toRight ∈ ((Y.link a ha).full (S : Set W)).faces at hs
      simp only [toLeft_erase_inr, toRight_erase_inr] at hs
      refine ⟨hs.1, Y.downward ?_ hs.2.1.2, ?_⟩
      · intro w hw
        by_cases hwa : w = a <;> simp_all
      · intro w hw
        by_cases hwa : w = a
        · simp [hwa]
        · exact Finset.mem_insert_of_mem (hs.2.2 w (Finset.mem_erase.mpr ⟨hwa, hw⟩))

/-- Finite right vertex sets: induction attaches the cone on a smaller join. -/
theorem contractible_join_full_finset (X : Topo.Complex V)
    [ContractibleSpace X.Realization] (S : Finset W) (Y : Topo.Complex W) :
    ContractibleSpace (X.join (Y.full (S : Set W))).Realization := by
  induction S using Finset.induction_on generalizing Y with
  | empty =>
    obtain ⟨x⟩ := (inferInstance : Nonempty X.Realization)
    obtain ⟨a, _⟩ := x.1.support_weights_nonempty
    rw [Finset.coe_empty]
    exact (X.joinEmptyHomeomorph Y a).contractibleSpace
  | @insert a S haS ih =>
    by_cases ha : {a} ∈ Y.faces
    · rw [join_full_insert_eq_attach X Y S a haS ha]
      let : ContractibleSpace (X.join (Y.full (S : Set W))).Realization := ih Y
      let : ContractibleSpace (X.join ((Y.link a ha).full (S : Set W))).Realization :=
        ih (Y.link a ha)
      apply contractible_attachCone
      · intro s hs
        exact ⟨hs.1, Y.downward (Finset.subset_insert a s.toRight) hs.2.1.2, hs.2.2⟩
      · intro hs
        exact haS (hs.2.2 a (by simp))
    · rw [join_full_insert_of_unused X Y S a ha]
      exact ih Y

/-- A contractible factor makes the simplicial join contractible, even for empty
or infinitely many vertices on the other side. Uses FiniteContraction, without Whitehead. -/
theorem contractible_join (X : Topo.Complex V) (Y : Topo.Complex W)
    [ContractibleSpace X.Realization] : ContractibleSpace (X.join Y).Realization := by
  apply contractible_of_directed_union (X.join Y)
    (fun S : Finset W ↦ X.join (Y.full (S : Set W)))
  · intro S T
    exact ⟨S ∪ T, join_full_mono X Y Finset.subset_union_left,
      join_full_mono X Y Finset.subset_union_right⟩
  · intro s
    exact ⟨fun h ↦ ⟨s.toRight, h.1, h.2, fun _ hw ↦ hw⟩,
      fun ⟨_, hl, hy, _⟩ ↦ ⟨hl, hy⟩⟩
  · exact fun S ↦ contractible_join_full_finset X S Y

end Topo.Complex
