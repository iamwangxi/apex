import Topo.BlockGluing
import Topo.ComplexExt
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Bad faces, their filtration, and attaching blocks

The bad family is arbitrary. All witnesses for a bad vertex lie entirely in the
bad-vertex set. This is the only fact needed for the splitting and block cover.
Indices for links carry the hypothesis that the indexing face is entirely bad.
-/

noncomputable section
open Classical

namespace Topo

universe u
variable {V : Type u}

/-- An arbitrary family of bad finite faces in an ambient complex. -/
structure BadFiltration (A : Complex V) where
  bad : Set (Finset V)

-- Integration note: `Complex.ext_faces` now lives in `Topo.ComplexExt`.

namespace BadFiltration
variable {A : Complex V} (F : BadFiltration A)

/-- Vertices in a bad face contained in the current finite set. -/
def bv (s : Finset V) : Finset V :=
  s.filter fun v ↦ ∃ b ∈ F.bad, b ⊆ s ∧ v ∈ b

@[simp] theorem mem_bv {s : Finset V} {v : V} :
    v ∈ F.bv s ↔ v ∈ s ∧ ∃ b ∈ F.bad, b ⊆ s ∧ v ∈ b := by
  simp [bv]

theorem bv_subset (s : Finset V) : F.bv s ⊆ s := Finset.filter_subset _ _

theorem bv_mono {s t : Finset V} (hst : s ⊆ t) : F.bv s ⊆ F.bv t := by
  intro v hv
  obtain ⟨hvs, b, hb, hbs, hvb⟩ := F.mem_bv.mp hv
  exact F.mem_bv.mpr ⟨hst hvs, b, hb, hbs.trans hst, hvb⟩

@[simp] theorem bv_empty : F.bv ∅ = ∅ := Finset.subset_empty.mp (F.bv_subset ∅)

/-- Every witness is entirely bad, even for bad faces of arbitrary size. -/
theorem witness_subset_bv {b s : Finset V} (hb : b ∈ F.bad) (hbs : b ⊆ s) :
    b ⊆ F.bv s := by
  intro v hv
  exact F.mem_bv.mpr ⟨hbs hv, b, hb, hbs, hv⟩

@[simp] theorem bv_idempotent (s : Finset V) : F.bv (F.bv s) = F.bv s := by
  apply Finset.Subset.antisymm (F.bv_subset _)
  intro v hv
  obtain ⟨_, b, hb, hbs, hvb⟩ := F.mem_bv.mp hv
  exact F.mem_bv.mpr ⟨hv, b, hb, F.witness_subset_bv hb hbs, hvb⟩

/-- The natural-number part of Definition 8.4; the void stage `-1` is unnecessary. -/
def stage (p : ℕ) : Complex V where
  faces := {s | s ∈ A.faces ∧ (F.bv s).card ≤ p}
  empty_mem := by simp [A.empty_mem]
  downward hst ht := ⟨A.downward hst ht.1,
    (Finset.card_le_card (F.bv_mono hst)).trans ht.2⟩

@[simp] theorem mem_stage (p : ℕ) (s : Finset V) :
    s ∈ (F.stage p).faces ↔ s ∈ A.faces ∧ (F.bv s).card ≤ p := Iff.rfl

theorem stage_subset (p : ℕ) : (F.stage p).faces ⊆ A.faces := fun _ h ↦ h.1

theorem stage_mono {p q : ℕ} (hpq : p ≤ q) :
    (F.stage p).faces ⊆ (F.stage q).faces := fun _ h ↦ ⟨h.1, h.2.trans hpq⟩

/-- `S_p`, including `S_0 = {∅}`. -/
def stratum (p : ℕ) : Set (Finset V) :=
  {s | s ∈ A.faces ∧ s.card = p ∧ F.bv s = s}

/-- Faces indexing the good links. -/
abbrev GoodFace := {s : Finset V // s ∈ A.faces ∧ F.bv s = s}

/-- The ordinary abstract link, as a face predicate. -/
def linkFaces (s : Finset V) : Set (Finset V) :=
  {t | Disjoint t s ∧ s ∪ t ∈ A.faces}

/-- `L_S`: the link faces which create no additional bad vertices. -/
def goodLink (S : F.GoodFace) : Complex V where
  faces := {t | t ∈ linkFaces (A := A) S.1 ∧ F.bv (S.1 ∪ t) = S.1}
  empty_mem := by simpa [linkFaces] using S.2
  downward := by
    intro t r htr hr
    refine ⟨⟨Finset.disjoint_of_subset_left htr hr.1.1,
      A.downward (Finset.union_subset_union (Finset.Subset.refl _) htr) hr.1.2⟩, ?_⟩
    apply Finset.Subset.antisymm
    · simpa [hr.2] using F.bv_mono (Finset.union_subset_union (Finset.Subset.refl S.1) htr)
    · simpa [S.2.2] using F.bv_mono (Finset.subset_union_left : S.1 ⊆ S.1 ∪ t)

@[simp] theorem mem_goodLink (S : F.GoodFace) (t : Finset V) :
    t ∈ (F.goodLink S).faces ↔
      Disjoint t S.1 ∧ S.1 ∪ t ∈ A.faces ∧ F.bv (S.1 ∪ t) = S.1 := by
  simp [goodLink, linkFaces, and_assoc]

/-- `Δ(S) * L_S`, represented canonically by the part outside `S`. -/
def block (S : F.GoodFace) : Complex V where
  faces := {s | s \ S.1 ∈ (F.goodLink S).faces}
  empty_mem := by simpa using (F.goodLink S).empty_mem
  downward hst ht := (F.goodLink S).downward (Finset.sdiff_subset_sdiff hst (Finset.Subset.refl _)) ht

@[simp] theorem mem_block (S : F.GoodFace) (s : Finset V) :
    s ∈ (F.block S).faces ↔ s \ S.1 ∈ (F.goodLink S).faces := Iff.rfl

/-- Positive strata, indexed so that this layer retracts `Y_(p+1)` to `Y_p`. -/
abbrev LayerFace (p : ℕ) := {S : F.GoodFace // S.1.card = p + 1}

theorem layer_nonempty {p : ℕ} (S : F.LayerFace p) : S.1.1.Nonempty := by
  apply Finset.card_pos.mp
  rw [S.2]
  omega

/-- `∂Δ(S) * L_S`. Missing at least one vertex of the positive indexing face. -/
def boundary {p : ℕ} (S : F.LayerFace p) : Complex V where
  faces := {s | s ∈ (F.block S.1).faces ∧ ¬ S.1.1 ⊆ s}
  empty_mem := ⟨(F.block S.1).empty_mem, by
    simpa using (F.layer_nonempty S).ne_empty⟩
  downward hst ht := ⟨(F.block S.1).downward hst ht.1, fun h ↦ ht.2 (h.trans hst)⟩

@[simp] theorem mem_boundary {p : ℕ} (S : F.LayerFace p) (s : Finset V) :
    s ∈ (F.boundary S).faces ↔ s ∈ (F.block S.1).faces ∧ ¬ S.1.1 ⊆ s := Iff.rfl

theorem boundary_subset {p : ℕ} (S : F.LayerFace p) :
    (F.boundary S).faces ⊆ (F.block S.1).faces := fun _ h ↦ h.1

theorem subset_union_sdiff (s t : Finset V) : s ⊆ t ∪ (s \ t) := by
  intro v hv
  by_cases ht : v ∈ t <;> simp [ht, hv]

theorem block_subset (S : F.GoodFace) : (F.block S).faces ⊆ A.faces := by
  intro s hs
  exact A.downward (subset_union_sdiff s S.1) ((F.mem_goodLink _ _).mp hs).2.1

theorem block_bv_subset (S : F.GoodFace) {s : Finset V}
    (hs : s ∈ (F.block S).faces) : F.bv s ⊆ S.1 := by
  have h := F.bv_mono (subset_union_sdiff s S.1)
  rw [((F.mem_goodLink _ _).mp hs).2.2] at h
  exact h

theorem block_bv_eq (S : F.GoodFace) {s : Finset V}
    (hs : s ∈ (F.block S).faces) (hSs : S.1 ⊆ s) : F.bv s = S.1 := by
  apply Finset.Subset.antisymm (F.block_bv_subset S hs)
  simpa [S.2.2] using F.bv_mono hSs

/-- The abstract join characterization, with disjoint vertex sets. -/
theorem mem_block_iff_join (S : F.GoodFace) (s : Finset V) :
    s ∈ (F.block S).faces ↔
      ∃ r t, r ⊆ S.1 ∧ t ∈ (F.goodLink S).faces ∧ s = r ∪ t := by
  constructor
  · intro hs
    exact ⟨s ∩ S.1, s \ S.1, Finset.inter_subset_right, hs,
      by ext v; simp; tauto⟩
  · rintro ⟨r, t, hr, ht, rfl⟩
    have hd := ((F.mem_goodLink S t).mp ht).1
    have he : (r ∪ t) \ S.1 = t := by
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hv | hv, hn⟩
        · exact False.elim (hn (hr hv))
        · exact hv
      · intro hv
        exact ⟨Or.inr hv, fun hn ↦ Finset.disjoint_left.mp hd hv hn⟩
    simpa [mem_block, he] using ht

/-- Lemma 8.6: the canonical splitting, valid even when there are zero bad vertices. -/
theorem splitting {s : Finset V} (hs : s ∈ A.faces) :
    ∃ S : F.GoodFace, S.1 = F.bv s ∧
      s \ S.1 ∈ (F.goodLink S).faces ∧ s = S.1 ∪ (s \ S.1) := by
  let S : F.GoodFace := ⟨F.bv s, A.downward (F.bv_subset s) hs, F.bv_idempotent s⟩
  refine ⟨S, rfl, ?_, ?_⟩
  · rw [F.mem_goodLink]
    have he : S.1 ∪ (s \ S.1) = s := Finset.union_sdiff_of_subset (F.bv_subset s)
    exact ⟨Finset.sdiff_disjoint, by simpa [he] using hs, by simp [he, S]⟩
  · exact (Finset.union_sdiff_of_subset (F.bv_subset s)).symm

theorem splitting_unique {s : Finset V} (S : F.GoodFace) {t : Finset V}
    (ht : t ∈ (F.goodLink S).faces) (he : s = S.1 ∪ t) :
    S.1 = F.bv s ∧ t = s \ F.bv s := by
  have hb : F.bv s = S.1 := by rw [he]; exact ((F.mem_goodLink S t).mp ht).2.2
  refine ⟨hb.symm, ?_⟩
  rw [hb, he]
  exact (Finset.union_sdiff_cancel_left ((F.mem_goodLink S t).mp ht).1.symm).symm

/-- Removing a good vertex preserves every bad witness (Lemma 8.6(i)). -/
theorem bv_erase_of_notMem {s : Finset V} {v : V} (hv : v ∉ F.bv s) :
    F.bv (s.erase v) = F.bv s := by
  apply Finset.Subset.antisymm (F.bv_mono (Finset.erase_subset _ _))
  intro w hw
  obtain ⟨hws, b, hb, hbs, hwb⟩ := F.mem_bv.mp hw
  have hvb : v ∉ b := fun h ↦ hv (F.witness_subset_bv hb hbs h)
  have hbe : b ⊆ s.erase v := by
    intro z hz
    exact Finset.mem_erase.mpr ⟨fun h ↦ hvb (h ▸ hz), hbs hz⟩
  exact F.witness_subset_bv hb hbe hwb

/-- Removing a bad vertex decreases the bad-vertex count (Lemma 8.6(ii)). -/
theorem card_bv_erase_of_mem {s : Finset V} {v : V} (hv : v ∈ F.bv s) :
    (F.bv (s.erase v)).card ≤ (F.bv s).card - 1 := by
  have hsub : F.bv (s.erase v) ⊆ (F.bv s).erase v := by
    intro w hw
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (F.bv_subset _ hw)).1,
      F.bv_mono (Finset.erase_subset _ _) hw⟩
  simpa [Finset.card_erase_of_mem hv] using Finset.card_le_card hsub

theorem layer_block_subset {p : ℕ} (S : F.LayerFace p) :
    (F.block S.1).faces ⊆ (F.stage (p + 1)).faces := by
  intro s hs
  refine ⟨F.block_subset S.1 hs, ?_⟩
  simpa [S.2] using Finset.card_le_card (F.block_bv_subset S.1 hs)

/-- The exact attaching intersection. -/
theorem block_inter_stage {p : ℕ} (S : F.LayerFace p) :
    (F.block S.1).inter (F.stage p) = F.boundary S := by
  apply Topo.Complex.ext_faces
  ext s
  simp only [Complex.mem_inter, mem_boundary, mem_stage]
  constructor
  · rintro ⟨hb, ha, hc⟩
    refine ⟨hb, fun h ↦ ?_⟩
    rw [F.block_bv_eq S.1 hb h, S.2] at hc
    omega
  · rintro ⟨hb, hn⟩
    refine ⟨hb, F.block_subset S.1 hb, ?_⟩
    have hlt : F.bv s ⊂ S.1.1 := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨F.block_bv_subset S.1 hb, ?_⟩
      intro he
      exact hn (he ▸ F.bv_subset s)
    have hc := Finset.card_lt_card hlt
    rw [S.2] at hc
    omega

/-- The union identity and overlap identity in the exact format used by DeformationGluing. -/
theorem layerCover (p : ℕ) :
    Complex.BlockCover (F.stage (p + 1)) (F.stage p)
      (fun S : F.LayerFace p ↦ F.block S.1) where
  target_subset := F.stage_mono (Nat.le_succ p)
  block_subset := F.layer_block_subset
  cover := by
    intro s hs
    by_cases hc : (F.bv s).card ≤ p
    · exact Or.inl ⟨hs.1, hc⟩
    · have he : (F.bv s).card = p + 1 := by have := hs.2; omega
      obtain ⟨S, hS, ht, _⟩ := F.splitting hs.1
      exact Or.inr ⟨⟨S, by simpa [hS] using he⟩, ht⟩
  overlap := by
    intro S T hne s hs
    refine ⟨F.block_subset S.1 hs.1, ?_⟩
    by_contra hc
    have hSc : S.1.1 ⊆ s := by
      by_contra hn
      have h := F.block_inter_stage S
      have hm : s ∈ (F.boundary S).faces := ⟨hs.1, hn⟩
      rw [← h] at hm
      exact hc hm.2.2
    have hTc : T.1.1 ⊆ s := by
      by_contra hn
      have hm : s ∈ (F.boundary T).faces := ⟨hs.2, hn⟩
      rw [← F.block_inter_stage T] at hm
      exact hc hm.2.2
    apply hne
    apply Subtype.ext
    apply Subtype.ext
    exact (F.block_bv_eq S.1 hs.1 hSc).symm.trans (F.block_bv_eq T.1 hs.2 hTc)

theorem stage_eq_of_bound (N : ℕ) (hN : ∀ s ∈ A.faces, (F.bv s).card ≤ N) :
    F.stage N = A := by
  apply Topo.Complex.ext_faces
  ext s
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hN s h⟩⟩

end BadFiltration
end Topo
