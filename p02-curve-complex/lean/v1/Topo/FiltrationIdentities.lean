import Topo.BadFiltration

/-! # Set-level identities and the small-stratum boundary conventions -/

noncomputable section
open Classical

namespace Topo.BadFiltration
universe u
variable {V : Type u} {A : Complex V} (F : BadFiltration A)

/-- The set-valued definition also covers the paper's void stage `Y_(-1)`. -/
def stageFacesInt (p : ℤ) : Set (Finset V) :=
  {s | s ∈ A.faces ∧ ((F.bv s).card : ℤ) ≤ p}

theorem stageFacesInt_nat (p : ℕ) : F.stageFacesInt p = (F.stage p).faces := by
  ext s
  simp [stageFacesInt, mem_stage]

theorem stageFacesInt_neg_one : F.stageFacesInt (-1) = ∅ := by
  ext s
  simp [stageFacesInt]
  omega

/-- The raw definition of `L_S`, even when `S` is not an entirely bad face. -/
def goodLinkFaces (S : Finset V) : Set (Finset V) :=
  {t | t ∈ linkFaces (A := A) S ∧ F.bv (S ∪ t) = S}

theorem goodLink_faces (S : F.GoodFace) : (F.goodLink S).faces = F.goodLinkFaces S.1 := rfl

theorem empty_mem_goodLinkFaces (S : Finset V) :
    ∅ ∈ F.goodLinkFaces S ↔ S ∈ A.faces ∧ F.bv S = S := by
  simp [goodLinkFaces, linkFaces]

theorem mem_stage_zero (s : Finset V) :
    s ∈ (F.stage 0).faces ↔ s ∈ A.faces ∧ F.bv s = ∅ := by
  simp [mem_stage]

theorem stratum_zero : F.stratum 0 = {∅} := by
  ext s
  change (s ∈ A.faces ∧ s.card = 0 ∧ F.bv s = s) ↔ s = ∅
  constructor
  · intro h
    exact Finset.card_eq_zero.mp h.2.1
  · rintro rfl
    exact ⟨A.empty_mem, rfl, F.bv_empty⟩

def emptyGoodFace : F.GoodFace := ⟨∅, A.empty_mem, F.bv_empty⟩

theorem goodLink_empty : F.goodLink F.emptyGoodFace = F.stage 0 := by
  apply Complex.ext_faces
  ext s
  simp [mem_goodLink, emptyGoodFace, mem_stage_zero]

/-- The ordinary link as a complex; `S` is required to be an ambient face. -/
def link (S : A.Face) : Complex V where
  faces := linkFaces (A := A) S.1
  empty_mem := by simpa [linkFaces] using S.2
  downward hst ht := ⟨Finset.disjoint_of_subset_left hst ht.1,
    A.downward (Finset.union_subset_union (Finset.Subset.refl _) hst) ht.2⟩

theorem goodLink_subset_link (S : F.GoodFace) :
    (F.goodLink S).faces ⊆ (link ⟨S.1, S.2.1⟩).faces := fun _ h ↦ h.1

theorem layer_mem_stratum {p : ℕ} (S : F.LayerFace p) : S.1.1 ∈ F.stratum (p + 1) :=
  ⟨S.1.2.1, S.2, S.1.2.2⟩

/-- Lemma 8.6 with its original cardinal parameter and the disjoint-union data. -/
theorem splitting_stratum {p : ℕ} {s : Finset V} (hs : s ∈ A.faces)
    (hp : (F.bv s).card = p) :
    ∃ (S : F.GoodFace) (t : Finset V), S.1 ∈ F.stratum p ∧
      t ∈ (F.goodLink S).faces ∧ Disjoint S.1 t ∧ s = S.1 ∪ t ∧
      S.1 = F.bv s ∧ t = s \ F.bv s := by
  obtain ⟨S, hS, ht, he⟩ := F.splitting hs
  exact ⟨S, s \ S.1, ⟨S.2.1, hS ▸ hp, S.2.2⟩, ht,
    ((F.mem_goodLink S _).mp ht).1.symm, he, hS, by rw [hS]⟩

/-- The boundary is exactly the join with proper subfaces of `S`. -/
theorem mem_boundary_iff_join {p : ℕ} (S : F.LayerFace p) (s : Finset V) :
    s ∈ (F.boundary S).faces ↔
      ∃ r t, r ⊂ S.1.1 ∧ t ∈ (F.goodLink S.1).faces ∧ s = r ∪ t := by
  constructor
  · rintro ⟨hb, hn⟩
    refine ⟨s ∩ S.1.1, s \ S.1.1, ?_, hb, ?_⟩
    · refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, ?_⟩
      intro he
      exact hn (he ▸ Finset.inter_subset_left)
    · ext v
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
  · rintro ⟨r, t, hr, ht, rfl⟩
    refine ⟨(F.mem_block_iff_join S.1 _).mpr ⟨r, t, hr.subset, ht, rfl⟩, ?_⟩
    intro hS
    have hSr : S.1.1 ⊆ r := by
      intro v hv
      rcases Finset.mem_union.mp (hS hv) with hvr | hvt
      · exact hvr
      · exact False.elim (Finset.disjoint_left.mp ((F.mem_goodLink S.1 t).mp ht).1 hvt hv)
    exact hr.ne (Finset.Subset.antisymm hr.subset hSr)

/-- For a one-vertex bad face, the attaching boundary is the good link itself. -/
theorem boundary_one (S : F.LayerFace 0) : F.boundary S = F.goodLink S.1 := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp S.2
  apply Complex.ext_faces
  ext s
  constructor
  · rintro ⟨hb, hn⟩
    have hvs : v ∉ s := by simpa [hv] using hn
    have he : s \ S.1.1 = s := by simp [hv, hvs]
    change s \ S.1.1 ∈ (F.goodLink S.1).faces at hb
    simpa only [he] using hb
  · intro hs
    have hd := ((F.mem_goodLink S.1 s).mp hs).1
    have hvs : v ∉ s := by
      intro h
      exact Finset.disjoint_left.mp hd h (by simp [hv])
    have he : s \ S.1.1 = s := by simp [hv, hvs]
    exact ⟨by simpa only [mem_block, he] using hs, by simpa [hv] using hvs⟩

/-- The exact union of the fixed stage and all blocks in the next stratum. -/
theorem stage_faces_eq_union (p : ℕ) :
    (F.stage (p + 1)).faces = (F.stage p).faces ∪
      ⋃ S : F.LayerFace p, (F.block S.1).faces := by
  ext s
  constructor
  · intro hs
    rcases (F.layerCover p).cover s hs with h | ⟨S, hS⟩
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion.mpr ⟨S, hS⟩)
  · rintro (hs | hs)
    · exact (F.layerCover p).target_subset hs
    · obtain ⟨S, hS⟩ := Set.mem_iUnion.mp hs
      exact (F.layerCover p).block_subset S hS

theorem distinct_blocks_overlap {p : ℕ} (S T : F.LayerFace p) (hne : S ≠ T) :
    ((F.block S.1).inter (F.block T.1)).faces ⊆ (F.stage p).faces :=
  (F.layerCover p).overlap S T hne

/-- Outside the preceding stage the block index is uniquely determined. -/
theorem unique_block {p : ℕ} {s : Finset V} (hs : s ∈ (F.stage (p + 1)).faces)
    (hn : s ∉ (F.stage p).faces) : ∃! S : F.LayerFace p, s ∈ (F.block S.1).faces := by
  obtain ⟨S, hS⟩ := ((F.layerCover p).cover s hs).resolve_left hn
  refine ⟨S, hS, ?_⟩
  intro T hT
  by_contra hne
  exact hn (F.distinct_blocks_overlap T S hne ⟨hT, hS⟩)

end Topo.BadFiltration
