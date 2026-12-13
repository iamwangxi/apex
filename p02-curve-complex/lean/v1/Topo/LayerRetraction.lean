import Topo.BadFiltration
import Topo.MassTransfer

/-! # Explicit block retractions and the simultaneous one-layer retraction -/

noncomputable section
open Classical Topology Convexity

namespace Topo.BadFiltration
universe u
variable {V : Type u} {A : Complex V} (F : BadFiltration A)

/-- Geometric input: every positive-stratum good link has an actual cone vertex. -/
def ConeHypothesis : Prop :=
  ∀ (p : ℕ) (S : F.LayerFace p), ∃ a, (F.goodLink S.1).IsConeVertex a

theorem coneHypothesis_iff : F.ConeHypothesis ↔
    ∀ (p : ℕ) (S : F.LayerFace p), ∃ a,
      {a} ∈ (F.goodLink S.1).faces ∧
      ∀ t ∈ (F.goodLink S.1).faces, t ∪ {a} ∈ (F.goodLink S.1).faces := by
  constructor
  · intro h p S
    obtain ⟨a, ha⟩ := h p S
    exact ⟨a, ha.singleton_mem, fun t ht ↦ by simpa [Finset.union_comm] using ha t ht⟩
  · intro h p S
    obtain ⟨a, _, ha⟩ := h p S
    exact ⟨a, fun t ht ↦ by simpa [Finset.union_comm] using ha t ht⟩

variable {p : ℕ} (S : F.LayerFace p) {a : V}
  (ha : (F.goodLink S.1).IsConeVertex a)

include ha in
theorem apex_not_mem : a ∉ S.1.1 := by
  have hd := ((F.mem_goodLink S.1 {a}).mp ha.singleton_mem).1
  exact fun h ↦ Finset.disjoint_left.mp hd (Finset.mem_singleton_self a) h

include ha in
/-- The finite face containing every image of a face prism. -/
theorem enlarged_block_face {s : Finset V} (hs : s ∈ (F.block S.1).faces) :
    insert a (S.1.1 ∪ s) ∈ (F.block S.1).faces := by
  have he : (insert a (S.1.1 ∪ s)) \ S.1.1 = insert a (s \ S.1.1) := by
    ext v
    have hn := F.apex_not_mem S ha
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨rfl | hv | hv, hnv⟩
      · exact Or.inl rfl
      · exact False.elim (hnv hv)
      · exact Or.inr ⟨hv, hnv⟩
    · rintro (rfl | ⟨hv, hnv⟩)
      · exact ⟨Or.inl rfl, hn⟩
      · exact ⟨Or.inr (Or.inr hv), hnv⟩
  change (insert a (S.1.1 ∪ s)) \ S.1.1 ∈ (F.goodLink S.1).faces
  rw [he]
  exact ha _ hs

/-- The block homotopy, with the mass transfer formula of the manuscript. -/
def blockHomotopy (q : (F.block S.1).Realization × unitInterval) :
    (F.block S.1).Realization :=
  ⟨MassTransfer.simplex S.1.1 (F.layer_nonempty S) a q.1.1 q.2,
    (F.block S.1).downward
      (MassTransfer.support_subset S.1.1 (F.layer_nonempty S) a q.1.1 q.2)
      (F.enlarged_block_face S ha q.1.2)⟩

@[fun_prop] theorem continuous_block_minimum :
    Continuous (fun x : (F.block S.1).Realization ↦
      MassTransfer.minimum S.1.1 (F.layer_nonempty S) x.1) := by
  exact Continuous.finset_inf'_apply (F.layer_nonempty S)
    (fun v _ ↦ (F.block S.1).continuous_coordinate v)

include ha in
theorem continuous_block_coordinate (v : V) :
    Continuous (fun q ↦ (F.blockHomotopy S ha q).1.weights v) := by
  change Continuous (fun q : (F.block S.1).Realization × unitInterval ↦
    MassTransfer.weights S.1.1 (F.layer_nonempty S) a q.1.1 q.2 v)
  simp only [MassTransfer.weights_apply]
  have hc : Continuous (fun q : (F.block S.1).Realization × unitInterval ↦ q.1.1.weights v) :=
    ((F.block S.1).continuous_coordinate v).comp continuous_fst
  have hm : Continuous (fun q : (F.block S.1).Realization × unitInterval ↦
      MassTransfer.minimum S.1.1 (F.layer_nonempty S) q.1.1) :=
    (F.continuous_block_minimum S).comp continuous_fst
  have ht : Continuous (fun q : (F.block S.1).Realization × unitInterval ↦ (q.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  split_ifs
  · exact (hc.sub (ht.mul hm)).add (continuous_const.mul (ht.mul hm))
  · exact (hc.sub (ht.mul hm)).add continuous_const
  · exact (hc.sub continuous_const).add (continuous_const.mul (ht.mul hm))
  · exact (hc.sub continuous_const).add continuous_const

include ha in
/-- Joint continuity in the ordinary product topology, proved on all closed
simplex prisms. Their images lie in `insert a (S ∪ s)`. -/
theorem continuous_blockHomotopy : Continuous (F.blockHomotopy S ha) := by
  rw [(F.block S.1).continuous_prod_iff]
  intro s
  let s' : (F.block S.1).Face := ⟨insert a (S.1.1 ∪ s.1), F.enlarged_block_face S ha s.2⟩
  apply Complex.continuous_of_support_subset s'
  · intro q
    apply (MassTransfer.support_subset _ _ _ _ _).trans
    exact Finset.insert_subset_insert a
      (Finset.union_subset_union (Finset.Subset.refl _)
        (Complex.support_map_val_subset s.1 q.1))
  · intro v
    exact (F.continuous_block_coordinate S ha v).comp
      (((F.block S.1).continuous_faceInclusion s).comp continuous_fst |>.prodMk continuous_snd)

/-- An explicit strong deformation retraction onto the boundary join. -/
def blockRetraction : Complex.StrongDeformationRetract (F.boundary_subset S) where
  homotopy := F.blockHomotopy S ha
  continuous := F.continuous_blockHomotopy S ha
  at_zero x := Subtype.ext (MassTransfer.simplex_zero _ _ _ _)
  at_one x := ⟨(F.blockHomotopy S ha (x, 1)).2,
    MassTransfer.endpoint_missing _ _ _ (F.apex_not_mem S ha) _⟩
  fixed x t := Subtype.ext (MassTransfer.simplex_fixed _ _ _ _ x.2.2 t)

/-- The same local data, targeted at the exact block/stage intersection. -/
def intersectionRetraction : Complex.StrongDeformationRetract
    (Complex.inter_subset_left :
      ((F.block S.1).inter (F.stage p)).faces ⊆ (F.block S.1).faces) where
  homotopy := F.blockHomotopy S ha
  continuous := F.continuous_blockHomotopy S ha
  at_zero := (F.blockRetraction S ha).at_zero
  at_one x := by
    rw [F.block_inter_stage S]
    exact (F.blockRetraction S ha).at_one x
  fixed x t := by
    have hx : x.1.weights.support ∈ (F.boundary S).faces := by
      rw [← F.block_inter_stage S]
      exact x.2
    exact Subtype.ext (MassTransfer.simplex_fixed _ _ _ _ hx.2 t)

/-- Simultaneous retraction of a whole layer, with arbitrarily many blocks. -/
def layerRetraction (h : F.ConeHypothesis) (p : ℕ) :
    Complex.StrongDeformationRetract (F.stage_mono (Nat.le_succ p)) :=
  (F.layerCover p).strongDeformationRetract fun S ↦
    F.intersectionRetraction S (Classical.choose_spec (h p S))

end Topo.BadFiltration
