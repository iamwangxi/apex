import Topo.SubsurfaceStandardInputs

/-! Embedding, homotopy, disk separation and normal-crossing transport. -/

noncomputable section
open Set Topology Metric
attribute [local instance] Classical.propDecidable

namespace Topo.StandardSubsurfaceCurves
open SurfaceCurves GenusTwoInputs
universe u v w

section Embeddings
variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem embedding_factor (e : Y → X) (he : IsEmbedding e)
    (f : Z → X) (hf : IsEmbedding f) (hr : Set.range f ⊆ Set.range e) :
    ∃ g : Z → Y, IsEmbedding g ∧ ∀ z, e (g z) = f z := by
  let F : Z → Set.range e := fun z ↦ ⟨f z, hr ⟨z, rfl⟩⟩
  let g := he.toHomeomorph.symm ∘ F
  refine ⟨g, he.toHomeomorph.symm.isEmbedding.comp (hf.codRestrict _ _), ?_⟩
  intro z
  have h := congrArg Subtype.val (he.toHomeomorph.apply_symm_apply (F z))
  simpa only [IsEmbedding.toHomeomorph_apply_coe, g, F, Function.comp_def] using h

theorem isotopic_freeHomotopic {A B : Set X} (w : CircleWitness A)
    (h : Isotopic A B) : FreeHomotopic A B := by
  obtain ⟨H, hH⟩ := h
  let v : CircleWitness B := {
    param := H.slice 1 ∘ w.param
    embedding := (H.slice 1).isEmbedding.comp w.embedding
    image := by simpa only [Set.range_comp, w.image] using hH }
  refine ⟨w, v, ⟨{
    toFun := fun p ↦ H.slice p.1 (w.param p.2)
    continuous_toFun := H.continuous.comp
      ((w.embedding.continuous.comp continuous_snd).prodMk continuous_fst)
    map_zero_left := fun z ↦ H.at_zero (w.param z)
    map_one_left := fun _ ↦ rfl }⟩⟩

theorem freeHomotopic_map {A B : Set Y} {e : Y → X} (he : IsEmbedding e)
    (h : FreeHomotopic A B) : FreeHomotopic (e '' A) (e '' B) := by
  obtain ⟨a, b, ⟨H⟩⟩ := h
  let a' : CircleWitness (e '' A) := {
    param := e ∘ a.param
    embedding := he.comp a.embedding
    image := by simp only [Set.range_comp, a.image] }
  let b' : CircleWitness (e '' B) := {
    param := e ∘ b.param
    embedding := he.comp b.embedding
    image := by simp only [Set.range_comp, b.image] }
  exact ⟨a', b', ⟨{
    toFun := fun p ↦ e (H p)
    continuous_toFun := he.continuous.comp H.continuous_toFun
    map_zero_left := fun z ↦ congrArg e (H.map_zero_left z)
    map_one_left := fun z ↦ congrArg e (H.map_one_left z) }⟩⟩

theorem annulus_freeHomotopic {A B : Set X} (h : AnnulusBetween A B) :
    FreeHomotopic A B := by
  obtain ⟨f, hf, h0, h1⟩ := h
  let a : CircleWitness A := {
    param := fun z ↦ f (z, 0)
    embedding := hf.comp (isEmbedding_prodMkLeft 0)
    image := h0 }
  let b : CircleWitness B := {
    param := fun z ↦ f (z, 1)
    embedding := hf.comp (isEmbedding_prodMkLeft 1)
    image := h1 }
  exact ⟨a, b, ⟨{
    toFun := fun p ↦ f (p.2, p.1)
    continuous_toFun := hf.continuous.comp (continuous_snd.prodMk continuous_fst)
    map_zero_left := fun _ ↦ rfl
    map_one_left := fun _ ↦ rfl }⟩⟩

theorem annulus_pullback {A B : Set Y} {e : Y → X} (he : IsEmbedding e)
    (h : AnnulusBetween (e '' A) (e '' B))
    (hr : ∀ f : Cylinder → X, IsEmbedding f →
      Set.range (fun z ↦ f (z, 0)) = e '' A →
      Set.range (fun z ↦ f (z, 1)) = e '' B → Set.range f ⊆ Set.range e) :
    AnnulusBetween A B := by
  obtain ⟨f, hf, h0, h1⟩ := h
  obtain ⟨g, hg, heq⟩ := embedding_factor e he f hf (hr f hf h0 h1)
  refine ⟨g, hg, ?_, ?_⟩
  · apply Set.image_injective.mpr he.injective
    rw [← Set.range_comp]
    simpa only [Function.comp_def, heq] using h0
  · apply Set.image_injective.mpr he.injective
    rw [← Set.range_comp]
    simpa only [Function.comp_def, heq] using h1

end Embeddings

/-- The two explicitly parametrized semicircles cover the disk boundary. -/
theorem halfBoundary_cover :
    GenusTwo.diskBoundary ⊆ Set.range (halfBoundary 1) ∪ Set.range (halfBoundary (-1)) := by
  intro x hx
  let z : Circle := ⟨x.1, mem_sphere_zero_iff_norm.mpr hx⟩
  have hxz : GenusTwo.boundaryPoint z = x := Subtype.ext rfl
  by_cases ha : 0 ≤ Complex.arg (z : ℂ)
  · left
    let t : unitInterval := ⟨Complex.arg (z : ℂ) / Real.pi,
      div_nonneg ha Real.pi_pos.le,
      (div_le_one Real.pi_pos).mpr (Complex.arg_le_pi _)⟩
    refine ⟨t, ?_⟩
    change GenusTwo.boundaryPoint (Circle.exp (1 * Real.pi * (t : ℝ))) = x
    have ht : 1 * Real.pi * (t : ℝ) = Complex.arg (z : ℂ) := by
      dsimp [t]; field_simp
    rw [ht, Circle.exp_arg, hxz]
  · right
    let t : unitInterval := ⟨-Complex.arg (z : ℂ) / Real.pi,
      div_nonneg (neg_nonneg.mpr (le_of_not_ge ha)) Real.pi_pos.le,
      (div_le_one Real.pi_pos).mpr (by linarith [Complex.neg_pi_lt_arg (z : ℂ)])⟩
    refine ⟨t, ?_⟩
    change GenusTwo.boundaryPoint (Circle.exp (-1 * Real.pi * (t : ℝ))) = x
    have ht : -1 * Real.pi * (t : ℝ) = Complex.arg (z : ℂ) := by
      dsimp [t]; field_simp
    rw [ht, Circle.exp_arg, hxz]

theorem bigon_boundary_subset {X : Type u} [TopologicalSpace X]
    {A B : Set X} {f : GenusTwo.Disk → X}
    (h0 : Set.range (fun t ↦ f (halfBoundary 1 t)) ⊆ A)
    (h1 : Set.range (fun t ↦ f (halfBoundary (-1) t)) ⊆ B) :
    f '' GenusTwo.diskBoundary ⊆ A ∪ B := by
  rintro p ⟨x, hx, rfl⟩
  rcases halfBoundary_cover hx with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact Or.inl (h0 ⟨t, rfl⟩)
  · exact Or.inr (h1 ⟨t, rfl⟩)

section Surface
variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A circle disjoint from the boundary of a disk is wholly inside or wholly
outside; the inside case is impossible for an essential circle. -/
theorem essential_avoids_disk [T2Space X] (hJ : ClassicalInputs.JordanSchoenflies)
    (hDS : DiskSchoenflies) (a : Curve X) (f : GenusTwo.Disk → X)
    (hf : IsEmbedding f) (hd : Disjoint a.1 (f '' GenusTwo.diskBoundary)) :
    Disjoint a.1 (Set.range f) := by
  have hI : IsOpen (f '' diskInterior) :=
    GenusTwoPreimages.surface_embedded_disk_interior_open hJ ⟨f, hf.continuous⟩ hf.injective
  have hE : IsOpen (Set.range f)ᶜ := (isCompact_range hf.continuous).isClosed.isOpen_compl
  have hdis : Disjoint (f '' diskInterior) (Set.range f)ᶜ := by
    apply Set.disjoint_left.mpr
    rintro p ⟨x, _, rfl⟩ hp
    exact hp ⟨x, rfl⟩
  have hcov : a.1 ⊆ f '' diskInterior ∪ (Set.range f)ᶜ := by
    intro p hp
    by_cases hr : p ∈ Set.range f
    · obtain ⟨x, rfl⟩ := hr
      left
      refine ⟨x, ?_, rfl⟩
      have hle : ‖(x : ℂ)‖ ≤ 1 := by
        simpa only [mem_closedBall, dist_zero_right] using x.2
      apply lt_of_le_of_ne hle
      intro hx
      exact Set.disjoint_left.mp hd hp ⟨x, hx, rfl⟩
    · exact Or.inr hr
  rcases a.preconnected.subset_or_subset hI hE hdis hcov with hin | hout
  · have hr : a.1 ⊆ Set.range f := by
      rintro p hp
      obtain ⟨x, _, hx⟩ := hin hp
      exact ⟨x, hx⟩
    obtain ⟨c, _, _⟩ := curve_pullback f hf a hr
    exact (c.2.2 (hDS c.1 c.2.1)).elim
  · exact Set.disjoint_left.mpr (fun _ hp hr ↦ hout hp hr)

/-- Transversality is transported through an embedding into a closed surface.
Openness of the normal-crossing chart follows from proved invariance of domain. -/
theorem crossesAt_map {Y : Type v} [TopologicalSpace Y]
    (hJ : ClassicalInputs.JordanSchoenflies) {e : Y → X} (he : IsEmbedding e)
    {A B : Set Y} {x : Y} (h : CrossesAt A B x) :
    CrossesAt (e '' A) (e '' B) (e x) := by
  obtain ⟨U, hU, hx, k, hk, hA, hB⟩ := h
  let V := e '' U
  let q : U ≃ₜ V := he.homeomorphImage U
  let P := Complex.equivRealProdCLM.toHomeomorph
  let f : C((Set.univ : Set ℂ), X) :=
    ⟨fun z ↦ e (k.symm (P z.1)).1,
      he.continuous.comp (continuous_subtype_val.comp
        (k.symm.continuous.comp (P.continuous.comp continuous_subtype_val)))⟩
  have hfi : Function.Injective f := by
    intro z w hz
    apply Subtype.ext
    exact P.injective (k.symm.injective (Subtype.ext (he.injective hz)))
  have hr : Set.range f = V := by
    ext p
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, (k.symm (P z.1)).2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨P.symm (k ⟨y, hy⟩), Set.mem_univ _⟩, by simp [f]⟩
  have hV : IsOpen V := by
    rw [← hr, ← Set.image_univ]
    exact GenusTwoPreimages.surface_invariance_of_domain hJ isOpen_univ f hfi _ isOpen_univ
  let l := q.symm.trans k
  have hqx : q.symm ⟨e x, ⟨x, hx, rfl⟩⟩ = ⟨x, hx⟩ := by
    apply q.injective
    rw [Homeomorph.apply_symm_apply]
    rfl
  refine ⟨V, hV, ⟨x, hx, rfl⟩, l, ?_, ?_, ?_⟩
  · change k (q.symm _) = (0, 0)
    rw [hqx, hk]
  · intro y
    have hy : e (q.symm y).1 = y.1 := by
      exact congrArg Subtype.val (q.apply_symm_apply y)
    change y.1 ∈ e '' A ↔ (k (q.symm y)).2 = 0
    rw [← hA (q.symm y), ← hy]
    constructor
    · rintro ⟨z, hz, hzy⟩
      exact he.injective hzy ▸ hz
    · intro hy
      exact ⟨_, hy, rfl⟩
  · intro y
    have hy : e (q.symm y).1 = y.1 := congrArg Subtype.val (q.apply_symm_apply y)
    change y.1 ∈ e '' B ↔ (k (q.symm y)).1 = 0
    rw [← hB (q.symm y), ← hy]
    constructor
    · rintro ⟨z, hz, hzy⟩
      exact he.injective hzy ▸ hz
    · intro hy
      exact ⟨_, hy, rfl⟩

theorem transverse_map {Y : Type v} [TopologicalSpace Y]
    (hJ : ClassicalInputs.JordanSchoenflies) {e : Y → X} (he : IsEmbedding e)
    {A B : Set Y} (h : Transverse A B) : Transverse (e '' A) (e '' B) := by
  have hi : e '' (A ∩ B) = e '' A ∩ e '' B := Set.image_inter he.injective
  refine ⟨hi ▸ h.1.image e, ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hi.ge hx
  exact crossesAt_map hJ he (h.2 y hy)

end Surface

theorem image_intersection_count {X : Type u} {Y : Type v}
    {e : Y → X} (he : Function.Injective e) (A B : Set Y) :
    (e '' A ∩ e '' B).ncard = (A ∩ B).ncard := by
  rw [← Set.image_inter he, Set.ncard_image_of_injective _ he]

end Topo.StandardSubsurfaceCurves
