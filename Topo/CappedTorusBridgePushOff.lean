import Topo.CappedTorusBridgeExpand
import Topo.CappedTorusBridgeClasses
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! Push a closed set with a missing point off the whole closed filling disk by an
ambient motion of the standard torus: translate a missing point onto the center, then
expand the small disk around the center onto the filling disk.  An embedded circle has
empty interior in a charted surface (invariance of domain), so two circles never cover. -/
noncomputable section
open Set Topology

namespace Topo.CappedTorusBridge
open SurfaceCurves CappedTorusModel CappedTorusModel.CappedPolygon

/-- the closed filling disk, transported to the standard torus -/
def fillingDisk : Set StandardTorus := standardHomeomorph '' Set.range filling

theorem radius_symm_pos {y : StandardTorus} (hy : y ≠ standardCenter) :
    0 < radius (standardHomeomorph.symm y) := by
  rw [Radial.radius_pos_iff]
  intro h
  apply hy
  have : standardHomeomorph (standardHomeomorph.symm y) = standardCenter := by
    rw [h]; rfl
  simpa using this

theorem radius_le_of_mem_fillingDisk {y : StandardTorus} (hy : y ∈ fillingDisk) :
    radius (standardHomeomorph.symm y) ≤ 1 / 2 := by
  obtain ⟨z, hz, rfl⟩ := hy
  rw [Homeomorph.symm_apply_apply]
  rw [filling_range] at hz
  exact hz

theorem exists_path_to (s : StandardTorus) :
    ∃ γ : unitInterval → StandardTorus, Continuous γ ∧ γ 0 = 0 ∧ γ 1 = s := by
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective s.1
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective s.2
  refine ⟨fun t ↦ ((((t : ℝ) * a : ℝ) : AddCircle (1 : ℝ)), (((t : ℝ) * b : ℝ) : AddCircle (1 : ℝ))),
    ?_, ?_, ?_⟩
  · have hc : Continuous (fun x : ℝ ↦ (x : AddCircle (1 : ℝ))) := continuous_quotient_mk'
    exact (hc.comp (continuous_subtype_val.mul continuous_const)).prodMk
      (hc.comp (continuous_subtype_val.mul continuous_const))
  · ext <;> simp
  · refine Prod.ext ?_ ?_
    · simpa using ha
    · simpa using hb

/-- A closed set missing a point can be moved off the whole closed filling disk. -/
theorem exists_motion_avoiding_disk (K : Set StandardTorus) (hK : IsClosed K)
    (hne : Kᶜ.Nonempty) :
    ∃ Ψ : Motion StandardTorus, Disjoint (Ψ.slice 1 '' K) fillingDisk := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := exists_path_to (standardCenter - p)
  let τ := translationMotion γ hγ hγ0
  have hτ : ∀ x, τ.slice 1 x = x + (standardCenter - p) := fun x ↦ by
    rw [translationMotion_slice, hγ1]
  let K' := τ.slice 1 '' K
  have hK' : IsClosed K' := (τ.slice 1).isClosed_image.mpr hK
  have hcK' : standardCenter ∉ K' := by
    rintro ⟨k, hk, hkc⟩
    rw [hτ] at hkc
    have : k = p := by
      have h2 : k + (standardCenter - p) - (standardCenter - p) = standardCenter -
        (standardCenter - p) := by rw [hkc]
      simpa using h2
    exact hp (this ▸ hk)
  obtain ⟨ε, hε0, hε1, hεK⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ y ∈ K', ε < radius (standardHomeomorph.symm y) := by
    by_cases hKe : K'.Nonempty
    · have hcont : Continuous (fun y : StandardTorus ↦ radius (standardHomeomorph.symm y)) :=
        radius_continuous.comp standardHomeomorph.symm.continuous
      obtain ⟨y₀, hy₀, hmin⟩ := hK'.isCompact.exists_isMinOn hKe hcont.continuousOn
      have hpos : 0 < radius (standardHomeomorph.symm y₀) :=
        radius_symm_pos (fun h ↦ hcK' (h ▸ hy₀))
      refine ⟨min (radius (standardHomeomorph.symm y₀) / 2) (1 / 2), by positivity,
        min_le_right _ _, fun y hy ↦ ?_⟩
      have h1 := hmin hy
      have h2 := min_le_left (radius (standardHomeomorph.symm y₀) / 2) (1 / 2)
      change radius (standardHomeomorph.symm y₀) ≤ radius (standardHomeomorph.symm y) at h1
      linarith
    · exact ⟨1 / 2, by norm_num, le_rfl, fun y hy ↦ (hKe ⟨y, hy⟩).elim⟩
  let E := Expand.expandMotion hε0 hε1
  let E' := Topo.CappedTorusBridge.Motion.conj standardHomeomorph E
  refine ⟨τ.trans E', ?_⟩
  apply Set.disjoint_left.mpr
  rintro y ⟨k, hk, rfl⟩ hy
  have hk' : τ.slice 1 k ∈ K' := ⟨k, hk, rfl⟩
  have h1 := radius_le_of_mem_fillingDisk hy
  have h2 : (τ.trans E').slice 1 k = standardHomeomorph
      (E.slice 1 (standardHomeomorph.symm (τ.slice 1 k))) := rfl
  rw [h2, Homeomorph.symm_apply_apply] at h1
  have h3 := (Expand.expandMotion_radius hε0 hε1 _).mp h1
  have h4 := hεK _ hk'
  linarith

/-- An embedded circle has empty interior in a charted surface. -/
theorem circleWitness_interior_empty {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (hJ : GenusTwoSphereClassical.Jordan) {Z : Set X} (w : CircleWitness Z) :
    interior Z = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  let φ := chartAt ℂ x
  have hxs : x ∈ φ.source := mem_chart_source ℂ x
  let O : Set X := interior Z ∩ φ.source
  have hO : IsOpen O := isOpen_interior.inter φ.open_source
  let W : Set ℂ := φ '' O
  have hW : IsOpen W := φ.isOpen_image_of_subset_source hO Set.inter_subset_right
  have hWne : W.Nonempty := ⟨φ x, x, ⟨hx, hxs⟩, rfl⟩
  have hmem (u : W) : φ.symm u.1 ∈ Set.range w.param := by
    obtain ⟨u, ⟨o, ho, rfl⟩⟩ := u
    change φ.symm (φ o) ∈ _
    rw [φ.left_inv ho.2, w.image]
    exact interior_subset ho.1
  let e := w.embedding.toHomeomorph
  let f : W → ℂ := fun u ↦ ((e.symm ⟨φ.symm u.1, hmem u⟩ : Circle) : ℂ)
  have hcont : Continuous f := by
    have h1 : Continuous (fun u : W ↦ φ.symm u.1) := by
      apply φ.continuousOn_symm.comp_continuous continuous_subtype_val
      rintro ⟨u, ⟨o, ho, rfl⟩⟩
      exact φ.map_source ho.2
    have h2 : Continuous (fun u : W ↦ (⟨φ.symm u.1, hmem u⟩ : Set.range w.param)) :=
      h1.subtype_mk _
    exact continuous_subtype_val.comp (e.symm.continuous.comp h2)
  have hinj : Function.Injective f := by
    intro u u' h
    have h1 : e.symm ⟨φ.symm u.1, hmem u⟩ = e.symm ⟨φ.symm u'.1, hmem u'⟩ :=
      Subtype.ext h
    have h2 := e.symm.injective h1
    have h3 : φ.symm u.1 = φ.symm u'.1 := congrArg Subtype.val h2
    have hu : u.1 ∈ φ.target := by
      obtain ⟨u, ⟨o, ho, rfl⟩⟩ := u
      exact φ.map_source ho.2
    have hu' : u'.1 ∈ φ.target := by
      obtain ⟨u', ⟨o, ho, rfl⟩⟩ := u'
      exact φ.map_source ho.2
    exact Subtype.ext (φ.symm.injOn hu hu' h3)
  have hopen := GenusTwoPreimages.plane_invariance_of_domain hJ hW ⟨f, hcont⟩ hinj
  have hr : IsOpen (Set.range f) := by
    have := hopen Set.univ isOpen_univ
    rwa [Set.image_univ] at this
  have hsub : Set.range f ⊆ Metric.sphere (0 : ℂ) 1 := by
    rintro _ ⟨u, rfl⟩
    simp [f]
  have hint : Set.range f ⊆ interior (Metric.sphere (0 : ℂ) 1) :=
    hr.subset_interior_iff.mpr hsub
  rw [interior_sphere (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)] at hint
  obtain ⟨u⟩ := hWne.to_subtype
  exact hint ⟨u, rfl⟩

theorem union_compl_nonempty {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [Nonempty X]
    (hJ : GenusTwoSphereClassical.Jordan) {Z W : Set X} (hW : IsClosed W)
    (wZ : CircleWitness Z) (wW : CircleWitness W) : (Z ∪ W)ᶜ.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
  have hd : Dense Zᶜ := interior_eq_empty_iff_dense_compl.mp (circleWitness_interior_empty hJ wZ)
  have hsub : Zᶜ ⊆ W := by
    intro x hx
    have : x ∈ Z ∪ W := by rw [h]; trivial
    exact this.resolve_left hx
  have hcl : closure Zᶜ ⊆ W := closure_minimal hsub hW
  rw [hd.closure_eq] at hcl
  have hWu : W = Set.univ := Set.eq_univ_of_univ_subset hcl
  have := circleWitness_interior_empty hJ wW
  rw [hWu, interior_univ] at this
  exact (Set.univ_nonempty.ne_empty this)

end Topo.CappedTorusBridge
