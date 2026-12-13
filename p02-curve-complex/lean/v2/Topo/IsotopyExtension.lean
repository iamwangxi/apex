import Topo.MarkedSphere
import Mathlib.Topology.Piecewise

/-! Identity extension across the frontier of an arbitrary closed subset.
This is a proved pasting result, not a classical surface-topology input. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.AmbientIsotopy
universe u
variable {X : Type u} [TopologicalSpace X] {D B : Set X}

def extensionValue (h : D ≃ₜ D) (x : X) : X :=
  if hx : x ∈ D then (h ⟨x, hx⟩).1 else x

@[simp] theorem extensionValue_inside (h : D ≃ₜ D) (x : D) :
    extensionValue h x.1 = (h x).1 := by simp [extensionValue, x.2]

@[simp] theorem extensionValue_outside (h : D ≃ₜ D) {x : X} (hx : x ∉ D) :
    extensionValue h x = x := by simp [extensionValue, hx]

theorem extensionValue_inverse (h : D ≃ₜ D) (x : X) :
    extensionValue h.symm (extensionValue h x) = x := by
  by_cases hx : x ∈ D
  · rw [show extensionValue h x = (h ⟨x, hx⟩).1 by simp [extensionValue, hx]]
    rw [extensionValue_inside]
    simp
  · simp [extensionValue, hx]

theorem continuous_extension_family (hD : IsClosed D)
    (h : unitInterval → D ≃ₜ D)
    (hc : Continuous (fun p : D × unitInterval ↦ h p.2 p.1))
    (hf : ∀ t (x : D), x.1 ∈ frontier D → h t x = x) :
    Continuous (fun p : X × unitInterval ↦ extensionValue (h p.2) p.1) := by
  let A : Set (X × unitInterval) := D ×ˢ Set.univ
  let C : Set (X × unitInterval) := (interior D)ᶜ ×ˢ Set.univ
  have hA : IsClosed A := hD.prod isClosed_univ
  have hC : IsClosed C := isOpen_interior.isClosed_compl.prod isClosed_univ
  have hcA : ContinuousOn (fun p : X × unitInterval ↦ extensionValue (h p.2) p.1) A := by
    rw [continuousOn_iff_continuous_domRestrict]
    let f : A → D × unitInterval := fun p ↦ (⟨p.1.1, p.2.1⟩, p.1.2)
    have hcf : Continuous f :=
      (continuous_subtype_val.fst.subtype_mk fun p ↦ p.2.1).prodMk
        continuous_subtype_val.snd
    have hg := continuous_subtype_val.comp (hc.comp hcf)
    exact hg.congr (fun p ↦ by simp [f, extensionValue, p.2.1])
  have heq : EqOn (fun p : X × unitInterval ↦ extensionValue (h p.2) p.1)
      Prod.fst C := by
    intro p hp
    by_cases hx : p.1 ∈ D
    · have hb : p.1 ∈ frontier D := by
        rw [hD.frontier_eq]
        exact ⟨hx, hp.1⟩
      simp only [extensionValue, dite_eq_left hx]
      exact congrArg Subtype.val (hf p.2 ⟨p.1, hx⟩ hb)
    · simp [extensionValue, hx]
  have hcC : ContinuousOn (fun p : X × unitInterval ↦ extensionValue (h p.2) p.1) C :=
    continuous_fst.continuousOn.congr heq
  have hcover : A ∪ C = Set.univ := by
    ext p
    simp only [A, C, mem_union, mem_prod, mem_univ, and_true, mem_compl_iff, iff_true]
    exact (Classical.em (p.1 ∈ D)).imp_right (fun hx hi ↦ hx (interior_subset hi))
  rw [← continuousOn_univ, ← hcover]
  exact hcA.union_of_isClosed hcC hA hC

def extensionHomeomorph (hD : IsClosed D) (h : D ≃ₜ D)
    (hf : ∀ x : D, x.1 ∈ frontier D → h x = x) : X ≃ₜ X where
  toFun := extensionValue h
  invFun := extensionValue h.symm
  left_inv := extensionValue_inverse h
  right_inv := extensionValue_inverse h.symm
  continuous_toFun := by
    have hc := continuous_extension_family hD (fun _ ↦ h)
      (h.continuous.comp continuous_fst) (fun _ ↦ hf)
    exact hc.comp (continuous_id.prodMk (continuous_const (y := (0 : unitInterval))))
  continuous_invFun := by
    have hf' : ∀ x : D, x.1 ∈ frontier D → h.symm x = x := by
      intro x hx
      apply h.injective
      simp [hf x hx]
    have hc := continuous_extension_family hD (fun _ ↦ h.symm)
      (h.symm.continuous.comp continuous_fst) (fun _ ↦ hf')
    exact hc.comp (continuous_id.prodMk (continuous_const (y := (0 : unitInterval))))

/-- Every boundary-relative local ambient isotopy extends by the identity.
The local fixed set also contains every global marked point lying in `D`. -/
def extendByIdentity (hD : IsClosed D)
    (H : AmbientIsotopy {x : D | x.1 ∈ B ∪ frontier D}) : AmbientIsotopy B where
  slice t := extensionHomeomorph hD (H.slice t)
    (fun x hx ↦ H.fixed t x (Or.inr hx))
  continuous := continuous_extension_family hD H.slice H.continuous
    (fun t x hx ↦ H.fixed t x (Or.inr hx))
  at_zero x := by
    change extensionValue (H.slice 0) x = x
    by_cases hx : x ∈ D
    · simp [extensionValue, hx, H.at_zero]
    · simp [extensionValue, hx]
  fixed t x hx := by
    change extensionValue (H.slice t) x = x
    by_cases hd : x ∈ D
    · simp only [extensionValue, dite_eq_left hd]
      exact congrArg Subtype.val (H.fixed t ⟨x, hd⟩ (Or.inl hx))
    · simp [extensionValue, hd]

@[simp] theorem extendByIdentity_inside (hD : IsClosed D)
    (H : AmbientIsotopy {x : D | x.1 ∈ B ∪ frontier D})
    (t : unitInterval) (x : D) :
    (H.extendByIdentity hD).slice t x.1 = (H.slice t x).1 :=
  extensionValue_inside (H.slice t) x

theorem extendByIdentity_outside_interior (hD : IsClosed D)
    (H : AmbientIsotopy {x : D | x.1 ∈ B ∪ frontier D})
    (t : unitInterval) {x : X} (hx : x ∉ interior D) :
    (H.extendByIdentity hD).slice t x = x := by
  by_cases hd : x ∈ D
  · have hb : x ∈ frontier D := by rw [hD.frontier_eq]; exact ⟨hd, hx⟩
    change extensionValue (H.slice t) x = x
    simp only [extensionValue, dite_eq_left hd]
    exact congrArg Subtype.val (H.fixed t ⟨x, hd⟩ (Or.inr hb))
  · exact extensionValue_outside _ hd

end Topo.AmbientIsotopy
