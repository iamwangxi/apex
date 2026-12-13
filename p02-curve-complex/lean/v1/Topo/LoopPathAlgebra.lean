import Topo.LoopRectangle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! Relative path algebra used for loop normalization. All homotopies below
take place in their displayed target space; marked endpoints are never silently removed. -/

noncomputable section
open Set Topology

namespace Topo.LoopPaths
open MarkedSphere ClassicalInputs
universe u
variable {X : Type u} [TopologicalSpace X]

def intervalPath (a b : unitInterval) : Path a b where
  toFun s := ⟨(1 - (s : ℝ)) * a + (s : ℝ) * b,
    (convex_Icc (0 : ℝ) 1) a.2 b.2 (sub_nonneg.mpr s.2.2) s.2.1 (by ring)⟩
  continuous_toFun := by fun_prop
  source' := by apply Subtype.ext; simp
  target' := by apply Subtype.ext; simp

def subPath (g : C(unitInterval, X)) (a b : unitInterval) : Path (g a) (g b) :=
  (intervalPath a b).map g.continuous

def discPath (a b : ClosedDisc) : Path a b where
  toFun t := discMix t a b
  continuous_toFun := discMix_continuous.comp
    (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  source' := discMix_zero a b
  target' := discMix_one a b

theorem subPath_chain (g : C(unitInterval, X)) (a b c : unitInterval) :
    ((subPath g a b).trans (subPath g b c)).Homotopic (subPath g a c) := by
  let : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have h := (SimplyConnectedSpace.paths_homotopic
    ((intervalPath a b).trans (intervalPath b c)) (intervalPath a c)).map g
  simpa only [Path.map_trans, subPath] using h

theorem subPath_zero_one (g : C(unitInterval, X)) (p : Path (g 0) (g 1))
    (hp : ∀ t, p t = g t) : subPath g 0 1 = p := by
  ext t
  simp [subPath, intervalPath, hp]

theorem paths_in_disk (v : C(ClosedDisc, X)) (hv : IsEmbedding v)
    {x y : X} (a b : Path x y)
    (ha : ∀ t, a t ∈ Set.range v) (hb : ∀ t, b t ∈ Set.range v) : a.Homotopic b := by
  let : ContractibleSpace ClosedDisc :=
    (convex_closedBall (0 : Plane) 1).contractibleSpace ⟨0, by simp⟩
  let : ContractibleSpace (Set.range v) := hv.toHomeomorph.symm.contractibleSpace
  let x' : Set.range v := ⟨x, by simpa using ha 0⟩
  let y' : Set.range v := ⟨y, by simpa using ha 1⟩
  let A : Path x' y' := {
    toFun t := ⟨a t, ha t⟩
    continuous_toFun := a.continuous.subtype_mk ha
    source' := Subtype.ext a.source
    target' := Subtype.ext a.target }
  let B : Path x' y' := {
    toFun t := ⟨b t, hb t⟩
    continuous_toFun := b.continuous.subtype_mk hb
    source' := Subtype.ext b.source
    target' := Subtype.ext b.target }
  have h := (SimplyConnectedSpace.paths_homotopic A B).map
    ⟨Subtype.val, continuous_subtype_val⟩
  convert h using 1 <;> ext t <;> rfl

/-- Cancellation in the actual relative path quotient, not in an endpoint
pair model. This is the based relation obtained from an empty boundary circuit. -/
theorem loop_cancel {p : X} (a b : Path p p)
    (h : (a.trans b).Homotopic (Path.refl p)) : a.Homotopic b.symm := by
  open Path.Homotopic.Quotient in
  have he : trans (mk a) (mk b) = refl p := (Path.Homotopic.Quotient.eq).mpr h
  have hc := congrArg (fun c ↦ Path.Homotopic.Quotient.trans c
    (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk b))) he
  apply Path.Homotopic.Quotient.eq.mp
  change Path.Homotopic.Quotient.mk a =
    Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk b)
  simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans,
    ] using hc

end Topo.LoopPaths

namespace Topo.LoopPaths
open MarkedSphere ClassicalInputs
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

theorem paths_in_contractible_image [ContractibleSpace Y] (f : C(Y, X)) (hf : IsEmbedding f)
    {x y : X} (a b : Path x y)
    (ha : ∀ t, a t ∈ Set.range f) (hb : ∀ t, b t ∈ Set.range f) : a.Homotopic b := by
  let : ContractibleSpace (Set.range f) := hf.toHomeomorph.symm.contractibleSpace
  let x' : Set.range f := ⟨x, by simpa using ha 0⟩
  let y' : Set.range f := ⟨y, by simpa using ha 1⟩
  let A : Path x' y' := {
    toFun t := ⟨a t, ha t⟩
    continuous_toFun := a.continuous.subtype_mk ha
    source' := Subtype.ext a.source
    target' := Subtype.ext a.target }
  let B : Path x' y' := {
    toFun t := ⟨b t, hb t⟩
    continuous_toFun := b.continuous.subtype_mk hb
    source' := Subtype.ext b.source
    target' := Subtype.ext b.target }
  have h := (SimplyConnectedSpace.paths_homotopic A B).map ⟨Subtype.val, continuous_subtype_val⟩
  convert h using 1 <;> ext t <;> rfl

theorem trans_mem {x y z : X} (a : Path x y) (b : Path y z) {S : Set X}
    (ha : ∀ t, a t ∈ S) (hb : ∀ t, b t ∈ S) (t : unitInterval) : (a.trans b) t ∈ S := by
  have hsub : Set.range (a.trans b) ⊆ S := by
    rw [Path.trans_range]
    exact Set.union_subset (Set.range_subset_iff.mpr ha) (Set.range_subset_iff.mpr hb)
  exact hsub (Set.mem_range_self t)

theorem circuit_to_based {p x₀ y₀ x₁ y₁ : X}
    (a : Path x₀ y₀) (b : Path x₁ y₁) (s : Path y₀ x₁) (t : Path y₁ x₀)
    (r₀ : Path p x₀) (r₁ : Path p y₀) (r₂ : Path p x₁) (r₃ : Path p y₁)
    (hs : s.Homotopic (r₁.symm.trans r₂)) (ht : t.Homotopic (r₃.symm.trans r₀))
    (hcir : (a.trans (s.trans (b.trans t))).Homotopic (Path.refl x₀)) :
    ((r₀.trans (a.trans r₁.symm)).trans (r₂.trans (b.trans r₃.symm))).Homotopic
      (Path.refl p) := by
  open Path.Homotopic.Quotient in
  have hs' : mk s = trans (symm (mk r₁)) (mk r₂) := Path.Homotopic.Quotient.eq.mpr hs
  open Path.Homotopic.Quotient in
  have ht' : mk t = trans (symm (mk r₃)) (mk r₀) := Path.Homotopic.Quotient.eq.mpr ht
  have hc := Path.Homotopic.Quotient.eq.mpr hcir
  have hh := congrArg (fun q ↦ Path.Homotopic.Quotient.trans
    (Path.Homotopic.Quotient.mk r₀) (Path.Homotopic.Quotient.trans q
      (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk r₀)))) hc
  apply Path.Homotopic.Quotient.eq.mp
  simpa only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl, hs', ht', Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl,
    Path.Homotopic.Quotient.refl_trans] using hh

end Topo.LoopPaths
