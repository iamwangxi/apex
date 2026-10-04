import Topo.CappedTorusPuncturedMotion
import Mathlib.Topology.Homotopy.Basic

/-! The torus point-pushing kernel, and the endpoint correction needed for
curves. The latter uses a path in the complement of the target circle. -/
noncomputable section
open Set Topology

namespace Topo.CappedTorusBridge
open SurfaceCurves CappedTorusModel.PointCorrection

/-- Motion-level form of the injectivity of forgetting one marked point.
Farb--Margalit §4.2.3, p. 101 (the torus exception), or §2.2.4, pp. 54--55.
This statement concerns homeomorphisms of the CLOSED torus. -/
def ClosedTorusPointKernel : Prop :=
  ∀ (p : CappedTorusModel.StandardTorus) (f : CappedTorusModel.StandardTorus ≃ₜ CappedTorusModel.StandardTorus),
    f p = p → (∃ H : Motion CappedTorusModel.StandardTorus, H.slice 1 = f) →
    ∃ K : Motion CappedTorusModel.StandardTorus, (∀ t, K.slice t p = p) ∧ K.slice 1 = f

theorem closedTorusPointKernel : ClosedTorusPointKernel := by
  rintro p f hp ⟨H, rfl⟩
  exact exists_point_fixed_motion H p hp

universe u
variable {X : Type u} [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]

/-- No endpoint-fixing hypothesis is hidden here. The second homotopy
removes the translation introduced by point correction, using `q`. -/
theorem punctured_homotopy_of_complement_path (p : X)
    (a b : C(Circle, X)) (ha : ∀ z, a z ≠ p) (hb : ∀ z, b z ≠ p)
    (H : Motion X) (he : ∀ z, H.slice 1 (a z) = b z)
    (q : Path (H.slice 1 p) p) (hq : ∀ t, q t ∉ Set.range b) :
    Nonempty (ContinuousMap.Homotopy
      (⟨fun z ↦ ⟨a z, ha z⟩, a.continuous.subtype_mk _⟩ : C(Circle, Punctured p))
      (⟨fun z ↦ ⟨b z, hb z⟩, b.continuous.subtype_mk _⟩ : C(Circle, Punctured p))) := by
  let K := corrected H p
  have hk (t : unitInterval) (z : Circle) : K.slice t (a z) ≠ p :=
    (avoids_fixed_point K p (corrected_fixes H p) t (a z)).mp (ha z)
  let c : C(Circle, Punctured p) :=
    ⟨fun z ↦ ⟨K.slice 1 (a z), hk 1 z⟩,
      ((K.slice 1).continuous.comp a.continuous).subtype_mk _⟩
  let F : ContinuousMap.Homotopy
      (⟨fun z ↦ ⟨a z, ha z⟩, a.continuous.subtype_mk _⟩ : C(Circle, Punctured p)) c := {
    toFun := fun x ↦ ⟨K.slice x.1 (a x.2), hk x.1 x.2⟩
    continuous_toFun := (K.continuous.comp
      ((a.continuous.comp continuous_snd).prodMk continuous_fst)).subtype_mk _
    map_zero_left := fun z ↦ Subtype.ext (K.at_zero (a z))
    map_one_left := fun _ ↦ rfl }
  have hn (t : unitInterval) (z : Circle) : p - q t + b z ≠ p := by
    intro hh
    have hzb : b z = q t := by
      calc b z = q t - p + (p - q t + b z) := by abel
           _ = q t - p + p := by rw [hh]
           _ = q t := sub_add_cancel _ _
    exact hq t ⟨z, hzb⟩
  let G : ContinuousMap.Homotopy c
      (⟨fun z ↦ ⟨b z, hb z⟩, b.continuous.subtype_mk _⟩ : C(Circle, Punctured p)) := {
    toFun := fun x ↦ ⟨p - q x.1 + b x.2, hn x.1 x.2⟩
    continuous_toFun := ((continuous_const.sub (q.continuous.comp continuous_fst)).add
      (b.continuous.comp continuous_snd)).subtype_mk _
    map_zero_left := by
      intro z
      apply Subtype.ext
      change p - q 0 + b z = (corrected H p).slice 1 (a z)
      rw [q.source, corrected_apply, he]
    map_one_left := by
      intro z
      apply Subtype.ext
      change p - q 1 + b z = b z
      rw [q.target, sub_self, zero_add] }
  exact ⟨F.trans G⟩

end Topo.CappedTorusBridge
