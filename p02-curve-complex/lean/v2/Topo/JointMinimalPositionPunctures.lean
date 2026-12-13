import Topo.JointMinimalPositionProperArcs
import Mathlib.Topology.LocalAtTarget

/-! The compactified proper arc model really yields proper embedded arcs in
the punctured sphere. Homotopies restrict to proper maps on the punctured
interiors, so filling is not merely an informal change of terminology. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.MarkedSphere.JointMinimalPosition
open ClassicalInputs

theorem ProperArc.unmarked_iff (a : ProperArc) (s : unitInterval) :
    a.param s ∉ marks ↔ s ≠ 0 ∧ s ≠ 1 := by
  constructor
  · intro hm
    constructor
    · intro hs
      subst s
      exact hm (a.start ▸ Set.mem_range_self a.first)
    · intro hs
      subst s
      exact hm (a.finish ▸ Set.mem_range_self a.last)
  · exact fun hs ↦ a.avoids s hs.1 hs.2

theorem ProperArc.preimage_unmarked (a : ProperArc) :
    a.param ⁻¹' marksᶜ = {s : unitInterval | s ≠ 0 ∧ s ≠ 1} := by
  ext s
  exact a.unmarked_iff s

def ProperArc.puncturedDomain (a : ProperArc) :
    OpenParameter ≃ₜ (a.param ⁻¹' marksᶜ) :=
  Homeomorph.setCongr a.preimage_unmarked.symm

/-- Proper in the topological sense: compact sets of the punctured sphere
have compact preimages in the open parameter interval. -/
theorem ProperArc.punctured_isProperMap (a : ProperArc) : IsProperMap a.punctured := by
  have h := (a.param.continuous.isProperMap.restrictPreimage marksᶜ).comp
    a.puncturedDomain.isProperMap
  exact h

/-- The two approaches to a common puncture remain two ends of an embedded
open interval. No injectivity at both filled endpoints is assumed. -/
theorem ProperArc.punctured_isClosedEmbedding (a : ProperArc) :
    IsClosedEmbedding a.punctured :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap a.punctured.continuous
    a.punctured_injective a.punctured_isProperMap.isClosedMap

theorem ProperArc.ends (a : ProperArc) : a.toArc.ends = {a.first, a.last} := by
  by_cases he : a.first = a.last
  · have hc := (a.circle he).endpoints
    change endpoints a.carrier = _
    simpa only [ProperArc.circle, he, Finset.pair_eq_singleton] using hc
  · exact (a.segment he).endpoints

theorem ProperHomotopy.unmarked_iff {a b : ProperArc} (H : ProperHomotopy a b)
    (st : unitInterval × unitInterval) :
    H.map st ∉ marks ↔ st.1 ≠ 0 ∧ st.1 ≠ 1 := by
  constructor
  · intro hm
    constructor
    · intro hs
      have he : H.map st = mark a.first := by
        simpa only [← hs, Prod.mk.eta] using H.start st.2
      exact hm (he ▸ Set.mem_range_self a.first)
    · intro hs
      have he : H.map st = mark a.last := by
        simpa only [← hs, Prod.mk.eta] using H.finish st.2
      exact hm (he ▸ Set.mem_range_self a.last)
  · exact fun hs ↦ H.avoids st.1 st.2 hs.1 hs.2

def ProperHomotopy.puncturedDomain {a b : ProperArc} (H : ProperHomotopy a b) :
    OpenParameter × unitInterval ≃ₜ (H.map ⁻¹' marksᶜ) where
  toFun st := ⟨(st.1.1, st.2), H.avoids _ _ st.1.2.1 st.1.2.2⟩
  invFun st := (⟨st.1.1, (H.unmarked_iff st.1).mp st.2⟩, st.1.2)
  left_inv _st := rfl
  right_inv _st := rfl
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _
  continuous_invFun :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)

theorem ProperHomotopy.punctured_isProperMap {a b : ProperArc}
    (H : ProperHomotopy a b) : IsProperMap H.punctured := by
  have h := (H.map.continuous.isProperMap.restrictPreimage marksᶜ).comp
    H.puncturedDomain.isProperMap
  exact h

theorem ProperHomotopy.punctured_source {a b : ProperArc} (H : ProperHomotopy a b)
    (s : OpenParameter) : H.punctured (s, 0) = a.punctured s :=
  Subtype.ext (H.source s.1)

theorem ProperHomotopy.punctured_target {a b : ProperArc} (H : ProperHomotopy a b)
    (s : OpenParameter) : H.punctured (s, 1) = b.punctured s :=
  Subtype.ext (H.target s.1)

end Topo.MarkedSphere.JointMinimalPosition
