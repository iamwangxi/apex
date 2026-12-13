import Topo.PLBigonSurgerySource
import Topo.PLBigonSurgeryRightArc
import Topo.OpenEdgeCentralChart
import Mathlib.Topology.Order.Compact

/-! Actual embedded-interval tools for completing a single old arc.
Intersecting intervals are joined by taking the last intersection, so the
output remains injective. No arc-existence input is assumed. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryBoundaryArcTools
open ClassicalInputs Topo.PLBigonSurgery

def subarc {X : Type*} [TopologicalSpace X] (f : C(unitInterval, X))
    (s t : unitInterval) : C(unitInterval, X) :=
  ⟨fun u ↦ f (affI s t u), f.continuous.comp (affI_continuous s t)⟩

@[simp] theorem subarc_zero {X : Type*} [TopologicalSpace X]
    (f : C(unitInterval, X)) (s t : unitInterval) : subarc f s t 0 = f s := by
  simp [subarc, affI_zero]

@[simp] theorem subarc_one {X : Type*} [TopologicalSpace X]
    (f : C(unitInterval, X)) (s t : unitInterval) : subarc f s t 1 = f t := by
  simp [subarc, affI_one]

theorem subarc_injective {X : Type*} [TopologicalSpace X]
    {f : C(unitInterval, X)} (hf : Function.Injective f) {s t : unitInterval}
    (hst : s < t) : Function.Injective (subarc f s t) :=
  hf.comp (affI_injective hst)

theorem subarc_range {X : Type*} [TopologicalSpace X]
    (f : C(unitInterval, X)) {s t : unitInterval} (hst : s < t) :
    Set.range (subarc f s t) = f '' Set.Icc s t := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    exact ⟨_, affI_mem_Icc hst.le u, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨v, hv⟩ := affI_surj hst hu
    exact ⟨v, congrArg f hv⟩

theorem subarc_range_subset {X : Type*} [TopologicalSpace X]
    (f : C(unitInterval, X)) (s t : unitInterval) :
    Set.range (subarc f s t) ⊆ Set.range f := by
  rintro _ ⟨u, rfl⟩
  exact Set.mem_range_self _

/-- Join actual embedded intervals, erasing all unnecessary intersections.
The endpoint condition is the only nondegeneracy required. -/
theorem join_arcs {X : Type*} [TopologicalSpace X] [T2Space X]
    {f g : C(unitInterval, X)} (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : f 1 = g 0) (hne : f 0 ≠ g 1) :
    ∃ h : C(unitInterval, X), Function.Injective h ∧ h 0 = f 0 ∧ h 1 = g 1 ∧
      Set.range h ⊆ Set.range f ∪ Set.range g := by
  by_cases hend : g 1 ∈ Set.range f
  · obtain ⟨s, hs⟩ := hend
    have hs0 : 0 < s := unitInterval.pos_iff_ne_zero.mpr (by
      intro he
      exact hne (by simpa [he] using hs))
    refine ⟨subarc f 0 s, subarc_injective hf hs0, by simp, ?_, ?_⟩
    · simpa using hs
    · exact (subarc_range_subset f 0 s).trans Set.subset_union_left
  · let K : Set unitInterval := g ⁻¹' Set.range f
    have hK : IsClosed K := (f.continuous.isClosedEmbedding hf).isClosed_range.preimage
      g.continuous
    have hK0 : (0 : unitInterval) ∈ K := ⟨1, hfg⟩
    obtain ⟨t, htK, htmax⟩ := hK.isCompact.exists_isGreatest ⟨0, hK0⟩
    have ht1 : t < 1 := unitInterval.lt_one_iff_ne_one.mpr (by
      intro he
      exact hend (he ▸ htK))
    obtain ⟨s, hs⟩ := htK
    let q := subarc g t 1
    have hq : Function.Injective q := subarc_injective hg ht1
    by_cases hs0 : s = 0
    · refine ⟨q, hq, ?_, by simp [q], ?_⟩
      · simpa [q, hs0] using hs.symm
      · exact (subarc_range_subset g t 1).trans Set.subset_union_right
    · have hspos : 0 < s := unitInterval.pos_iff_ne_zero.mpr hs0
      let p := subarc f 0 s
      have hp : Function.Injective p := subarc_injective hf hspos
      have hpq : p 1 = q 0 := by simpa [p, q] using hs
      have hmeet : Set.range p ∩ Set.range q = {p 1} := by
        apply Set.Subset.antisymm
        · rintro x ⟨hxP, hxQ⟩
          rw [subarc_range g ht1] at hxQ
          obtain ⟨u, hu, rfl⟩ := hxQ
          have huK : u ∈ K := subarc_range_subset f 0 s hxP
          have hut : u = t := le_antisymm (htmax huK) hu.1
          simpa [p, hut] using hs.symm
        · rintro x (rfl : x = p 1)
          exact ⟨Set.mem_range_self 1, ⟨0, hpq.symm⟩⟩
      obtain ⟨h, hh, hh0, hh1, hhr⟩ := concat_arc hp hq hpq hmeet
      refine ⟨h, hh, by simpa [p] using hh0, by simpa [q] using hh1, ?_⟩
      rw [hhr]
      exact Set.union_subset_union (subarc_range_subset f 0 s) (subarc_range_subset g t 1)

def reverseArc {X : Type*} [TopologicalSpace X] (f : C(unitInterval, X)) :
    C(unitInterval, X) :=
  ⟨fun t ↦ f (unitInterval.symm t), f.continuous.comp unitInterval.continuous_symm⟩

@[simp] theorem reverseArc_zero {X : Type*} [TopologicalSpace X]
    (f : C(unitInterval, X)) : reverseArc f 0 = f 1 := by simp [reverseArc]

@[simp] theorem reverseArc_one {X : Type*} [TopologicalSpace X]
    (f : C(unitInterval, X)) : reverseArc f 1 = f 0 := by simp [reverseArc]

theorem reverseArc_injective {X : Type*} [TopologicalSpace X]
    {f : C(unitInterval, X)} (hf : Function.Injective f) :
    Function.Injective (reverseArc f) := hf.comp unitInterval.symm_bijective.injective

theorem reverseArc_range {X : Type*} [TopologicalSpace X]
    (f : C(unitInterval, X)) : Set.range (reverseArc f) = Set.range f := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    exact Set.mem_range_self _
  · rintro _ ⟨t, rfl⟩
    exact ⟨unitInterval.symm t, by simp [reverseArc]⟩

/-- Small actual straight intervals in the central sphere chart. -/
theorem local_connectors {U : Set Space} (hU : IsOpen U) {x : Space} (hx : x ∈ U) :
    ∃ V : Set Space, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      ∀ y ∈ V, x ≠ y → ∃ f : C(unitInterval, Space), Function.Injective f ∧
        f 0 = x ∧ f 1 = y ∧ Set.range f ⊆ U := by
  let j := Topo.OpenEdgeFlatness.centralChart x
  have hj := Topo.OpenEdgeFlatness.centralChart_openEmbedding x
  have hj0 : j 0 = x := Topo.OpenEdgeFlatness.centralChart_zero x
  have hpre : IsOpen (j ⁻¹' U) := hU.preimage hj.continuous
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hpre 0 (by simpa [hj0] using hx)
  refine ⟨j '' Metric.ball 0 r, hj.isOpenMap _ Metric.isOpen_ball, ?_, ?_, ?_⟩
  · exact ⟨0, by simpa using hr, hj0⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hball hz
  · rintro _ ⟨z, hz, rfl⟩ hne
    have hz0 : z ≠ 0 := by intro he; exact hne (by rw [he, hj0])
    let f : C(unitInterval, Space) :=
      ⟨fun t ↦ j ((t : ℝ) • z), hj.continuous.comp (by fun_prop)⟩
    refine ⟨f, ?_, by simpa [f] using hj0, by simp [f], ?_⟩
    · intro s t h
      exact Subtype.ext ((smul_left_injective ℝ hz0) (hj.injective h))
    · rintro _ ⟨t, rfl⟩
      apply hball
      have hn : ‖(t : ℝ) • z‖ ≤ ‖z‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.2.1]
        exact mul_le_of_le_one_left (norm_nonneg z) t.2.2
      exact mem_ball_zero_iff.mpr (hn.trans_lt (mem_ball_zero_iff.mp hz))

/-- Equality or an exhibited embedded interval inside the region. -/
def ArcReach (U : Set Space) (x y : Space) : Prop :=
  x = y ∨ ∃ f : C(unitInterval, Space), Function.Injective f ∧
    f 0 = x ∧ f 1 = y ∧ Set.range f ⊆ U

theorem ArcReach.symm {U : Set Space} {x y : Space} (h : ArcReach U x y) :
    ArcReach U y x := by
  rcases h with h | ⟨f, hf, h0, h1, hU⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨reverseArc f, reverseArc_injective hf,
      by simpa using h1, by simpa using h0, by rwa [reverseArc_range]⟩

theorem ArcReach.trans {U : Set Space} {x y z : Space}
    (hxy : ArcReach U x y) (hyz : ArcReach U y z) : ArcReach U x z := by
  rcases hxy with rfl | ⟨f, hf, hf0, hf1, hfU⟩
  · exact hyz
  rcases hyz with rfl | ⟨g, hg, hg0, hg1, hgU⟩
  · exact Or.inr ⟨f, hf, hf0, hf1, hfU⟩
  by_cases hxz : x = z
  · exact Or.inl hxz
  obtain ⟨h, hh, hh0, hh1, hhU⟩ := join_arcs hf hg (hf1.trans hg0.symm)
    (by simpa [hf0, hg1] using hxz)
  exact Or.inr ⟨h, hh, hh0.trans hf0, hh1.trans hg1,
    hhU.trans (Set.union_subset hfU hgU)⟩

theorem ArcReach.mem_right {U : Set Space} {x y : Space}
    (h : ArcReach U x y) (hx : x ∈ U) : y ∈ U := by
  rcases h with rfl | ⟨f, _, _, h1, hfU⟩
  · exact hx
  · exact h1 ▸ hfU (Set.mem_range_self 1)

theorem arcReach_isOpen {U : Set Space} (hU : IsOpen U) {x : Space} (hx : x ∈ U) :
    IsOpen {y | ArcReach U x y} := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  intro y hy
  obtain ⟨V, hV, hyV, _, hloc⟩ := local_connectors hU (hy.mem_right hx)
  refine ⟨V, ?_, hV, hyV⟩
  intro z hz
  apply hy.trans
  by_cases he : y = z
  · exact Or.inl he
  · exact Or.inr (hloc z hz he)

theorem arcReach_complement_isOpen {U : Set Space} (hU : IsOpen U) (x : Space) :
    IsOpen (U \ {y | ArcReach U x y}) := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro y ⟨hyU, hyR⟩
  obtain ⟨V, hV, hyV, hVU, hloc⟩ := local_connectors hU hyU
  refine ⟨V, ?_, hV, hyV⟩
  intro z hz
  refine ⟨hVU hz, fun hzR ↦ hyR ?_⟩
  apply hzR.trans
  by_cases he : y = z
  · exact Or.inl he.symm
  · exact ArcReach.symm (Or.inr (hloc z hz he))

/-- Open connected sphere regions contain actual embedded intervals.
This proves the usual arcwise-connectivity fact from local charts and compact
last-intersection trimming; it is not an additional classical input. -/
theorem openArcwiseConnected_proved : OpenArcwiseConnected := by
  intro U hU hc x hx y hy hne
  let R : Set Space := {z | ArcReach U x z}
  have hR : IsOpen R := arcReach_isOpen hU hx
  have hV : IsOpen (U \ R) := arcReach_complement_isOpen hU x
  have hdis : Disjoint R (U \ R) := Set.disjoint_left.mpr (fun _ h hr ↦ hr.2 h)
  have hcover : U ⊆ R ∪ (U \ R) := by
    intro z hz
    by_cases hr : z ∈ R
    · exact Or.inl hr
    · exact Or.inr ⟨hz, hr⟩
  rcases hc.isPreconnected.subset_or_subset hR hV hdis hcover with h | h
  · rcases h hy with he | hf
    · exact False.elim (hne he)
    · exact hf
  · exact False.elim ((h hx).2 (Or.inl rfl))

end Topo.MarkedSphere.ArcSurgeryBoundaryArcTools
