import Topo.LoopCircleCoordinates
import Topo.RibbonLoopWalk

/-! Order the actual central band inside an embedded based circle. The cut
circle coordinate is continuous because the band never meets the marked center. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.LoopPaths
open MarkedSphere ClassicalInputs RealRibbon

def orient (b : Bool) (t : unitInterval) : unitInterval :=
  if b then unitInterval.symm t else t

theorem orient_continuous (b : Bool) : Continuous (orient b) := by
  cases b
  · exact continuous_id
  · exact unitInterval.continuous_symm

theorem orient_involutive (b : Bool) : Function.Involutive (orient b) := by
  intro t
  cases b <;> simp [orient]

end Topo.LoopPaths

namespace Topo.MarkedSphere

def CircleWitness.chart {Z : Set Space} (w : CircleWitness Z) : Circle ≃ₜ Z :=
  w.isClosedEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr w.image)

@[simp] theorem CircleWitness.chart_coe {Z : Set Space} (w : CircleWitness Z) (z : Circle) :
    (w.chart z).1 = w.param z := rfl

end Topo.MarkedSphere

namespace Topo.ClassicalInputs.RegularNeighborhood
open MarkedSphere RealRibbon Topo.LoopPaths

variable {E : Type} [Fintype E] {G : ArcSystem E}
  (N : RegularNeighborhood G) [Subsingleton G.Vertex] (v : G.Vertex)

theorem center_mem_arc (e : E) (t : unitInterval) : N.band e (t, mid) ∈ (G.arc e).1 := by
  have h : N.band e (t, mid) ∈ Set.range (fun s ↦ N.band e (s, mid)) := ⟨t, rfl⟩
  rw [← N.core e] at h
  exact h.1

theorem center_not_vertex_interior (e : E) (t : unitInterval) :
    N.band e (t, mid) ∉ interior (Set.range (N.vertexDisk v)) := by
  have h : N.band e (t, mid) ∈ Set.range (fun s ↦ N.band e (s, mid)) := ⟨t, rfl⟩
  rw [← N.core e] at h
  exact fun hi ↦ h.2 (Set.mem_iUnion.mpr ⟨v, hi⟩)

theorem vertex_center_interior : mark v.1 ∈ interior (Set.range (N.vertexDisk v)) := by
  rw [← N.vertex_inside]
  exact ⟨discCenter, by simp [discInside, discCenter], N.vertex_center v⟩

theorem center_not_base (e : E) (t : unitInterval) : N.band e (t, mid) ≠ mark v.1 := by
  intro he
  exact N.center_not_vertex_interior v e t (he.symm ▸ N.vertex_center_interior v)

theorem center_endpoints_disk (e : E) :
    N.band e (0, mid) ∈ Set.range (N.vertexDisk v) ∧
      N.band e (1, mid) ∈ Set.range (N.vertexDisk v) := by
  have ht : N.tail e = v := Subsingleton.elim _ _
  have hh : N.head e = v := Subsingleton.elim _ _
  constructor
  · have h : N.band e (0, mid) ∈ Set.range (N.band e) ∩ Set.range (N.vertexDisk v) := by
      rw [N.attach e v]
      left
      simp only [ht, ↓reduceIte]
      exact Set.mem_range_self mid
    exact h.2
  · have h : N.band e (1, mid) ∈ Set.range (N.band e) ∩ Set.range (N.vertexDisk v) := by
      rw [N.attach e v]
      right
      simp only [hh, ↓reduceIte]
      exact Set.mem_range_self mid
    exact h.2

include N in
theorem circle_base (e : E) (w : CircleWitness (G.arc e).1) : w.base = v.1 := by
  have hs : (G.arc e).ends = {v.1} := by
    rw [N.ends e, Subsingleton.elim (N.tail e) v, Subsingleton.elim (N.head e) v]
    simp
  have hw : (G.arc e).ends = {w.base} := w.endpoints
  exact Finset.singleton_inj.mp (hw.symm.trans hs)

def bandCircle (e : E) (w : CircleWitness (G.arc e).1) : C(unitInterval, Circle) :=
  ⟨fun t ↦ w.chart.symm ⟨N.band e (t, mid), N.center_mem_arc e t⟩,
    w.chart.symm.continuous.comp
      (((N.band_embedding e).continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk
        (N.center_mem_arc e))⟩

@[simp] theorem bandCircle_param (e : E) (w : CircleWitness (G.arc e).1) (t : unitInterval) :
    w.param (N.bandCircle e w t) = N.band e (t, mid) := by
  change (w.chart (w.chart.symm _)).1 = _
  rw [Homeomorph.apply_symm_apply]

include v in
theorem bandCircle_not_one (e : E) (w : CircleWitness (G.arc e).1) (t : unitInterval) :
    N.bandCircle e w t ≠ 1 := by
  intro h
  have hb : N.band e (t, mid) = mark v.1 := by
    rw [← N.bandCircle_param e w t, h, w.based, N.circle_base v e w]
  exact N.center_not_base v e t hb

def bandTime (e : E) (w : CircleWitness (G.arc e).1) : C(unitInterval, unitInterval) :=
  ⟨fun t ↦ circleSection (N.bandCircle e w t),
    continuous_iff_continuousAt.mpr fun t ↦
      (circleSection_continuousAt (N.bandCircle_not_one v e w t)).comp
        (N.bandCircle e w).continuous.continuousAt⟩

theorem bandTime_param (e : E) (w : CircleWitness (G.arc e).1) (t : unitInterval) :
    w.param (circleCut (N.bandTime v e w t)) = N.band e (t, mid) := by
  simp only [bandTime, ContinuousMap.coe_mk, circleCut_section, N.bandCircle_param]

theorem bandTime_injective (e : E) (w : CircleWitness (G.arc e).1) :
    Function.Injective (N.bandTime v e w) := by
  intro s t h
  have he := congrArg (fun u ↦ w.param (circleCut u)) h
  rw [N.bandTime_param, N.bandTime_param] at he
  exact congrArg Prod.fst ((N.band_embedding e).injective he)

structure OrderedBand (e : E) (w : CircleWitness (G.arc e).1) where
  direction : Bool
  time : C(unitInterval, unitInterval)
  strictMono : StrictMono time
  inside : ∀ t, 0 < time t ∧ time t < 1
  param : ∀ t, w.param (circleCut (time t)) = N.band e (orient direction t, mid)

def OrderedBand.reversed {e : E} {w : CircleWitness (G.arc e).1} (O : OrderedBand N e w) :
    OrderedBand N e w.reverse where
  direction := !O.direction
  time := ⟨fun t ↦ unitInterval.symm (O.time (unitInterval.symm t)),
    unitInterval.continuous_symm.comp (O.time.continuous.comp unitInterval.continuous_symm)⟩
  strictMono := by
    intro s t hst
    have hi : unitInterval.symm t < unitInterval.symm s := by
      change (1 - (t : ℝ)) < 1 - (s : ℝ)
      change (s : ℝ) < t at hst
      linarith
    have hm := O.strictMono hi
    change (O.time (unitInterval.symm t) : ℝ) < O.time (unitInterval.symm s) at hm
    change (1 - (O.time (unitInterval.symm s) : ℝ)) < 1 - (O.time (unitInterval.symm t) : ℝ)
    linarith
  inside := by
    intro t
    have hlo : (0 : ℝ) < (O.time (unitInterval.symm t) : ℝ) := (O.inside _).1
    have hhi : (O.time (unitInterval.symm t) : ℝ) < 1 := (O.inside _).2
    constructor
    · change (0 : ℝ) < 1 - (O.time (unitInterval.symm t) : ℝ)
      linarith
    · change (1 - (O.time (unitInterval.symm t) : ℝ)) < 1
      linarith
  param := by
    intro t
    simp only [CircleWitness.reverse, ContinuousMap.coe_mk, circleCut_symm, inv_inv]
    rw [O.param]
    cases O.direction <;> simp [orient]

include v in
theorem orderedBand_exists (e : E) (w : CircleWitness (G.arc e).1) :
    Nonempty (OrderedBand N e w) := by
  let T := N.bandTime v e w
  have hi (t : unitInterval) : 0 < T t ∧ T t < 1 :=
    ⟨circleSection_pos (N.bandCircle_not_one v e w t), circleSection_lt_one _⟩
  rcases T.continuous.strictMono_of_inj_boundedOrder' (N.bandTime_injective v e w) with hm | ha
  · exact ⟨⟨false, T, hm, hi, N.bandTime_param v e w⟩⟩
  · let S : C(unitInterval, unitInterval) :=
      ⟨fun t ↦ T (unitInterval.symm t), T.continuous.comp unitInterval.continuous_symm⟩
    have hs : StrictMono S := by
      intro s t hst
      apply ha
      change (1 - (t : ℝ)) < 1 - (s : ℝ)
      change (s : ℝ) < t at hst
      linarith
    exact ⟨⟨true, S, hs, fun t ↦ hi _, fun t ↦ N.bandTime_param v e w _⟩⟩

theorem cut_outside_ordered_band_in_disk (e : E) (w : CircleWitness (G.arc e).1)
    (O : OrderedBand N e w) (s : unitInterval) (hs : s ≤ O.time 0 ∨ O.time 1 ≤ s) :
    w.param (circleCut s) ∈ Set.range (N.vertexDisk v) := by
  by_contra hD
  have hs0 : s ≠ 0 := by
    intro h
    subst s
    apply hD
    rw [circleCut_zero, w.based, N.circle_base v e w]
    exact ⟨discCenter, N.vertex_center v⟩
  have hs1 : s ≠ 1 := by
    intro h
    subst s
    apply hD
    rw [circleCut_one, w.based, N.circle_base v e w]
    exact ⟨discCenter, N.vertex_center v⟩
  have hcore : w.param (circleCut s) ∈ Set.range (fun t ↦ N.band e (t, mid)) := by
    rw [← N.core e]
    refine ⟨w.image.subset (Set.mem_range_self _), ?_⟩
    intro h
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp h
    exact hD (by simpa only [Subsingleton.elim u v] using interior_subset hu)
  obtain ⟨t, ht⟩ := hcore
  let u := orient O.direction t
  have ht' : N.band e (orient O.direction u, mid) = w.param (circleCut s) := by
    have hOO : orient O.direction u = t := orient_involutive O.direction t
    rw [hOO]
    exact ht
  have hcuts : circleCut (O.time u) = circleCut s := w.injective ((O.param u).trans ht')
  have htime : O.time u = s := by
    have h := congrArg circleSection hcuts
    simpa only [circleSection_cut (ne_of_lt (O.inside u).2), circleSection_cut hs1] using h
  have hu0 : u ≠ 0 := by
    intro h
    apply hD
    rw [← ht', h]
    cases O.direction <;> simp only [orient, Bool.false_eq_true, ↓reduceIte,
      unitInterval.symm_zero] <;> first
      | exact (N.center_endpoints_disk v e).1
      | exact (N.center_endpoints_disk v e).2
  have hu1 : u ≠ 1 := by
    intro h
    apply hD
    rw [← ht', h]
    cases O.direction <;> simp only [orient, Bool.false_eq_true, ↓reduceIte,
      unitInterval.symm_one] <;> first
      | exact (N.center_endpoints_disk v e).1
      | exact (N.center_endpoints_disk v e).2
  have hlow := O.strictMono (lt_of_le_of_ne (by exact bot_le) (Ne.symm hu0))
  have hhigh := O.strictMono (lt_of_le_of_ne (by exact le_top) hu1)
  rw [htime] at hlow hhigh
  exact hs.elim (fun h ↦ (not_lt_of_ge h) hlow) (fun h ↦ (not_lt_of_ge h) hhigh)

end Topo.ClassicalInputs.RegularNeighborhood
