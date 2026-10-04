import Topo.JointMinimalPositionProperArcs

/-! The precise new textbook input. This is a proposition, without a supplied
proof. Its statement concerns proper homotopy and actual transverse crossings;
it mentions no arc complex, discrete rank, or topological contraction. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.MarkedSphere.JointMinimalPosition
open ClassicalInputs

/-- Nullhomotopy into the common endpoint, with all other punctures removed.
The endpoint itself is allowed in intermediate interiors for this test only. -/
structure ArcNullHomotopy (a : ProperArc) where
  same_end : a.first = a.last
  map : C(unitInterval × unitInterval, Space)
  source : ∀ s, map (s, 0) = a.param s
  target : ∀ s, map (s, 1) = mark a.first
  start : ∀ t, map (0, t) = mark a.first
  finish : ∀ t, map (1, t) = mark a.first
  avoids : ∀ s t, map (s, t) ∉ marks \ {mark a.first}

def HomotopicallyEssential (a : ProperArc) : Prop := ¬ Nonempty (ArcNullHomotopy a)

def ArcNullHomotopy.circleMap {a : ProperArc} (H : ArcNullHomotopy a) :
    Circle × unitInterval → Space := fun zt ↦ H.map (circleSection zt.1, zt.2)

theorem ArcNullHomotopy.circleMap_cut {a : ProperArc} (H : ArcNullHomotopy a)
    (s t : unitInterval) : H.circleMap (circleCut s, t) = H.map (s, t) := by
  by_cases hs : s = 1
  · subst s
    simp [ArcNullHomotopy.circleMap, H.start, H.finish]
  · simp only [ArcNullHomotopy.circleMap, circleSection_cut hs]

theorem ArcNullHomotopy.circleMap_continuous {a : ProperArc} (H : ArcNullHomotopy a) :
    Continuous H.circleMap := by
  let q : unitInterval × unitInterval → Circle × unitInterval := fun st ↦ (circleCut st.1, st.2)
  have hc : Continuous q := (circleCut_continuous.comp continuous_fst).prodMk continuous_snd
  have hsurj : Function.Surjective q := fun zt ↦
    ⟨(circleSection zt.1, zt.2), Prod.ext (circleCut_section _) rfl⟩
  have hquot := hc.isClosedMap.isQuotientMap hc hsurj
  apply hquot.continuous_iff.mpr
  have hf : H.circleMap ∘ q = H.map := by
    funext st
    exact H.circleMap_cut st.1 st.2
  rw [hf]
  exact H.map.continuous

theorem ArcNullHomotopy.toBasedCircleNull {a : ProperArc} (H : ArcNullHomotopy a) :
    BasedCircleNullhomotopy (a.circle H.same_end) := by
  refine ⟨⟨H.circleMap, H.circleMap_continuous⟩, ?_, ?_, ?_, ?_⟩
  · exact fun z ↦ H.source (circleSection z)
  · intro z
    exact (H.target (circleSection z)).trans (a.circle H.same_end).based.symm
  · intro t
    change H.map (circleSection 1, t) = (a.circle H.same_end).param 1
    rw [circleSection_one]
    exact (H.start t).trans (a.circle H.same_end).based.symm
  · exact fun z t ↦ H.avoids (circleSection z) t

/-- The original disc-based essentiality supplies exactly the source
essentiality needed by the textbook theorem, including based circles. -/
theorem homotopicallyEssential_of_essential (cl : BasedLoopIsotopySplit)
    (a : ProperArc) (he : Essential a.carrier) : HomotopicallyEssential a := by
  rintro ⟨H⟩
  exact he (cl.zero_disk a.carrier (a.circle H.same_end) H.toBasedCircleNull)

/-- Finite transverse intersections expressed on filled carriers. Each
intersection has the same actual closed-square chart used by the project. -/
def FiniteTransverse (a b : ProperArc) : Prop :=
  ((a.carrier \ marks) ∩ (b.carrier \ marks)).Finite ∧
    ∀ x ∈ (a.carrier \ marks) ∩ (b.carrier \ marks),
      ∃ c : Rectangle → Space, IsClosedEmbedding c ∧ c (mid, mid) = x ∧
        Disjoint (Set.range c) marks ∧
        a.carrier ∩ Set.range c = Set.range (fun t ↦ c (t, mid)) ∧
        b.carrier ∩ Set.range c = Set.range (fun t ↦ c (mid, t))

def properCrossingCount (a b : ProperArc) : ℕ :=
  ((a.carrier \ marks) ∩ (b.carrier \ marks)).ncard

theorem finiteTransverse_iff (a b : ProperArc) :
    FiniteTransverse a b ↔ FiniteCrossings a.toArc b.toArc := Iff.rfl

theorem properCrossingCount_eq (a b : ProperArc) :
    properCrossingCount a b = crossingCount a.toArc b.toArc := rfl

/-- Farb--Margalit, Theorem 1.2 (p.21), Proposition 1.3 (p.24),
Corollary 1.9 and the following simultaneous-position paragraph (p.33),
with the proper-arc extension in section 1.2.7 (pp.35--36).

Specialization: the six-punctured sphere, with its ends filled by the six
labelled points. Distinct unoriented proper homotopy classes have one finite
transverse family minimizing EVERY pair against all transverse competitors.
The source arcs need not be disjoint. Equal ends are explicitly permitted.

This is the only new geometric input; no proof of this proposition is provided.
It is stronger than the zero-intersection bigon criterion. -/
def FiniteSimultaneousMinimalPosition : Prop :=
  ∀ (E : Type) [Fintype E] (a : E → ProperArc),
    (∀ e, HomotopicallyEssential (a e)) →
    (∀ e f, e ≠ f → ¬ ProperlyHomotopic (a e).carrier (a f).carrier) →
    ∃ b : E → ProperArc,
      (∀ e, ProperlyHomotopic (a e).carrier (b e).carrier) ∧
      (∀ e f, e ≠ f → FiniteTransverse (b e) (b f)) ∧
      ∀ e f, e ≠ f → ∀ c d : ProperArc,
        ProperlyHomotopic (a e).carrier c.carrier →
        ProperlyHomotopic (a f).carrier d.carrier →
        FiniteTransverse c d →
        properCrossingCount (b e) (b f) ≤ properCrossingCount c d

end Topo.MarkedSphere.JointMinimalPosition
