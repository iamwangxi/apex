import Topo.HatcherSurgeryConcreteArcs

/-! A complete concrete certificate on the marked sphere. The general
Hatcher push-off theorem is not inferred from this singleton example. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.MarkedSphere.HatcherSurgery.Concrete
open ClassicalInputs FiniteSurgeryChain JointMinimalPosition Complex.FiniteSurgeryChain
local instance (priority := 10000) : DecidableEq Vertex := Classical.decEq Vertex

theorem segment_hits_loop {Z : Set Space} (w : SegmentWitness Z)
    (hf : w.first = 1) (hl : w.last = 2) :
    (Topo.RealRibbon.Examples.loopArc.interior ∩ (Z \ marks)).Nonempty := by
  let h : unitInterval → ℝ := Topo.RealRibbon.Examples.height ∘ w.param
  have h0 : h 0 = 1 := by
    dsimp [h]
    rw [w.start, hf]
    norm_num [Topo.RealRibbon.Examples.height, mark, markVector, PiLp.single_apply]
  have h1 : h 1 = -3 := by
    dsimp [h]
    rw [w.finish, hl]
    norm_num [Topo.RealRibbon.Examples.height, mark, markVector, PiLp.single_apply]
  obtain ⟨t, ht⟩ := intermediate_value_univ (1 : unitInterval) 0
    (Topo.RealRibbon.Examples.height_continuous.comp w.continuous)
    (show (0 : ℝ) ∈ Set.Icc (h 1) (h 0) by rw [h0, h1]; norm_num)
  have ht0 : t ≠ 0 := by intro he; rw [he] at ht; change h 0 = 0 at ht; linarith
  have ht1 : t ≠ 1 := by intro he; rw [he] at ht; change h 1 = 0 at ht; linarith
  have hm := w.avoids t ht0 ht1
  refine ⟨w.param t, ⟨?_, hm⟩, w.image.subset (Set.mem_range_self t), hm⟩
  change w.param t ∈ Set.range Topo.RealRibbon.Examples.loopParam
  rw [Topo.RealRibbon.Examples.loop_range_height]
  exact ht

theorem old_not_disjointable_base (c2a : JordanSchoenflies) (c2b : ArcNonseparation) :
    ¬ InteriorDisjoint (classOf (old c2a)) (classOf (base c2b)) := by
  rintro ⟨a, b, ha, hb, hd⟩
  obtain ⟨H, hH⟩ := (classOf_eq_iff (old c2a) a).mp ha.symm
  let h := isotopySlice H 1
  have he := congrArg Vertex.ends hb
  change b.1.ends = betaArc.ends at he
  have hn : ¬ b.1.Loop := by
    intro hh
    change b.1.ends.card = 1 at hh
    rw [he, beta_ends, Finset.card_pair (by decide)] at hh
    omega
  obtain ⟨bw⟩ := b.1.nonloop_iff_segment.mp hn
  obtain ⟨bw', hf, hl⟩ := betaWitness.align bw he.symm
  let γ := b.1.map h.symm
  let ww : SegmentWitness γ.1 := bw'.map h.symm
  obtain ⟨x, hxold, hxγ⟩ := segment_hits_loop ww hf.symm hl.symm
  have hxa : h.1 x ∈ a.1.interior := by
    refine ⟨hH ▸ (show h.1 x ∈ h.1 '' (old c2a).1.1 from ⟨x, hxold.1, rfl⟩), ?_⟩
    exact fun hm ↦ hxold.2 ((h.mem_marks x).mp hm)
  have hxb : h.1 x ∈ b.1.interior := by
    change x ∈ (b.1.map h.symm).interior at hxγ
    rw [← b.1.map_interior h.symm] at hxγ
    obtain ⟨y, hy, hyx⟩ := hxγ
    have hxy : h.1 x = y := by rw [← hyx]; exact h.1.apply_symm_apply y
    exact hxy.symm ▸ hy
  exact Set.disjoint_left.mp hd hxa hxb

theorem old_rank_positive (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (hc : BigonCriterion) (hs : BigonSurgeryWithSpectators)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation) :
    0 < crossingRank ht hg (base c2b) (classOf (old c2a)) := by
  apply Nat.pos_of_ne_zero
  intro hz
  have he := (crossingRank_zero_iff ht hg hc hs (base c2b) _).mp hz
  have hi : InteriorDisjoint (classOf (base c2b)) (classOf (old c2a)) := by
    apply (edge_iff_interiorDisjoint (old_ne_base c2a c2b).symm).mp
    convert he using 1; ext v; simp
  exact old_not_disjointable_base c2a c2b hi.symm

theorem candidate_ne_old (c2a : JordanSchoenflies) (c2b : ArcNonseparation) :
    classOf (candidate c2b) ≠ classOf (old c2a) := by
  intro h
  have he := congrArg (fun v : Vertex ↦ v.ends.card) h
  change quarterArc.ends.card = Topo.RealRibbon.Examples.loopArc.ends.card at he
  rw [quarter_ends, Topo.RealRibbon.Examples.loop_ends, Finset.card_pair (by decide)] at he
  simp only [Finset.card_singleton] at he
  omega

theorem candidate_old_face (c2a : JordanSchoenflies) (c2b : ArcNonseparation) :
    {classOf (candidate c2b), classOf (old c2a)} ∈ A.faces := by
  convert (edge_iff_interiorDisjoint (candidate_ne_old c2a c2b)).mpr
    ⟨candidate c2b, old c2a, rfl, rfl, candidate_disjoint_old c2a c2b⟩ using 1
  ext v
  simp

def sourceComplex (c2a : JordanSchoenflies) : Complex Vertex :=
  Complex.pointComplex (classOf (old c2a))

theorem sourceComplex_finite (c2a : JordanSchoenflies) : (sourceComplex c2a).faces.Finite := by
  have he : (sourceComplex c2a).faces =
      (↑({classOf (old c2a)} : Finset Vertex).powerset : Set (Finset Vertex)) := by
    ext t
    change (t ⊆ {classOf (old c2a)}) ↔ t ∈ ({classOf (old c2a)} : Finset Vertex).powerset
    exact Finset.mem_powerset.symm
  rw [he]
  exact Finset.finite_toSet _

def inclusionMap (c2a : JordanSchoenflies) : VertexMap (sourceComplex c2a) A :=
  VertexMap.ofInclusion (fun _ ht ↦ A.downward ht (singleton_face _))

def concreteSurgeryStep (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (hc : BigonCriterion) (hs : BigonSurgeryWithSpectators)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation) :
    SurgeryStep ht hg (base c2b) (sourceComplex c2a) (sourceComplex_finite c2a)
      (inclusionMap c2a) where
  source := classOf (old c2a)
  replacement := classOf (candidate c2b)
  source_used := (mem_finiteLabels_iff _ _ _).mpr (Finset.Subset.refl _)
  lower := by
    change crossingRank ht hg (base c2b) (classOf (candidate c2b)) <
      crossingRank ht hg (base c2b) (classOf (old c2a))
    rw [candidate_rank_zero ht hg c2b]
    exact old_rank_positive ht hg hc hs c2a c2b
  joined t ht hu := by
    have he : t = {classOf (old c2a)} :=
      Finset.Subset.antisymm ht (Finset.singleton_subset_iff.mpr hu)
    subst t
    simpa only [inclusionMap, VertexMap.ofInclusion, Finset.image_id] using
      candidate_old_face c2a c2b

end Topo.MarkedSphere.HatcherSurgery.Concrete
