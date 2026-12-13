import Topo.ArcSurgerySideCornerSeam

/-! Variable positive thickness preserves actual band geometry. Uniform
thinning keeps a complete bottom interval inside any prescribed tube. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.Thin
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery

def depthMap (h : C(unitInterval, unitInterval)) : C(Rectangle, Rectangle) :=
  ⟨fun p ↦ (p.1, affI 0 (h p.1) p.2), by
    apply Continuous.prodMk
    · exact continuous_fst
    · apply Continuous.subtype_mk
      simp only [affI_val, Set.Icc.coe_zero, mul_zero, zero_add]
      exact (continuous_subtype_val.comp continuous_snd).mul
        (continuous_subtype_val.comp (h.continuous.comp continuous_fst))⟩

def chart (f : C(Rectangle, Space)) (h : C(unitInterval, unitInterval)) : C(Rectangle, Space) :=
  f.comp (depthMap h)

@[simp] theorem depthMap_base (h : C(unitInterval, unitInterval)) (u : unitInterval) :
    depthMap h (u, 0) = (u, 0) := by
  change (u, affI 0 (h u) 0) = (u, 0)
  rw [affI_zero]

@[simp] theorem chart_base (f : C(Rectangle, Space)) (h : C(unitInterval, unitInterval))
    (u : unitInterval) : chart f h (u, 0) = f (u, 0) := by
  change f (depthMap h (u, 0)) = _
  rw [depthMap_base]

theorem depthMap_injective {h : C(unitInterval, unitInterval)} (hp : ∀ u, 0 < h u) :
    Function.Injective (depthMap h) := by
  intro p q he
  have hfirst := congrArg (fun r : Rectangle ↦ r.1) he
  have hu : p.1 = q.1 := hfirst
  have hd := congrArg (fun r : Rectangle ↦ r.2) he
  change affI 0 (h p.1) p.2 = affI 0 (h q.1) q.2 at hd
  rw [hu] at hd
  exact Prod.ext hu (affI_injective (hp q.1) hd)

theorem chart_injective {f : C(Rectangle, Space)} (hf : Function.Injective f)
    {h : C(unitInterval, unitInterval)} (hp : ∀ u, 0 < h u) : Function.Injective (chart f h) :=
  hf.comp (depthMap_injective hp)

theorem chart_range_subset (f : C(Rectangle, Space)) (h : C(unitInterval, unitInterval)) :
    Set.range (chart f h) ⊆ Set.range f := by
  rintro y ⟨p, rfl⟩
  exact Set.mem_range_self (depthMap h p)

theorem depthMap_bottom {h : C(unitInterval, unitInterval)} (hp : ∀ u, 0 < h u)
    (p : Rectangle) : depthMap h p ∈ RectSeam.bottom ↔ p ∈ RectSeam.bottom := by
  simp only [RectSeam.bottom, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and]
  change affI 0 (h p.1) p.2 = 0 ↔ p.2 = 0
  constructor
  · intro he
    exact affI_injective (hp p.1) (he.trans (affI_zero 0 (h p.1)).symm)
  · intro he
    rw [he, affI_zero]

theorem chart_normal_range (f : C(Rectangle, Space)) (h : C(unitInterval, unitInterval))
    (hp : ∀ u, 0 < h u) (c : unitInterval) :
    Set.range (RectSeam.fiber (chart f h) c) =
      RectSeam.fiber f c '' Set.Icc (0 : unitInterval) (h c) := by
  apply Set.Subset.antisymm
  · rintro y ⟨d, rfl⟩
    exact ⟨affI 0 (h c) d, affI_mem_Icc (hp c).le d, rfl⟩
  · rintro y ⟨d, hd, rfl⟩
    obtain ⟨e, he⟩ := affI_surj (hp c) hd
    exact ⟨e, by change f (c, affI 0 (h c) e) = f (c, d); rw [he]⟩

/-- A thin band meets an original normal exactly in its shortened normal. -/
theorem chart_meets_normal {f : C(Rectangle, Space)} (hf : Function.Injective f)
    (h : C(unitInterval, unitInterval)) (c : unitInterval) :
    Set.range (chart f h) ∩ Set.range (RectSeam.fiber f c) =
      Set.range (RectSeam.fiber (chart f h) c) := by
  apply Set.Subset.antisymm
  · rintro y ⟨⟨p, hp⟩, ⟨d, hd⟩⟩
    have he : depthMap h p = (c, d) := hf (hp.trans hd.symm)
    have hu : p.1 = c := congrArg Prod.fst he
    refine ⟨p.2, ?_⟩
    change f (c, affI 0 (h c) p.2) = y
    change f (p.1, affI 0 (h p.1) p.2) = y at hp
    simpa only [hu] using hp
  · rintro y ⟨d, rfl⟩
    exact ⟨Set.mem_range_self (c, d), ⟨affI 0 (h c) d, rfl⟩⟩

/-- The compact complete bottom, not just one endpoint, has a uniform
positive depth bound inside the prescribed open tube. -/
theorem exists_depth_bound (f : C(Rectangle, Space)) {O : Set Space} (hO : IsOpen O)
    (hbase : f '' RectSeam.bottom ⊆ O) :
    ∃ ε : unitInterval, 0 < ε ∧ ∀ p : Rectangle, p.2 ≤ ε → f p ∈ O := by
  have h0 : (Set.univ : Set unitInterval) ×ˢ {0} ⊆ f ⁻¹' O := by
    rintro ⟨u, d⟩ ⟨_, hd⟩
    obtain rfl := Set.mem_singleton_iff.mp hd
    exact hbase ⟨(u, 0), ⟨Set.mem_univ _, rfl⟩, rfl⟩
  obtain ⟨V, W, _, hW, hUV, h0W, hVW⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton (hO.preimage f.continuous) h0
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW 0 (h0W (Set.mem_singleton _))
  let ε : unitInterval := ⟨min (r / 2) (1 / 2),
    (lt_min (by linarith) (by norm_num)).le, (min_le_right _ _).trans (by norm_num)⟩
  have hε : 0 < ε := by
    change (0 : ℝ) < min (r / 2) (1 / 2)
    exact lt_min (by linarith) (by norm_num)
  refine ⟨ε, hε, ?_⟩
  intro p hp
  have hdW : p.2 ∈ W := by
    apply hball
    rw [Metric.mem_ball, Subtype.dist_eq]
    change dist (p.2 : ℝ) 0 < r
    rw [Real.dist_eq, sub_zero, abs_of_nonneg p.2.2.1]
    have hp' : (p.2 : ℝ) ≤ min (r / 2) (1 / 2) := hp
    exact hp'.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  exact hVW ⟨hUV (Set.mem_univ p.1), hdW⟩

theorem chart_in_tube (f : C(Rectangle, Space)) (h : C(unitInterval, unitInterval))
    {ε : unitInterval} {O : Set Space} (hb : ∀ p : Rectangle, p.2 ≤ ε → f p ∈ O)
    (hh : ∀ u, h u ≤ ε) : Set.range (chart f h) ⊆ O := by
  rintro y ⟨p, rfl⟩
  apply hb
  exact (affI_mem_Icc (h p.1).2.1 p.2).2.trans (hh p.1)

variable {β : Arc} {w : SegmentWitness β.1} {a : ProperArc} {D : CutData w a}

/-- Variable thickness retains every physical raw/old field of the band. -/
def data {s t : unitInterval} (B : PositiveBands.Data D s t)
    (h : C(unitInterval, unitInterval)) (hp : ∀ u, 0 < h u) : PositiveBands.Data D s t where
  map := chart B.map h
  injective := chart_injective B.injective hp
  base u := (chart_base B.map h u).trans (B.base u)
  raw_exact := by
    apply Set.Subset.antisymm
    · rintro y ⟨hyr, hy⟩
      exact B.raw_exact ▸ ⟨hyr, chart_range_subset B.map h hy⟩
    · intro y hy
      have hB : y ∈ D.raw.carrier ∩ Set.range B.map := B.raw_exact.symm ▸ hy
      obtain ⟨p, hpB, hpy⟩ := B.raw_bottom hB
      have hd : p.2 = 0 := hpB.2
      have he : depthMap h p = p := by
        apply Prod.ext
        · rfl
        · change affI 0 (h p.1) p.2 = p.2
          rw [hd, affI_zero]
      exact ⟨hB.1, ⟨p, by change B.map (depthMap h p) = y; rw [he]; exact hpy⟩⟩
  raw_bottom := by
    rintro y ⟨hyr, p, hpy⟩
    obtain ⟨q, hq, hqy⟩ := B.raw_bottom ⟨hyr, ⟨depthMap h p, hpy⟩⟩
    have he : q = depthMap h p := B.injective (hqy.trans hpy.symm)
    have hd : depthMap h p ∈ RectSeam.bottom := he ▸ hq
    exact ⟨p, (depthMap_bottom hp p).mp hd, hpy⟩
  old_off_bottom := by
    apply Set.disjoint_left.mpr
    rintro y hyA ⟨p, hpB, hpy⟩
    have hd : (depthMap h p).2 ≠ 0 := by
      intro he
      exact hpB ((depthMap_bottom hp p).mp ⟨Set.mem_univ _, he⟩).2
    exact Set.disjoint_left.mp B.old_off_bottom hyA ⟨depthMap h p, hd, hpy⟩

end Topo.MarkedSphere.ArcSurgeryTaskSide.Thin
