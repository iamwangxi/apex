import Topo.ArcSurgeryConnectionBridge

/-! Genuine transverse square charts at the new bridge crossing. The
connectors are excluded quantitatively from a narrow central square. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery.Connection
open ClassicalInputs Topo.PLBigonSurgery

structure CarrierCrossingChart (Z W : Set Space) (x : Space) where
  map : Rectangle → Space
  embedding : IsClosedEmbedding map
  center : map (mid, mid) = x
  no_marks : Disjoint (Set.range map) marks
  horizontal : Z ∩ Set.range map = Set.range (fun s ↦ map (s, mid))
  vertical : W ∩ Set.range map = Set.range (fun s ↦ map (mid, s))

theorem CarrierCrossingChart.toCrossesAt {Z : Set Space} {a b : Arc} {x : Space}
    (C : CarrierCrossingChart Z b.1 x) {U : Set Space}
    (hCU : Set.range C.map ⊆ U) (he : a.1 ∩ U = Z ∩ U) : CrossesAt a b x := by
  refine ⟨C.map, C.embedding, C.center, C.no_marks, ?_, C.vertical⟩
  rw [← C.horizontal]
  ext y
  constructor
  · rintro ⟨hy, hr⟩
    exact ⟨((Set.ext_iff.mp he y).mp ⟨hy, hCU hr⟩).1, hr⟩
  · rintro ⟨hy, hr⟩
    exact ⟨((Set.ext_iff.mp he y).mpr ⟨hy, hCU hr⟩).1, hr⟩

def rowHeight (positive : Bool) : ℝ := if positive then 1 / 4 else -1 / 4

def bridgeSquareComplex (positive : Bool) (ε : ℝ) (u : Rectangle) : ℂ :=
  ((ε * ((u.1 : ℝ) - 1 / 2) : ℝ) : ℂ) +
    ((rowHeight positive + ε * ((u.2 : ℝ) - 1 / 2) : ℝ) : ℂ) * Complex.I

theorem bridgeSquare_re (positive : Bool) (ε : ℝ) (u : Rectangle) :
    (bridgeSquareComplex positive ε u).re = ε * ((u.1 : ℝ) - 1 / 2) := by
  simp [bridgeSquareComplex]

theorem bridgeSquare_im (positive : Bool) (ε : ℝ) (u : Rectangle) :
    (bridgeSquareComplex positive ε u).im = rowHeight positive + ε * ((u.2 : ℝ) - 1 / 2) := by
  simp [bridgeSquareComplex]

theorem square_coord_bound {ε : ℝ} (hε : 0 ≤ ε) (s : unitInterval) :
    |ε * ((s : ℝ) - 1 / 2)| ≤ ε / 2 := by
  rw [abs_mul, abs_of_nonneg hε]
  have hs : |(s : ℝ) - 1 / 2| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
  nlinarith

theorem bridgeSquare_norm (positive : Bool) {ε : ℝ} (hε : 0 ≤ ε) (u : Rectangle) :
    ‖bridgeSquareComplex positive ε u‖ ≤ 1 / 4 + ε := by
  have hr := square_coord_bound hε u.1
  have hv := square_coord_bound hε u.2
  have hh : |rowHeight positive| = 1 / 4 := by cases positive <;> norm_num [rowHeight]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [bridgeSquare_re, bridgeSquare_im]
  have hi := abs_add_le (rowHeight positive) (ε * ((u.2 : ℝ) - 1 / 2))
  rw [hh] at hi
  linarith

def bridgeSquare (positive : Bool) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 8) :
    C(Rectangle, GenusTwo.Disk) :=
  ⟨fun u ↦ ⟨bridgeSquareComplex positive ε u, by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (bridgeSquare_norm positive hε0 u).trans (by linarith)⟩, by
    apply Continuous.subtype_mk
    unfold bridgeSquareComplex
    fun_prop⟩

theorem bridgeSquare_injective (positive : Bool) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 8) : Function.Injective (bridgeSquare positive ε hε0.le hε1) := by
  intro u v he
  have hre := congrArg (fun z : GenusTwo.Disk ↦ z.1.re) he
  have him := congrArg (fun z : GenusTwo.Disk ↦ z.1.im) he
  change (bridgeSquareComplex positive ε u).re = (bridgeSquareComplex positive ε v).re at hre
  change (bridgeSquareComplex positive ε u).im = (bridgeSquareComplex positive ε v).im at him
  rw [bridgeSquare_re, bridgeSquare_re] at hre
  rw [bridgeSquare_im, bridgeSquare_im] at him
  apply Prod.ext <;> apply Subtype.ext <;> nlinarith

theorem bridgeSquare_center (positive : Bool) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 8) :
    bridgeSquare positive ε hε0 hε1 (mid, mid) = sideRowDisk positive mid := by
  apply Subtype.ext
  apply Complex.ext <;>
    simp [bridgeSquare, bridgeSquare_re, bridgeSquare_im, sideRowDisk,
      sideRowComplex_re, sideRowComplex_im, rowHeight, mid, bridgeSquareComplex, sideRowComplex]

theorem bridgeSquare_dist (positive : Bool) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 8)
    (u : Rectangle) :
    dist (bridgeSquare positive ε hε0 hε1 u) (sideRowDisk positive mid) ≤ ε := by
  rw [Subtype.dist_eq, dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  have hre : ((bridgeSquare positive ε hε0 hε1 u).1 - (sideRowDisk positive mid).1).re =
      ε * ((u.1 : ℝ) - 1 / 2) := by
    simp [bridgeSquare, bridgeSquareComplex, sideRowDisk, sideRowComplex, mid]
  have him : ((bridgeSquare positive ε hε0 hε1 u).1 - (sideRowDisk positive mid).1).im =
      ε * ((u.2 : ℝ) - 1 / 2) := by
    simp [bridgeSquare, bridgeSquareComplex, sideRowDisk, sideRowComplex, mid, rowHeight]
  rw [hre, him]
  linarith [square_coord_bound hε0 u.1, square_coord_bound hε0 u.2]

theorem bridgeSquare_row_mem (positive : Bool) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 8)
    (s : unitInterval) : bridgeSquare positive ε hε0 hε1 (s, mid) ∈
      Set.range (sideRowDisk positive) := by
  let t : unitInterval := ⟨1 / 2 + 2 * ε * ((s : ℝ) - 1 / 2), by
    have hb := square_coord_bound hε0 s
    have ha := (abs_le.mp hb).1
    have hc := (abs_le.mp hb).2
    constructor <;> linarith⟩
  refine ⟨t, ?_⟩
  apply Subtype.ext
  apply Complex.ext
  · change (sideRowComplex positive t).re = (bridgeSquareComplex positive ε (s, mid)).re
    rw [sideRowComplex_re, bridgeSquare_re]
    dsimp [t]
    ring
  · change (sideRowComplex positive t).im = (bridgeSquareComplex positive ε (s, mid)).im
    rw [sideRowComplex_im, bridgeSquare_im]
    simp [mid, rowHeight]

theorem exists_bridge_crossing_chart {β : Arc}
    (F : C(GenusTwo.Disk, Space)) (hFi : Function.Injective F)
    (hFm : Disjoint (Set.range F) marks)
    (hFb : ∀ z, F z ∈ β.1 ↔ z.1.re = 0)
    (positive : Bool) (p q : GenusTwo.Disk)
    (hp : Attachment positive false p) (hq : Attachment positive true q)
    (G : DiskBridge positive p q) {O : Set Space}
    (hO : IsOpen O) (hyO : F (sideRowDisk positive mid) ∈ O) :
    ∃ C : CarrierCrossingChart (Set.range (F.comp G.curve)) β.1
      (F (sideRowDisk positive mid)), Set.range C.map ⊆ O := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp (hO.preimage F.continuous)
    (sideRowDisk positive mid) hyO
  have hpl : p.1.re < 0 := hp.2.2.2
  have hqr : 0 < q.1.re := hq.2.2.2
  let ε : ℝ := min (1 / 8) (min (-p.1.re / 2) (min (q.1.re / 2) (ρ / 2)))
  have hε0 : 0 < ε := lt_min (by norm_num)
    (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have hε1 : ε ≤ 1 / 8 := min_le_left _ _
  have hεp : ε ≤ -p.1.re / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεq : ε ≤ q.1.re / 2 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hερ : ε < ρ := lt_of_le_of_lt ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))) (by linarith)
  let K := bridgeSquare positive ε hε0.le hε1
  let c : Rectangle → Space := F ∘ K
  have hci : Function.Injective c := hFi.comp (bridgeSquare_injective positive hε0 hε1)
  have hcc : Continuous c := F.continuous.comp K.continuous
  have hsub : Set.range c ⊆ Set.range F := Set.range_comp_subset_range _ _
  have hco : Set.range c ⊆ O := by
    rintro z ⟨u, rfl⟩
    apply hball
    exact (bridgeSquare_dist positive hε0.le hε1 u).trans_lt hερ
  have hleft : ∀ s, (diskLine p (sideRowDisk positive 0) s).1.re < -ε := by
    intro s
    apply (convex_halfSpace_re_lt (-ε)).lineMap_mem
      (by change p.1.re < -ε; nlinarith) ?_ s.2
    change (sideRowComplex positive 0).re < -ε
    rw [sideRowComplex_re]
    norm_num
    linarith
  have hright : ∀ s, ε < (diskLine (sideRowDisk positive 1) q s).1.re := by
    intro s
    apply (convex_halfSpace_re_gt ε).lineMap_mem ?_
      (by change ε < q.1.re; nlinarith) s.2
    change ε < (sideRowComplex positive 1).re
    rw [sideRowComplex_re]
    norm_num
    linarith
  have hre_bound : ∀ u, -ε / 2 ≤ (K u).1.re ∧ (K u).1.re ≤ ε / 2 := by
    intro u
    change -ε / 2 ≤ (bridgeSquareComplex positive ε u).re ∧
      (bridgeSquareComplex positive ε u).re ≤ ε / 2
    rw [bridgeSquare_re]
    simpa only [neg_div] using abs_le.mp (square_coord_bound hε0.le u.1)
  have hhor : Set.range (F.comp G.curve) ∩ Set.range c = Set.range (fun s ↦ c (s, mid)) := by
    apply Set.Subset.antisymm
    · rintro z ⟨⟨s, hs⟩, u, hu⟩
      have he : G.curve s = K u := hFi (hs.trans hu.symm)
      have hz : K u ∈ Set.range G.curve := ⟨s, he⟩
      rw [G.range_exact] at hz
      rcases hz with (⟨t, ht⟩ | ⟨t, ht⟩) | ⟨t, ht⟩
      · have h := hleft t
        have hr := (hre_bound u).1
        have hEq := congrArg (fun w : GenusTwo.Disk ↦ w.1.re) ht
        linarith
      · have hiEq := congrArg (fun w : GenusTwo.Disk ↦ w.1.im) ht
        change (sideRowComplex positive t).im = (bridgeSquareComplex positive ε u).im at hiEq
        rw [sideRowComplex_im, bridgeSquare_im] at hiEq
        have hum : u.2 = mid := Subtype.ext (by change (u.2 : ℝ) = 1 / 2; dsimp [rowHeight] at hiEq; nlinarith)
        exact ⟨u.1, by rw [← hu]; cases u; simp_all [hum]⟩
      · have h := hright t
        have hr := (hre_bound u).2
        have hEq := congrArg (fun w : GenusTwo.Disk ↦ w.1.re) ht
        linarith
    · rintro z ⟨s, rfl⟩
      have hz : K (s, mid) ∈ Set.range G.curve := by
        rw [G.range_exact]
        exact Or.inl (Or.inr (bridgeSquare_row_mem positive hε0.le hε1 s))
      obtain ⟨t, ht⟩ := hz
      exact ⟨⟨t, congrArg F ht⟩, ⟨(s, mid), rfl⟩⟩
  have hvert : β.1 ∩ Set.range c = Set.range (fun s ↦ c (mid, s)) := by
    apply Set.Subset.antisymm
    · rintro z ⟨hz, u, rfl⟩
      have hr := (hFb (K u)).mp hz
      change (bridgeSquareComplex positive ε u).re = 0 at hr
      rw [bridgeSquare_re] at hr
      have hum : u.1 = mid := Subtype.ext (by change (u.1 : ℝ) = 1 / 2; nlinarith)
      exact ⟨u.2, by cases u; simp_all [hum]⟩
    · rintro z ⟨s, rfl⟩
      refine ⟨(hFb _).mpr ?_, ⟨(mid, s), rfl⟩⟩
      change (bridgeSquareComplex positive ε (mid, s)).re = 0
      rw [bridgeSquare_re]
      norm_num [mid]
  exact ⟨⟨c, hcc.isClosedEmbedding hci, congrArg F (bridgeSquare_center positive ε hε0.le hε1),
    hFm.mono_left hsub, hhor, hvert⟩, hco⟩

structure ChartedBridge (a b : Arc) (E O : Set Space) (p q : Space)
    extends CrossingBridge a b E O p q where
  start_misses_beta : curve 0 ∉ b.1
  finish_misses_beta : curve 1 ∉ b.1
  crossing_chart : ∀ U : Set Space, IsOpen U → newPoint ∈ U →
    ∃ C : CarrierCrossingChart (Set.range curve) b.1 newPoint, Set.range C.map ⊆ U

theorem exists_charted_bridge {E O : Set Space} {a b : Arc}
    (F : C(GenusTwo.Disk, Space)) (hFi : Function.Injective F) (hFO : Set.range F ⊆ O)
    (hFm : Disjoint (Set.range F) marks)
    (hFa : ∀ z, F z ∈ a.1 ↔ z.1.im = 0) (hFb : ∀ z, F z ∈ b.1 ↔ z.1.re = 0)
    (positive : Bool) (hi : F '' horizontalHalf positive ⊆ interior E)
    (p q : GenusTwo.Disk) (hp : Attachment positive false p) (hq : Attachment positive true q) :
    Nonempty (ChartedBridge a b E O (F p) (F q)) := by
  obtain ⟨G⟩ := exists_diskBridge positive p q hp hq
  let B := crossingBridge F hFi hFO hFm hFa hFb positive hi p q G
  refine ⟨{ B with
    start_misses_beta := ?_
    finish_misses_beta := ?_
    crossing_chart := ?_ }⟩
  · rw [B.start]
    intro hx
    have hr := (hFb p).mp hx
    have hp' : p.1.re < 0 := hp.2.2.2
    exact hp'.ne hr
  · rw [B.finish]
    intro hx
    have hr := (hFb q).mp hx
    have hq' : 0 < q.1.re := hq.2.2.2
    exact hq'.ne' hr
  · intro U hU hy
    exact exists_bridge_crossing_chart F hFi hFm hFb positive p q hp hq G hU hy

end Topo.MarkedSphere.HatcherSurgery.Connection
