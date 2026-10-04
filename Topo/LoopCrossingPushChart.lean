import Topo.LoopCrossingPushPush

/-! Transverse charts for an adaptive radial graph against a radial germ. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.LoopCrossingPush
open ClassicalInputs Topo.PLBigonSurgery JointMinimalPosition HatcherSurgery

def centeredParameter (c : unitInterval) (ε : ℝ) (hε : 0 ≤ ε)
    (hl : ε ≤ (c : ℝ)) (hr : ε ≤ 1 - (c : ℝ)) : C(unitInterval, unitInterval) :=
  ⟨fun s ↦ ⟨(c : ℝ) + ε * ((s : ℝ) - 1 / 2), by
    constructor <;> nlinarith [s.2.1, s.2.2]⟩, by
    apply Continuous.subtype_mk
    fun_prop⟩

theorem centeredParameter_center (c : unitInterval) (ε : ℝ) (hε : 0 ≤ ε)
    (hl : ε ≤ (c : ℝ)) (hr : ε ≤ 1 - (c : ℝ)) :
    centeredParameter c ε hε hl hr mid = c := by
  apply Subtype.ext
  simp [centeredParameter, mid]

theorem centeredParameter_injective (c : unitInterval) {ε : ℝ} (hε : 0 < ε)
    (hl : ε ≤ (c : ℝ)) (hr : ε ≤ 1 - (c : ℝ)) :
    Function.Injective (centeredParameter c ε hε.le hl hr) := by
  intro s t he
  have hv := congrArg (fun u : unitInterval ↦ (u : ℝ)) he
  change (c : ℝ) + ε * ((s : ℝ) - 1 / 2) = (c : ℝ) + ε * ((t : ℝ) - 1 / 2) at hv
  apply Subtype.ext
  nlinarith

theorem centeredParameter_dist (c : unitInterval) (ε : ℝ) (hε : 0 ≤ ε)
    (hl : ε ≤ (c : ℝ)) (hr : ε ≤ 1 - (c : ℝ)) (s : unitInterval) :
    dist (centeredParameter c ε hε hl hr s) c ≤ ε / 2 := by
  rw [Subtype.dist_eq, Real.dist_eq]
  change |(c : ℝ) + ε * ((s : ℝ) - 1 / 2) - (c : ℝ)| ≤ ε / 2
  rw [abs_le]
  constructor <;> nlinarith [s.2.1, s.2.2]

namespace BoundaryGraphPush
variable {E S : Set Space} {P : DiskPatch E} {a : ProperArc}
    (Q : BoundaryGraphPush P a S)

def chartDepth (s t : unitInterval) : ℝ := (1 / 2 + (t : ℝ)) * Q.depth s

theorem chartDepth_bounds (s t : unitInterval) :
    0 ≤ Q.chartDepth s t ∧ Q.chartDepth s t < 1 := by
  have h0 := Q.depth_nonneg s
  have h1 := Q.depth_le_half s
  unfold chartDepth
  constructor
  · exact mul_nonneg (by linarith [t.2.1]) h0
  · nlinarith [t.2.1, t.2.2]

def chartMap : C(unitInterval × unitInterval, Space) :=
  (DiskArc.Patch.patchCoordinates P).map.comp
    ⟨fun st ↦ radialPoint (Q.angle st.1) (Q.chartDepth st.1 st.2)
      (Q.chartDepth_bounds st.1 st.2).1 (Q.chartDepth_bounds st.1 st.2).2, by
      apply Continuous.subtype_mk
      change Continuous (fun st : unitInterval × unitInterval ↦
        ((1 - (1 / 2 + (st.2 : ℝ)) * Q.depth st.1 : ℝ) : ℂ) * (Q.angle st.1 : ℂ))
      fun_prop⟩

theorem chartMap_middle (s : unitInterval) : Q.chartMap (s, mid) = Q.arc.param s := by
  rw [Q.graph]
  change (DiskArc.Patch.patchCoordinates P).map
    (radialPoint (Q.angle s) (Q.chartDepth s mid)
      (Q.chartDepth_bounds s mid).1 (Q.chartDepth_bounds s mid).2) = _
  have he : Q.chartDepth s mid = Q.depth s := by norm_num [chartDepth, mid]
  simp only [he]

theorem chartMap_angle {s t u v : unitInterval}
    (he : Q.chartMap (s, t) = Q.chartMap (u, v)) : Q.angle s = Q.angle u := by
  exact radialPoint_angle (Q.chartDepth_bounds s t).1 (Q.chartDepth_bounds s t).2
    (Q.chartDepth_bounds u v).1 (Q.chartDepth_bounds u v).2
    ((DiskArc.Patch.patchCoordinates P).injective he)

theorem chartMap_injective_at_interior {s t u v : unitInterval}
    (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (he : Q.chartMap (s, t) = Q.chartMap (u, v)) : s = u ∧ t = v := by
  have hsu : s = u := (Q.angle_simple s u (Q.chartMap_angle he)).resolve_right
    (fun h ↦ h.elim (fun h ↦ hs0 h.1) (fun h ↦ hs1 h.1))
  subst u
  have hn := congrArg (fun p : GenusTwo.Disk ↦ ‖p.1‖)
    ((DiskArc.Patch.patchCoordinates P).injective he)
  change ‖(radialPoint (Q.angle s) (Q.chartDepth s t)
    (Q.chartDepth_bounds s t).1 (Q.chartDepth_bounds s t).2).1‖ =
    ‖(radialPoint (Q.angle s) (Q.chartDepth s v)
      (Q.chartDepth_bounds s v).1 (Q.chartDepth_bounds s v).2).1‖ at hn
  rw [radialPoint_norm, radialPoint_norm] at hn
  have hd := Q.depth_pos s hs0 hs1
  unfold chartDepth at hn
  exact ⟨rfl, Subtype.ext (by nlinarith)⟩

theorem crossesAt_of_radial_germ {β : Arc} {s : unitInterval}
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) {U : Set Space} (hU : IsOpen U)
    (hxU : Q.arc.param s ∈ U)
    (hβ : β.1 ∩ U = Set.range (HalfWindow.radialFiber P (Q.angle s)) ∩ U) :
    CrossesAt Q.arc.toArc β (Q.arc.param s) := by
  let V := U ∩ marksᶜ
  have hV : IsOpen V := hU.inter marks_finite.isClosed.isOpen_compl
  have hxV : Q.chartMap (s, mid) ∈ V := by
    rw [Q.chartMap_middle]
    exact ⟨hxU, Q.arc.avoids s hs0 hs1⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (Q.chartMap.continuous.continuousAt (hV.mem_nhds hxV))
  have hspos : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1
    (Ne.symm (fun he ↦ hs0 (Subtype.ext he)))
  have hslt : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2
    (fun he ↦ hs1 (Subtype.ext he))
  let ε := min (min (s : ℝ) (1 - (s : ℝ))) (min (r / 2) (1 / 2))
  have hε : 0 < ε := lt_min (lt_min hspos (by linarith))
    (lt_min (by linarith) (by norm_num))
  have hεs : ε ≤ (s : ℝ) := (min_le_left _ _).trans (min_le_left _ _)
  have hεs' : ε ≤ 1 - (s : ℝ) := (min_le_left _ _).trans (min_le_right _ _)
  have hεr : ε ≤ r / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεhalf : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let θ := centeredParameter s ε hε.le hεs hεs'
  let ψ := centeredParameter mid ε hε.le
    (show ε ≤ (mid : ℝ) from hεhalf)
    (show ε ≤ 1 - (mid : ℝ) by norm_num [mid]; exact hεhalf)
  have hθmid : θ mid = s := centeredParameter_center s ε hε.le hεs hεs'
  have hψmid : ψ mid = mid := centeredParameter_center _ _ _ _ _
  have hθi : Function.Injective θ := centeredParameter_injective s hε hεs hεs'
  have hψi : Function.Injective ψ := centeredParameter_injective mid hε _ _
  have hθint : ∀ t, θ t ≠ 0 ∧ θ t ≠ 1 := by
    intro t
    have hlow : 0 < (θ t : ℝ) := by
      change 0 < (s : ℝ) + ε * ((t : ℝ) - 1 / 2)
      nlinarith [t.2.1, t.2.2]
    have hhigh : (θ t : ℝ) < 1 := by
      change (s : ℝ) + ε * ((t : ℝ) - 1 / 2) < 1
      nlinarith [t.2.1, t.2.2]
    exact ⟨fun he ↦ (ne_of_gt hlow) (congrArg Subtype.val he),
      fun he ↦ (ne_of_lt hhigh) (congrArg Subtype.val he)⟩
  let c : C(Rectangle, Space) := Q.chartMap.comp
    ⟨fun st ↦ (θ st.1, ψ st.2), (θ.continuous.comp continuous_fst).prodMk
      (ψ.continuous.comp continuous_snd)⟩
  have hcV : Set.range c ⊆ V := by
    rintro x ⟨⟨u, v⟩, rfl⟩
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq]
    apply max_lt
    · exact (centeredParameter_dist s ε hε.le hεs hεs' u).trans_lt (by linarith)
    · exact (centeredParameter_dist mid ε hε.le _ _ v).trans_lt (by linarith)
  have hci : Function.Injective c := by
    rintro ⟨u, v⟩ ⟨u', v'⟩ he
    obtain ⟨he1, he2⟩ := Q.chartMap_injective_at_interior
      (hθint u).1 (hθint u).2 he
    exact Prod.ext (hθi he1) (hψi he2)
  have hcmid : c (mid, mid) = Q.arc.param s := by
    change Q.chartMap (θ mid, ψ mid) = _
    rw [hθmid, hψmid, Q.chartMap_middle]
  refine ⟨c, c.continuous.isClosedEmbedding hci, hcmid,
    Set.disjoint_left.mpr (fun x hx hm ↦ (hcV hx).2 hm), ?_, ?_⟩
  · apply Set.Subset.antisymm
    · rintro x ⟨⟨u, hu⟩, ⟨⟨v, w⟩, hw⟩⟩
      have hpair := Q.chartMap_injective_at_interior (hθint v).1 (hθint v).2
        ((show Q.chartMap (θ v, ψ w) = x from hw).trans
          (hu.symm.trans (Q.chartMap_middle u).symm))
      have hw_mid : w = mid := hψi (hpair.2.trans hψmid.symm)
      exact ⟨v, by simpa only [hw_mid] using hw⟩
    · rintro x ⟨t, rfl⟩
      refine ⟨?_, Set.mem_range_self _⟩
      change c (t, mid) ∈ Set.range Q.arc.param
      exact ⟨θ t, by change Q.arc.param (θ t) = Q.chartMap (θ t, ψ mid)
                     rw [hψmid, Q.chartMap_middle]⟩
  · apply Set.Subset.antisymm
    · rintro x ⟨hxβ, ⟨⟨u, v⟩, huv⟩⟩
      have hxU := (hcV ⟨(u, v), huv⟩).1
      obtain ⟨t, ht⟩ := ((Set.ext_iff.mp hβ x).mp ⟨hxβ, hxU⟩).1
      have hang := radialPoint_fiber_angle (Q.chartDepth_bounds (θ u) (ψ v)).1
        (Q.chartDepth_bounds (θ u) (ψ v)).2 t
        ((DiskArc.Patch.patchCoordinates P).injective (huv.trans ht.symm))
      have hθs : θ u = s := (Q.angle_simple _ _ hang).resolve_right
        (fun h ↦ h.elim (fun h ↦ (hθint u).1 h.1) (fun h ↦ (hθint u).2 h.1))
      have hu : u = mid := hθi (hθs.trans hθmid.symm)
      exact ⟨v, by simpa only [hu] using huv⟩
    · rintro x ⟨v, rfl⟩
      have hxU := (hcV (Set.mem_range_self (mid, v))).1
      refine ⟨((Set.ext_iff.mp hβ _).mpr ⟨?_, hxU⟩).1, Set.mem_range_self _⟩
      let d : unitInterval := ⟨Q.chartDepth s (ψ v),
        (Q.chartDepth_bounds s (ψ v)).1, (Q.chartDepth_bounds s (ψ v)).2.le⟩
      refine ⟨d, ?_⟩
      change HalfWindow.radialFiber P (Q.angle s) d = Q.chartMap (θ mid, ψ v)
      rw [hθmid]
      rfl

end BoundaryGraphPush
end Topo.MarkedSphere.LoopCrossingPush
