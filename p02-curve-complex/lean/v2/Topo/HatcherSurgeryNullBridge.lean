import Topo.HatcherSurgeryFirstCut
import Topo.LoopPathAlgebra

/-! An empty disk really supplies the based nullhomotopy needed for the
same-endpoint branch test. All other marked points stay excluded. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery
open ClassicalInputs JointMinimalPosition

theorem null_of_discSeparation (a : ProperArc) (he : a.first = a.last)
    (W : DiscSeparation a.carrier) : Nonempty (ArcNullHomotopy a) := by
  obtain ⟨d⟩ := W.disc
  have hin : ∀ s, a.param s ∈ closure W.U := fun s ↦
    frontier_subset_closure (W.boundary.symm ▸ Set.mem_range_self s)
  let A : C(unitInterval, closure W.U) :=
    ⟨fun s ↦ ⟨a.param s, hin s⟩, a.param.continuous.subtype_mk _⟩
  let B : closure W.U := A 0
  let H : C(unitInterval × unitInterval, Space) :=
    ⟨fun st ↦ (d.symm (discMix st.2 (d (A st.1)) (d B))).1,
      continuous_subtype_val.comp (d.symm.continuous.comp
        (discMix_continuous.comp (continuous_snd.prodMk
          ((d.continuous.comp (A.continuous.comp continuous_fst)).prodMk continuous_const))))⟩
  have hB : B.1 = mark a.first := a.start
  have hA1 : A 1 = B := Subtype.ext (a.finish.trans (he ▸ a.start.symm))
  refine ⟨⟨he, H, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro s
    change (d.symm (discMix 0 (d (A s)) (d B))).1 = a.param s
    rw [discMix_zero, Homeomorph.symm_apply_apply]
    rfl
  · intro s
    change (d.symm (discMix 1 (d (A s)) (d B))).1 = _
    rw [discMix_one, Homeomorph.symm_apply_apply, hB]
  · intro t
    change (d.symm (discMix t (d B) (d B))).1 = _
    rw [discMix_same, Homeomorph.symm_apply_apply, hB]
  · intro t
    change (d.symm (discMix t (d (A 1)) (d B))).1 = _
    rw [hA1, discMix_same, Homeomorph.symm_apply_apply, hB]
  · intro s t hm
    have hc : H (s, t) ∈ closure W.U := (d.symm _).2
    have ha := W.no_marks ⟨hc, hm.1⟩
    obtain ⟨r, hr⟩ := ha
    by_cases hr0 : r = 0
    · exact hm.2 (by rw [← hr, hr0, a.start]; exact Set.mem_singleton _)
    by_cases hr1 : r = 1
    · exact hm.2 (by rw [← hr, hr1, a.finish, ← he]; exact Set.mem_singleton _)
    exact a.avoids r hr0 hr1 (hr.symm ▸ hm.1)

theorem null_of_inessential (a : ProperArc) (he : a.first = a.last)
    (hn : ¬ Essential a.carrier) : Nonempty (ArcNullHomotopy a) := by
  have hw : Nonempty (DiscSeparation a.carrier) := not_not.mp hn
  obtain ⟨W⟩ := hw
  exact null_of_discSeparation a he W

theorem essential_of_homotopicallyEssential (c2b : ArcNonseparation)
    (a : ProperArc) (he : HomotopicallyEssential a) : Essential a.carrier := by
  by_cases ha : a.first = a.last
  · by_contra hn
    exact he (null_of_inessential a ha hn)
  · exact essential_of_nonseparating (c2b a.param (a.segment ha).injective).isPreconnected

theorem essential_iff_homotopicallyEssential (c2b : ArcNonseparation)
    (cl : BasedLoopIsotopySplit) (a : ProperArc) :
    Essential a.carrier ↔ HomotopicallyEssential a :=
  ⟨homotopicallyEssential_of_essential cl a,
    essential_of_homotopicallyEssential c2b a⟩

abbrev FilledPuncture (p : Mark) := {x : Space // x ∉ marks \ {mark p}}

def filledBase (p : Mark) : FilledPuncture p :=
  ⟨mark p, fun h ↦ h.2 (Set.mem_singleton _)⟩

theorem proper_mem_filled (p : Mark) (a : ProperArc)
    (hf : a.first = p) (hl : a.last = p) (s : unitInterval) :
    a.param s ∉ marks \ {mark p} := by
  by_cases h0 : s = 0
  · rw [h0, a.start, hf]
    exact (filledBase p).2
  by_cases h1 : s = 1
  · rw [h1, a.finish, hl]
    exact (filledBase p).2
  exact fun hm ↦ a.avoids s h0 h1 hm.1

def properLoopIn (p : Mark) (a : ProperArc) (hf : a.first = p) (hl : a.last = p) :
    Path (filledBase p) (filledBase p) where
  toFun s := ⟨a.param s, proper_mem_filled p a hf hl s⟩
  continuous_toFun := a.param.continuous.subtype_mk _
  source' := Subtype.ext (a.start.trans (congrArg mark hf))
  target' := Subtype.ext (a.finish.trans (congrArg mark hl))

theorem null_loopIn (p : Mark) (a : ProperArc) (hf : a.first = p) (hl : a.last = p)
    (H : ArcNullHomotopy a) :
    (properLoopIn p a hf hl).Homotopic (Path.refl (filledBase p)) := by
  refine ⟨{
    toFun st := ⟨H.map (st.2, st.1), by simpa only [hf] using H.avoids st.2 st.1⟩
    continuous_toFun := (H.map.continuous.comp
      (continuous_snd.prodMk continuous_fst)).subtype_mk
        (fun st ↦ by
          change H.map (st.2, st.1) ∉ marks \ {mark p}
          simpa only [hf] using H.avoids st.2 st.1)
    map_zero_left := fun s ↦ Subtype.ext (H.source s)
    map_one_left := fun s ↦ Subtype.ext ((H.target s).trans (congrArg mark hf))
    prop' := ?_ }⟩
  intro t s hs
  rcases hs with hs | hs
  · subst s
    exact Subtype.ext ((H.start t).trans a.start.symm)
  · subst s
    exact Subtype.ext (((H.finish t).trans
      (congrArg mark (hf.trans hl.symm))).trans a.finish.symm)

theorem null_of_loopIn (p : Mark) (a : ProperArc) (hf : a.first = p) (hl : a.last = p)
    (hn : (properLoopIn p a hf hl).Homotopic (Path.refl (filledBase p))) :
    Nonempty (ArcNullHomotopy a) := by
  obtain ⟨H⟩ := hn
  refine ⟨{
    same_end := hf.trans hl.symm
    map := ⟨fun st ↦ (H (st.2, st.1)).1, continuous_subtype_val.comp
      (H.continuous.comp (continuous_snd.prodMk continuous_fst))⟩
    source := ?_
    target := ?_
    start := ?_
    finish := ?_
    avoids := ?_ }⟩
  · intro s
    exact congrArg Subtype.val (H.map_zero_left s)
  · intro s
    exact (congrArg Subtype.val (H.map_one_left s)).trans (congrArg mark hf.symm)
  · intro t
    exact (congrArg Subtype.val (H.source t)).trans (congrArg mark hf.symm)
  · intro t
    exact (congrArg Subtype.val (H.target t)).trans (congrArg mark hf.symm)
  · intro s t
    change (H (t, s)).1 ∉ marks \ {mark a.first}
    simpa only [hf] using (H (t, s)).2

end Topo.MarkedSphere.HatcherSurgery
