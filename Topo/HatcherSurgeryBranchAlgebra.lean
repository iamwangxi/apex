import Topo.HatcherSurgeryNullBridge

/-! Relative path algebra for the two branches. Cancellation takes place in
the sphere with the other five marks removed, never in the full sphere. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery
open ClassicalInputs JointMinimalPosition Topo.PLBigonSurgery Topo.LoopPaths

theorem branches_null_force_null {X : Type*} [TopologicalSpace X] {p x : X}
    (f : Path p x) (b c : Path x p)
    (hb : (f.trans b).Homotopic (Path.refl p))
    (hc : (f.trans c).Homotopic (Path.refl p)) :
    (b.symm.trans c).Homotopic (Path.refl p) := by
  open Path.Homotopic.Quotient in
  have hb' : trans (mk f) (mk b) = refl p := Path.Homotopic.Quotient.eq.mpr hb
  open Path.Homotopic.Quotient in
  have hc' : trans (mk f) (mk c) = refl p := Path.Homotopic.Quotient.eq.mpr hc
  have he := congrArg (fun q ↦ Path.Homotopic.Quotient.trans
    (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk f)) q)
    (hb'.trans hc'.symm)
  have hbc : Path.Homotopic.Quotient.mk b = Path.Homotopic.Quotient.mk c := by
    simpa only [← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans] using he
  apply Path.Homotopic.Quotient.eq.mp
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl, hbc, Path.Homotopic.Quotient.symm_trans]

theorem affI_complement (r s : unitInterval) :
    unitInterval.symm (affI (unitInterval.symm r) 0 s) = affI r 1 s := by
  apply Subtype.ext
  simp only [unitInterval.coe_symm_eq, affI_val, Set.Icc.coe_zero, Set.Icc.coe_one]
  ring

namespace CutData
variable {Z : Set Space} {w : SegmentWitness Z} {a : ProperArc} (D : CutData w a)

theorem forward_back (s : unitInterval) : D.reverse.back s = a.param (affI D.oldTime 1 s) := by
  change a.param (unitInterval.symm (affI (unitInterval.symm D.oldTime) 0 s)) = _
  rw [affI_complement]

/-- A same-base old loop cannot split into two inessential raw loops. -/
theorem same_base_has_essential_branch (hp : w.first = a.first)
    (he : a.first = a.last) (ha : Essential a.carrier)
    (cl : BasedLoopIsotopySplit) :
    Essential D.raw.carrier ∨ Essential D.reverse.raw.carrier := by
  by_contra hn
  have hb : ¬ Essential D.raw.carrier := fun h ↦ hn (Or.inl h)
  have hc : ¬ Essential D.reverse.raw.carrier := fun h ↦ hn (Or.inr h)
  obtain ⟨Nb⟩ := null_of_inessential D.raw hp hb
  obtain ⟨Nc⟩ := null_of_inessential D.reverse.raw (hp.trans he) hc
  let p := a.first
  let g : C(unitInterval, FilledPuncture p) :=
    ⟨fun s ↦ ⟨a.param s, proper_mem_filled p a rfl he.symm s⟩,
      a.param.continuous.subtype_mk (proper_mem_filled p a rfl he.symm)⟩
  have hg0 : g 0 = filledBase p := Subtype.ext a.start
  have hg1 : g 1 = filledBase p := Subtype.ext (a.finish.trans (congrArg mark he.symm))
  let x := g D.oldTime
  have hstem : ∀ s, D.stem s ∉ marks \ {mark p} := by
    intro s
    by_cases hs : s = 0
    · rw [hs, D.stem_start, hp]
      exact (filledBase p).2
    · exact fun hm ↦ D.stem_avoids s hs hm.1
  let f : Path (filledBase p) x := {
    toFun s := ⟨D.stem s, hstem s⟩
    continuous_toFun := D.stem.continuous.subtype_mk hstem
    source' := Subtype.ext (D.stem_start.trans (congrArg mark hp))
    target' := Subtype.ext (D.joint.trans (by
      change a.param (affI D.oldTime 0 0) = a.param D.oldTime
      rw [affI_zero])) }
  let b : Path x (filledBase p) := (subPath g D.oldTime 0).cast rfl hg0.symm
  let c : Path x (filledBase p) := (subPath g D.oldTime 1).cast rfl hg1.symm
  have hfb : f.trans b = properLoopIn p D.raw hp rfl := by
    apply DFunLike.ext
    intro s
    apply Subtype.ext
    change (f.trans b s).1 = joinedPath D.stem D.back D.joint s
    simp only [Path.trans_apply, joinedPath, Topo.PLBigonSurgery.arcPath, Path.cast_coe]
    split_ifs <;> rfl
  have hfc : f.trans c = properLoopIn p D.reverse.raw hp he.symm := by
    apply DFunLike.ext
    intro s
    apply Subtype.ext
    change (f.trans c s).1 = joinedPath D.reverse.stem D.reverse.back D.reverse.joint s
    simp only [Path.trans_apply, joinedPath, Topo.PLBigonSurgery.arcPath, Path.cast_coe]
    split_ifs
    · rfl
    · exact (D.forward_back _).symm
  have hnull : (b.symm.trans c).Homotopic (Path.refl (filledBase p)) :=
    branches_null_force_null f b c
      (hfb.symm ▸ null_loopIn p D.raw hp rfl Nb)
      (hfc.symm ▸ null_loopIn p D.reverse.raw hp he.symm Nc)
  have hchain := (subPath_chain g 0 D.oldTime 1).pathCast hg0.symm hg1.symm
  have hbsc : b.symm.trans c =
      ((subPath g 0 D.oldTime).trans (subPath g D.oldTime 1)).cast hg0.symm hg1.symm := by
    apply DFunLike.ext
    intro s
    apply Subtype.ext
    simp only [b, c, Path.symm_apply, Path.cast_coe, Path.trans_apply, subPath,
      Path.map_coe, Function.comp_apply]
    split_ifs
    · change a.param (affI D.oldTime 0 (unitInterval.symm _)) = a.param (affI 0 D.oldTime _)
      rw [affI_symm, unitInterval.symm_symm]
    · rfl
  have hgloop : (subPath g 0 1).cast hg0.symm hg1.symm = properLoopIn p a rfl he.symm := by
    apply DFunLike.ext
    intro s
    apply Subtype.ext
    change a.param (affI 0 1 s) = a.param s
    congr 1
    apply Subtype.ext
    simp [affI_val]
  rw [← hbsc, hgloop] at hchain
  obtain ⟨Na⟩ := null_of_loopIn p a rfl he.symm (hchain.symm.trans hnull)
  exact homotopicallyEssential_of_essential cl a ha ⟨Na⟩

theorem has_essential_branch (ha : Essential a.carrier)
    (c2b : ArcNonseparation) (cl : BasedLoopIsotopySplit) :
    Essential D.raw.carrier ∨ Essential D.reverse.raw.carrier := by
  by_cases he : a.first = a.last
  · by_cases hp : w.first = a.first
    · exact D.same_base_has_essential_branch hp he ha cl
    · exact Or.inl (D.raw_essential hp c2b)
  · exact D.nonloop_has_essential_branch he c2b

end CutData
end Topo.MarkedSphere.HatcherSurgery
