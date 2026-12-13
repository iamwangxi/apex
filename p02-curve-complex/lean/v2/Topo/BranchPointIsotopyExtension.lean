import Topo.GenusTwoCoverInputs

/-! Extension of lifts across the six ramification points.  The only
classical input used below is the ordinary punctured-cover lifting property.
The ambient isotopies are exactly those of Convention 2.1.
-/
noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.GenusTwoCoverInputs
open GenusTwo SurfaceCurves

namespace Cover

def weierstrass (C : Cover) : Set Space := C.p ⁻¹' MarkedSphere.marks

theorem fiber_eq_at_branch (C : Cover) {w : Space}
    (hw : C.p w ∈ MarkedSphere.marks) {x : Space} (hx : C.p x = C.p w) : x = w := by
  have hd := (C.fixed_iff w).mpr hw
  rcases (C.fibers w x).mp hx.symm with h | h
  · exact h
  · exact h.trans hd

/-- Compactness excludes other sheets outside a chosen upstairs neighborhood. -/
theorem isolate_branch (C : Cover) {w : Space} (hw : C.p w ∈ MarkedSphere.marks)
    {U : Set Space} (hU : IsOpen U) (hwU : w ∈ U) :
    ∃ V : Set Sphere, IsOpen V ∧ C.p w ∈ V ∧ C.p ⁻¹' V ⊆ U := by
  let V := (C.p '' Uᶜ)ᶜ
  refine ⟨V, (C.p.continuous.isClosedMap _ hU.isClosed_compl).isOpen_compl, ?_, ?_⟩
  · rintro ⟨x, hx, he⟩
    exact hx ((C.fiber_eq_at_branch hw he) ▸ hwU)
  · intro x hx
    by_contra h
    exact hx ⟨x, h, rfl⟩

/-- The square chart gives the precise small-radius estimate, with no
choice of a square-root branch or endpoint direction. -/
theorem BranchChart.source_norm_lt {C : Cover} {w : Space} {b : Sphere}
    (Q : BranchChart C.p w b) (y : Q.upstairs) {ε : ℝ} (hε : 0 < ε)
    (hy : ‖Q.target ⟨C.p y.1, Q.maps y.2⟩‖ < ε ^ 2) : ‖Q.source y‖ < ε := by
  rw [Q.square y, norm_pow] at hy
  nlinarith [norm_nonneg (Q.source y)]

/-- A branch chart together with compactness gives a downstairs neighborhood
whose FULL preimage is contained in any prescribed upstairs neighborhood. -/
theorem BranchChart.shrink {C : Cover} {w : Space}
    (hw : C.p w ∈ MarkedSphere.marks) (Q : BranchChart C.p w (C.p w))
    {U : Set Space} (hU : IsOpen U) (hwU : w ∈ U) :
    ∃ V : Set Sphere, IsOpen V ∧ C.p w ∈ V ∧ C.p ⁻¹' V ⊆ U := by
  let g : ℂ → Space := fun z ↦ (Q.source.symm z).1
  have hg : Continuous g := continuous_subtype_val.comp Q.source.symm.continuous
  have hg0 : g 0 = w := by
    have := congrArg (fun z ↦ (Q.source.symm z).1) Q.center_source
    simpa [g] using this.symm
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (hg.continuousAt.preimage_mem_nhds (hg0 ▸ hU.mem_nhds hwU))
  obtain ⟨V₀, hV₀, hb₀, hpre⟩ := C.isolate_branch hw Q.open_upstairs Q.contains_w
  let D : Set Q.downstairs := Q.target ⁻¹' Metric.ball 0 (ε ^ 2)
  let V := V₀ ∩ Subtype.val '' D
  have hD : IsOpen D := Metric.isOpen_ball.preimage Q.target.continuous
  refine ⟨V, hV₀.inter (Q.open_downstairs.isOpenMap_subtype_val _ hD), ?_, ?_⟩
  · refine ⟨hb₀, ⟨⟨C.p w, Q.contains_b⟩, ?_, rfl⟩⟩
    change Q.target ⟨C.p w, Q.contains_b⟩ ∈ Metric.ball 0 (ε ^ 2)
    rw [Q.center_target]
    simpa using sq_pos_of_pos hε
  · intro y hy
    have hyU := hpre hy.1
    rcases hy.2 with ⟨z, hz, he⟩
    have hn : ‖Q.target ⟨C.p y, Q.maps hyU⟩‖ < ε ^ 2 := by
      have he' : z = ⟨C.p y, Q.maps hyU⟩ := Subtype.ext he
      simpa only [D, he', Set.mem_preimage, Metric.mem_ball, dist_zero_right] using hz
    have hs := BranchChart.source_norm_lt Q ⟨y, hyU⟩ hε hn
    have hm := hball (by simpa only [Metric.mem_ball, dist_zero_right] using hs)
    simpa [g] using hm

/-- Every Weierstrass point has the square-chart neighborhood basis. -/
theorem branch_neighborhood (C : Cover) {w : Space}
    (hw : C.p w ∈ MarkedSphere.marks) {U : Set Space}
    (hU : IsOpen U) (hwU : w ∈ U) :
    ∃ V : Set Sphere, IsOpen V ∧ C.p w ∈ V ∧ C.p ⁻¹' V ⊆ U := by
  obtain ⟨j, hj⟩ := hw
  obtain ⟨v, hv, ⟨Q⟩⟩ := C.ramified j
  have hvw : v = w := C.fiber_eq_at_branch ⟨j, hj⟩ (hv.trans hj)
  subst v
  rw [hj] at Q
  exact BranchChart.shrink ⟨j, hj⟩ Q hU hwU

end Cover

namespace TopoIsotopy

variable (H : AmbientIsotopy MarkedSphere.marks)

theorem avoids {x : Sphere} (hx : x ∉ MarkedSphere.marks) (t : unitInterval) :
    H.slice t x ∉ MarkedSphere.marks := by
  intro h
  have hf := H.fixed t (H.slice t x) h
  have he : H.slice t x = x := (H.slice t).injective hf
  exact hx (he ▸ h)

end TopoIsotopy

namespace Cover

def puncturedHomotopy (C : Cover) (H : AmbientIsotopy MarkedSphere.marks) :
    C(unitInterval × C.UnbranchedTotal, PuncturedSphere) where
  toFun z := ⟨H.slice z.1 (C.p z.2.1), TopoIsotopy.avoids H z.2.2 z.1⟩
  continuous_toFun := (H.continuous.comp
    ((C.p.continuous.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      continuous_fst)).subtype_mk _

theorem punctured_initial (C : Cover) (H : AmbientIsotopy MarkedSphere.marks) :
    ∀ x, C.unbranchedProjection ((ContinuousMap.id C.UnbranchedTotal) x) =
      C.puncturedHomotopy H (0, x) := by
  intro x
  apply Subtype.ext
  exact (H.at_zero _).symm

def puncturedLift (C : Cover) (hl : UnbranchedHomotopyLifting)
    (H : AmbientIsotopy MarkedSphere.marks) :
    C(unitInterval × C.UnbranchedTotal, C.UnbranchedTotal) :=
  (hl C C.UnbranchedTotal (C.puncturedHomotopy H) (ContinuousMap.id _)
    (C.punctured_initial H)).choose

theorem puncturedLift_spec (C : Cover) (hl : UnbranchedHomotopyLifting)
    (H : AmbientIsotopy MarkedSphere.marks) :
    (∀ x, C.puncturedLift hl H (0, x) = x) ∧
      ∀ t x, C.unbranchedProjection (C.puncturedLift hl H (t, x)) =
        C.puncturedHomotopy H (t, x) :=
  (hl C C.UnbranchedTotal (C.puncturedHomotopy H) (ContinuousMap.id _)
    (C.punctured_initial H)).choose_spec.1

def extendedLift (C : Cover) (hl : UnbranchedHomotopyLifting)
    (H : AmbientIsotopy MarkedSphere.marks) (z : unitInterval × Space) : Space :=
  if hx : C.p z.2 ∉ MarkedSphere.marks then
    (C.puncturedLift hl H (z.1, ⟨z.2, hx⟩)).1
  else z.2

theorem extendedLift_fixed (C : Cover) (hl : UnbranchedHomotopyLifting)
    (H : AmbientIsotopy MarkedSphere.marks) (t : unitInterval) {w : Space}
    (hw : w ∈ C.weierstrass) : C.extendedLift hl H (t, w) = w := by
  have hw' : C.p w ∈ MarkedSphere.marks := hw
  simp only [extendedLift, dite_eq_right (not_not.mpr hw')]

theorem extendedLift_over (C : Cover) (hl : UnbranchedHomotopyLifting)
    (H : AmbientIsotopy MarkedSphere.marks) (t : unitInterval) (x : Space) :
    C.p (C.extendedLift hl H (t, x)) = H.slice t (C.p x) := by
  by_cases hx : C.p x ∉ MarkedSphere.marks
  · simpa only [extendedLift, dite_eq_left hx, unbranchedProjection,
      puncturedHomotopy, ContinuousMap.coe_mk] using
      congrArg Subtype.val ((C.puncturedLift_spec hl H).2 t ⟨x, hx⟩)
  · rw [extendedLift, dite_eq_right hx]
    exact (H.fixed t (C.p x) (not_not.mp hx)).symm

theorem extendedLift_initial (C : Cover) (hl : UnbranchedHomotopyLifting)
    (H : AmbientIsotopy MarkedSphere.marks) (x : Space) :
    C.extendedLift hl H (0, x) = x := by
  by_cases hx : C.p x ∉ MarkedSphere.marks
  · simpa only [extendedLift, dite_eq_left hx] using
      congrArg Subtype.val ((C.puncturedLift_spec hl H).1 ⟨x, hx⟩)
  · simp only [extendedLift, dite_eq_right hx]

/-- Continuity at a ramification point follows from the square-chart
neighborhood basis and continuity downstairs in BOTH variables. -/
theorem extendedLift_continuous (C : Cover) (hl : UnbranchedHomotopyLifting)
    (H : AmbientIsotopy MarkedSphere.marks) : Continuous (C.extendedLift hl H) := by
  let S : Set (unitInterval × Space) := {z | C.p z.2 ∉ MarkedSphere.marks}
  have hS : IsOpen S := MarkedSphere.marks_finite.isClosed.isOpen_compl.preimage
    (C.p.continuous.comp continuous_snd)
  have hlocal : Continuous (S.domRestrict (C.extendedLift hl H)) := by
    have hc : Continuous (fun z : S ↦
        (C.puncturedLift hl H (z.1.1, ⟨z.1.2, z.2⟩)).1) :=
      continuous_subtype_val.comp ((C.puncturedLift hl H).continuous.comp
        ((continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)))
    convert hc using 1
    ext z
    exact dite_eq_left z.2
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hx : C.p z.2 ∉ MarkedSphere.marks
  · exact (continuousOn_iff_continuous_domRestrict.mpr hlocal).continuousAt
      (hS.mem_nhds hx)
  · have hw : C.p z.2 ∈ MarkedSphere.marks := not_not.mp hx
    have hval : C.extendedLift hl H z = z.2 := by simp [extendedLift, hx]
    rw [ContinuousAt, hval, Filter.tendsto_def]
    intro U hU
    obtain ⟨U₀, hU₀U, hU₀, hwU₀⟩ := mem_nhds_iff.mp hU
    obtain ⟨V, hV, hbV, hVU⟩ := C.branch_neighborhood hw hU₀ hwU₀
    have hc : Continuous (fun q : unitInterval × Space ↦ H.slice q.1 (C.p q.2)) :=
      H.continuous.comp ((C.p.continuous.comp continuous_snd).prodMk continuous_fst)
    have hb : H.slice z.1 (C.p z.2) = C.p z.2 := H.fixed _ _ hw
    have hm := hc.continuousAt.preimage_mem_nhds (hb ▸ hV.mem_nhds hbV)
    apply Filter.mem_of_superset hm
    intro q hq
    apply hU₀U
    apply hVU
    simpa only [Set.mem_preimage, C.extendedLift_over hl H] using hq

def liftMap (C : Cover) (hl : UnbranchedHomotopyLifting)
    (H : AmbientIsotopy MarkedSphere.marks) : C(unitInterval × Space, Space) :=
  ⟨C.extendedLift hl H, C.extendedLift_continuous hl H⟩

/-- Restrict any total-space lift to the ordinary unbranched cover. -/
def restrictLift (C : Cover) (H : AmbientIsotopy MarkedSphere.marks)
    (F : C(unitInterval × Space, Space))
    (hF : ∀ t x, C.p (F (t, x)) = H.slice t (C.p x)) :
    C(unitInterval × C.UnbranchedTotal, C.UnbranchedTotal) where
  toFun z := ⟨F (z.1, z.2.1), by
    rw [hF]
    exact TopoIsotopy.avoids H z.2.2 z.1⟩
  continuous_toFun := (F.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- Uniqueness includes all continuous total-space lifts, not just isotopies. -/
theorem liftMap_unique (C : Cover) (hl : UnbranchedHomotopyLifting)
    (H : AmbientIsotopy MarkedSphere.marks) (F : C(unitInterval × Space, Space))
    (h₀ : ∀ x, F (0, x) = x)
    (hF : ∀ t x, C.p (F (t, x)) = H.slice t (C.p x)) : F = C.liftMap hl H := by
  have hu : C.restrictLift H F hF = C.puncturedLift hl H :=
    (hl C C.UnbranchedTotal (C.puncturedHomotopy H) (ContinuousMap.id _)
      (C.punctured_initial H)).choose_spec.2 _ ⟨by
        intro x
        exact Subtype.ext (h₀ x.1), by
        intro t x
        exact Subtype.ext (hF t x.1)⟩
  ext ⟨t, x⟩
  by_cases hx : C.p x ∉ MarkedSphere.marks
  · have he := congrArg (fun G : C(unitInterval × C.UnbranchedTotal, C.UnbranchedTotal)
      ↦ (G (t, ⟨x, hx⟩)).1) hu
    simpa only [restrictLift, liftMap, extendedLift, dite_eq_left hx,
      ContinuousMap.coe_mk] using he
  · have hw : C.p x ∈ MarkedSphere.marks := not_not.mp hx
    have he : F (t, x) = x := C.fiber_eq_at_branch hw ((hF t x).trans (H.fixed t _ hw))
    simpa only [liftMap, extendedLift, dite_eq_right hx, ContinuousMap.coe_mk] using he

theorem liftMap_existsUnique (C : Cover) (hl : UnbranchedHomotopyLifting)
    (H : AmbientIsotopy MarkedSphere.marks) :
    ∃! F : C(unitInterval × Space, Space),
      (∀ x, F (0, x) = x) ∧ ∀ t x, C.p (F (t, x)) = H.slice t (C.p x) := by
  refine ⟨C.liftMap hl H, ⟨C.extendedLift_initial hl H, C.extendedLift_over hl H⟩, ?_⟩
  intro F hF
  exact C.liftMap_unique hl H F hF.1 hF.2

theorem liftMap_refl (C : Cover) (hl : UnbranchedHomotopyLifting) :
    C.liftMap hl (AmbientIsotopy.refl MarkedSphere.marks) =
      (ContinuousMap.snd : C(unitInterval × Space, Space)) := by
  symm
  apply C.liftMap_unique hl _
  · intro x; rfl
  · intro t x; rfl

/-- Pointwise composition of the two extended lifts is itself jointly continuous. -/
def liftComposite (C : Cover) (hl : UnbranchedHomotopyLifting)
    (H K : AmbientIsotopy MarkedSphere.marks) : C(unitInterval × Space, Space) where
  toFun z := C.liftMap hl K (z.1, C.liftMap hl H z)
  continuous_toFun := (C.liftMap hl K).continuous.comp
    (continuous_fst.prodMk (C.liftMap hl H).continuous)

theorem liftComposite_initial (C : Cover) (hl : UnbranchedHomotopyLifting)
    (H K : AmbientIsotopy MarkedSphere.marks) (x : Space) :
    C.liftComposite hl H K (0, x) = x := by
  change C.extendedLift hl K (0, C.extendedLift hl H (0, x)) = x
  rw [C.extendedLift_initial, C.extendedLift_initial]

theorem liftComposite_over (C : Cover) (hl : UnbranchedHomotopyLifting)
    (H K : AmbientIsotopy MarkedSphere.marks) (t : unitInterval) (x : Space) :
    C.p (C.liftComposite hl H K (t, x)) = K.slice t (H.slice t (C.p x)) := by
  change C.p (C.extendedLift hl K (t, C.extendedLift hl H (t, x))) = _
  rw [C.extendedLift_over, C.extendedLift_over]

theorem liftMap_trans (C : Cover) (hl : UnbranchedHomotopyLifting)
    (H K : AmbientIsotopy MarkedSphere.marks) :
    C.liftComposite hl H K = C.liftMap hl (H.trans K) := by
  apply C.liftMap_unique hl _
  · exact C.liftComposite_initial hl H K
  · exact C.liftComposite_over hl H K

/-- The lift of the inverse isotopy is the inverse family of the lift. -/
theorem lift_inverse_left (C : Cover) (hl : UnbranchedHomotopyLifting)
    (H : AmbientIsotopy MarkedSphere.marks) (t : unitInterval) (x : Space) :
    C.liftMap hl H.symm (t, C.liftMap hl H (t, x)) = x := by
  have he : C.liftComposite hl H H.symm =
      C.liftMap hl (AmbientIsotopy.refl MarkedSphere.marks) := by
    apply C.liftMap_unique hl _ _ (C.liftComposite_initial hl H H.symm)
    intro s y
    rw [C.liftComposite_over]
    exact (H.slice s).symm_apply_apply _
  have := congrArg (fun F : C(unitInterval × Space, Space) ↦ F (t, x)) he
  simpa only [liftComposite, ContinuousMap.coe_mk, C.liftMap_refl hl,
    ContinuousMap.snd_apply] using this

theorem lift_inverse_right (C : Cover) (hl : UnbranchedHomotopyLifting)
    (H : AmbientIsotopy MarkedSphere.marks) (t : unitInterval) (x : Space) :
    C.liftMap hl H (t, C.liftMap hl H.symm (t, x)) = x := by
  have he : C.liftComposite hl H.symm H =
      C.liftMap hl (AmbientIsotopy.refl MarkedSphere.marks) := by
    apply C.liftMap_unique hl _ _ (C.liftComposite_initial hl H.symm H)
    intro s y
    rw [C.liftComposite_over]
    exact (H.slice s).apply_symm_apply _
  have := congrArg (fun F : C(unitInterval × Space, Space) ↦ F (t, x)) he
  simpa only [liftComposite, ContinuousMap.coe_mk, C.liftMap_refl hl,
    ContinuousMap.snd_apply] using this

/-- The total-space ambient isotopy fixes W pointwise; both the forward
and inverse families are jointly continuous. -/
def liftIsotopy (C : Cover) (hl : UnbranchedHomotopyLifting)
    (H : AmbientIsotopy MarkedSphere.marks) : AmbientIsotopy C.weierstrass where
  slice t :=
    { toFun := fun x ↦ C.liftMap hl H (t, x)
      invFun := fun x ↦ C.liftMap hl H.symm (t, x)
      left_inv := C.lift_inverse_left hl H t
      right_inv := C.lift_inverse_right hl H t
      continuous_toFun := (C.liftMap hl H).continuous.comp
        (continuous_const.prodMk continuous_id)
      continuous_invFun := (C.liftMap hl H.symm).continuous.comp
        (continuous_const.prodMk continuous_id) }
  continuous := (C.liftMap hl H).continuous.comp continuous_swap
  at_zero := C.extendedLift_initial hl H
  fixed := C.extendedLift_fixed hl H

theorem liftIsotopy_over (C : Cover) (hl : UnbranchedHomotopyLifting)
    (H : AmbientIsotopy MarkedSphere.marks) (t : unitInterval) (x : Space) :
    C.p ((C.liftIsotopy hl H).slice t x) = H.slice t (C.p x) :=
  C.extendedLift_over hl H t x

theorem liftIsotopy_inverse_continuous (C : Cover) (hl : UnbranchedHomotopyLifting)
    (H : AmbientIsotopy MarkedSphere.marks) :
    Continuous (fun z : Space × unitInterval ↦
      ((C.liftIsotopy hl H).slice z.2).symm z.1) :=
  (C.liftMap hl H.symm).continuous.comp continuous_swap

/-- Compatibility with the existing GenusTwoCurveGeometry unmarked-surface isotopy convention. -/
def liftMotion (C : Cover) (hl : UnbranchedHomotopyLifting)
    (H : AmbientIsotopy MarkedSphere.marks) : Motion Space where
  slice := (C.liftIsotopy hl H).slice
  continuous := (C.liftIsotopy hl H).continuous
  inverse_continuous := C.liftIsotopy_inverse_continuous hl H
  at_zero := (C.liftIsotopy hl H).at_zero

theorem liftIsotopy_unique (C : Cover) (hl : UnbranchedHomotopyLifting)
    (H : AmbientIsotopy MarkedSphere.marks) (L : AmbientIsotopy C.weierstrass)
    (hL : ∀ t x, C.p (L.slice t x) = H.slice t (C.p x)) :
    L = C.liftIsotopy hl H := by
  have he := C.liftMap_unique hl H
    ⟨fun z ↦ L.slice z.1 z.2, L.continuous.comp continuous_swap⟩ L.at_zero hL
  have hs : L.slice = (C.liftIsotopy hl H).slice := by
    funext t
    apply Homeomorph.ext
    intro x
    exact congrArg (fun F : C(unitInterval × Space, Space) ↦ F (t, x)) he
  have hext : ∀ A B : AmbientIsotopy C.weierstrass, A.slice = B.slice → A = B := by
    intro A B hab
    cases A
    cases B
    dsimp only at hab
    cases hab
    rfl
  exact hext _ _ hs

theorem ambient_isotopy_lifting (C : Cover) (hl : UnbranchedHomotopyLifting)
    (H : AmbientIsotopy MarkedSphere.marks) :
    ∃! L : AmbientIsotopy C.weierstrass,
      ∀ t x, C.p (L.slice t x) = H.slice t (C.p x) :=
  ⟨C.liftIsotopy hl H, C.liftIsotopy_over hl H,
    fun L hL ↦ C.liftIsotopy_unique hl H L hL⟩

/-- Conjugation by the deck involution is another lift with the SAME
initial identity. Uniqueness gives equivariance, including at W. -/
theorem liftIsotopy_deck (C : Cover) (hl : UnbranchedHomotopyLifting)
    (H : AmbientIsotopy MarkedSphere.marks) (t : unitInterval) (x : Space) :
    (C.liftIsotopy hl H).slice t (C.deck x) =
      C.deck ((C.liftIsotopy hl H).slice t x) := by
  let D : C(unitInterval × Space, Space) :=
    ⟨fun z ↦ C.deck (C.liftMap hl H (z.1, C.deck z.2)),
      C.deck.continuous.comp ((C.liftMap hl H).continuous.comp
        (continuous_fst.prodMk (C.deck.continuous.comp continuous_snd)))⟩
  have he : D = C.liftMap hl H := by
    apply C.liftMap_unique hl H D
    · intro y
      change C.deck (C.extendedLift hl H (0, C.deck y)) = y
      rw [C.extendedLift_initial, C.deck_square]
    · intro s y
      change C.p (C.deck (C.extendedLift hl H (s, C.deck y))) = _
      rw [deck_over, C.extendedLift_over, deck_over]
  have he' := congrArg (fun F : C(unitInterval × Space, Space) ↦ C.deck (F (t, x))) he
  change C.liftMap hl H (t, C.deck x) = C.deck (C.liftMap hl H (t, x))
  simpa only [D, ContinuousMap.coe_mk, C.deck_square] using he'

/-- Transport of preimages needs no invariance hypothesis on the subset. -/
theorem liftIsotopy_image_preimage (C : Cover) (hl : UnbranchedHomotopyLifting)
    (H : AmbientIsotopy MarkedSphere.marks) (t : unitInterval) (Z : Set Sphere) :
    (C.liftIsotopy hl H).slice t '' (C.p ⁻¹' Z) = C.p ⁻¹' (H.slice t '' Z) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨C.p y, hy, C.liftIsotopy_over hl H t y |>.symm⟩
  · rintro ⟨b, hb, hbx⟩
    let y := ((C.liftIsotopy hl H).slice t).symm x
    have hpy : C.p y = b := by
      apply (H.slice t).injective
      rw [← C.liftIsotopy_over hl H t y]
      simpa only [y, Homeomorph.apply_symm_apply] using hbx.symm
    refine ⟨y, ?_, Homeomorph.apply_symm_apply _ x⟩
    change C.p y ∈ Z
    rw [hpy]
    exact hb

theorem isotopic_preimages (C : Cover) (hl : UnbranchedHomotopyLifting)
    {Z Z' : Set Sphere} (h : AmbientIsotopic MarkedSphere.marks Z Z') :
    SurfaceCurves.Isotopic (C.p ⁻¹' Z) (C.p ⁻¹' Z') := by
  obtain ⟨H, hH⟩ := h
  refine ⟨C.liftMotion hl H, ?_⟩
  change (C.liftIsotopy hl H).slice 1 '' (C.p ⁻¹' Z) = _
  rw [C.liftIsotopy_image_preimage, hH]

end Cover

/-- H is used only to obtain a cover, and HL only on its punctured total
space. No Birman--Hilden or curve-dictionary premise occurs here. -/
theorem lifting_from_H_HL (hH : CoverExists) (hl : UnbranchedHomotopyLifting)
    (H : AmbientIsotopy MarkedSphere.marks) :
    ∃ C : Cover, ∃! L : AmbientIsotopy C.weierstrass,
      ∀ t x, C.p (L.slice t x) = H.slice t (C.p x) := by
  obtain ⟨C⟩ := hH
  exact ⟨C, C.ambient_isotopy_lifting hl H⟩

end Topo.GenusTwoCoverInputs
