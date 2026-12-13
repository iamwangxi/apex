import Topo.GenusTwoClassicalInputs
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.PathConnected

/-! Elementary topology and the conditional geometric proof of Lemma 6.4.
Only the named classical propositions appear as explicit theorem arguments.
-/
noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.SurfaceCurves
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

theorem Curve.nonempty (c : Curve X) : c.1.Nonempty := by
  obtain ⟨w⟩ := c.2.1
  rw [← w.image]
  exact Set.range_nonempty w.param

theorem Curve.preconnected (c : Curve X) : IsPreconnected c.1 := by
  obtain ⟨w⟩ := c.2.1
  rw [← w.image]
  exact isPreconnected_range w.embedding.continuous

def Curve.mapHomeomorph (c : Curve X) (h : X ≃ₜ X) : Curve X :=
  ⟨h '' c.1, by
    obtain ⟨w⟩ := c.2.1
    exact ⟨⟨h ∘ w.param, h.isEmbedding.comp w.embedding,
      by simpa only [Set.range_comp] using congrArg (Set.image h) w.image⟩⟩, by
      rintro ⟨f, hf, he⟩
      apply c.2.2
      refine ⟨h.symm ∘ f, h.symm.isEmbedding.comp hf, ?_⟩
      calc
        (h.symm ∘ f) '' GenusTwo.diskBoundary = h.symm '' (f '' GenusTwo.diskBoundary) := by
          simpa only [Function.comp_def] using
            (Set.image_image h.symm f GenusTwo.diskBoundary).symm
        _ = h.symm '' (h '' c.1) := by rw [he]
        _ = c.1 := by rw [Set.image_image]; simp⟩

theorem classOf_motion (c : Curve X) (H : Motion X) :
    classOf (c.mapHomeomorph (H.slice 1)) = classOf c :=
  (classOf_eq_iff _ _).mpr (Isotopic.symm ⟨H, rfl⟩)

theorem disjoint_fixed_representative (c : Curve X) (a : Class X)
    (hi : intersection (classOf c) a = 0) :
    ∃ d : Curve X, classOf d = a ∧ Disjoint c.1 d.1 := by
  obtain ⟨c', d', hc, hd, hdis⟩ := (intersection_zero_iff _ _).mp hi
  obtain ⟨H, hH⟩ := (classOf_eq_iff c' c).mp hc
  refine ⟨d'.mapHomeomorph (H.slice 1), (classOf_motion d' H).trans hd, ?_⟩
  rw [← hH]
  apply Set.disjoint_left.mpr
  rintro x ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩
  have hyz : y = z := (H.slice 1).injective (hyx.trans hzx.symm)
  exact Set.disjoint_left.mp hdis hy (hyz.symm ▸ hz)

theorem annulus_map {Z W : Set Y} {e : Y → X} (he : IsEmbedding e)
    (h : AnnulusBetween Z W) : AnnulusBetween (e '' Z) (e '' W) := by
  obtain ⟨f, hf, h0, h1⟩ := h
  refine ⟨e ∘ f, he.comp hf, ?_, ?_⟩
  · simpa only [Function.comp_def, Set.range_comp, h0] using
      (Set.range_comp e (fun z ↦ f (z, 0)))
  · simpa only [Function.comp_def, Set.range_comp, h1] using
      (Set.range_comp e (fun z ↦ f (z, 1)))

/-- Pure embedding theory proves the "subsurface pullback" input. -/
theorem curve_pullback (e : Y → X) (he : IsEmbedding e) (c : Curve X)
    (hc : c.1 ⊆ Set.range e) :
    ∃ d : Curve Y, d.1 = e ⁻¹' c.1 ∧ e '' d.1 = c.1 := by
  obtain ⟨w⟩ := c.2.1
  have hpm (z : Circle) : w.param z ∈ c.1 :=
    (Set.ext_iff.mp w.image (w.param z)).mp ⟨z, rfl⟩
  let f : Circle → Set.range e := fun z ↦ ⟨w.param z, hc (hpm z)⟩
  have hf : IsEmbedding f := w.embedding.codRestrict _ _
  let g : Circle → Y := he.toHomeomorph.symm ∘ f
  have hg : IsEmbedding g := he.toHomeomorph.symm.isEmbedding.comp hf
  have heg (z : Circle) : e (g z) = w.param z := by
    have h := congrArg Subtype.val (he.toHomeomorph.apply_symm_apply (f z))
    simpa only [IsEmbedding.toHomeomorph_apply_coe, g, f, Function.comp_def] using h
  have hr : Set.range g = e ⁻¹' c.1 := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      change e (g z) ∈ c.1
      rw [heg]
      exact hpm z
    · intro hy
      obtain ⟨z, hz⟩ := (Set.ext_iff.mp w.image (e y)).mpr hy
      exact ⟨z, he.injective ((heg z).trans hz)⟩
  have hn : ¬ BoundsDisk (e ⁻¹' c.1) := by
    rintro ⟨p, hp, hb⟩
    apply c.2.2
    refine ⟨e ∘ p, he.comp hp, ?_⟩
    calc
      (e ∘ p) '' GenusTwo.diskBoundary = e '' (p '' GenusTwo.diskBoundary) := by
        simpa only [Function.comp_def] using (Set.image_image e p GenusTwo.diskBoundary).symm
      _ = e '' (e ⁻¹' c.1) := by rw [hb]
      _ = c.1 := Set.image_preimage_eq_of_subset hc
  exact ⟨⟨e ⁻¹' c.1, ⟨⟨g, hg, hr⟩⟩, hn⟩, rfl,
    Set.image_preimage_eq_of_subset hc⟩

end Topo.SurfaceCurves

namespace Topo.GenusTwo
open SurfaceCurves

theorem disk_connected : IsConnected (Metric.closedBall (0 : ℂ) 1) :=
  (convex_closedBall (0 : ℂ) 1).isConnected ⟨0, by simp⟩

instance : ConnectedSpace Disk := isConnected_iff_connectedSpace.mp disk_connected
instance : ConnectedSpace Space := projection_surjective.connectedSpace projection_continuous

theorem Cut.include_range {a : Curve} (D : Cut a) (b : Bool) :
    Set.range (D.include b) = closure (D.side b) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (D.chart b y).2
  · intro hx
    obtain ⟨y, hy⟩ := (D.chart b).surjective ⟨x, hx⟩
    exact ⟨y, congrArg Subtype.val hy⟩

theorem Cut.side_avoids {a : Curve} (D : Cut a) (b : Bool) : D.side b ⊆ a.1ᶜ := by
  intro x hx
  rw [← D.cover]
  cases b
  · exact Or.inl hx
  · exact Or.inr hx

theorem Cut.localize {a c : Curve} (D : Cut a) (hd : Disjoint a.1 c.1) :
    ∃ b, c.1 ⊆ D.side b := by
  have hs : c.1 ⊆ D.side false ∪ D.side true := by
    rw [D.cover]
    exact hd.subset_compl_left
  rcases c.preconnected.subset_or_subset (D.open_side false) (D.open_side true)
      D.disjoint hs with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

theorem subsurfacePullback : GenusTwoInputs.SubsurfacePullback := by
  intro a c D b hc
  have hr : c.1 ⊆ Set.range (D.include b) := by
    rw [D.include_range]
    exact hc.trans subset_closure
  obtain ⟨d, hd, he⟩ := curve_pullback (D.include b) (D.include_embedding b) c hr
  refine ⟨d, ?_, he⟩
  intro y hy
  have hy' : y ∈ D.include b ⁻¹' c.1 := by simpa only [hd] using hy
  have hys : D.include b y ∈ D.side b := hc hy'
  rw [← D.include_inside] at hys
  obtain ⟨z, hz, hzy⟩ := hys
  exact (D.include_embedding b).injective hzy ▸ hz

/-- Connected complements glue across the common boundary circle. This
replaces a homology-direct-summand argument and is proved, not frozen. -/
theorem Cut.complement_preconnected {a : Curve} (D : Cut a) (b : Bool)
    (d : SurfaceCurves.Curve OneHoledTorus.Space)
    (hdi : d.1 ⊆ OneHoledTorus.inside) (hd : IsPreconnected d.1ᶜ) :
    IsPreconnected (D.include b '' d.1)ᶜ := by
  let Z := D.include b '' d.1
  have hZ : Z ⊆ D.side b := by
    rw [← D.include_inside]
    exact Set.image_mono hdi
  have hc : closure (D.side b) ∪ closure (D.side (!b)) = Set.univ := by
    cases b
    · exact D.closure_cover
    · simpa only [Bool.not_true, Set.union_comm] using D.closure_cover
  have hi : closure (D.side b) ∩ closure (D.side (!b)) = a.1 := by
    cases b
    · exact D.closure_inter
    · simpa only [Bool.not_true, Set.inter_comm] using D.closure_inter
  have hzB : Disjoint Z (closure (D.side (!b))) := by
    apply Set.disjoint_left.mpr
    intro x hx hxB
    have hxa : x ∈ a.1 :=
      (Set.ext_iff.mp hi x).mp ⟨subset_closure (hZ hx), hxB⟩
    exact D.side_avoids b (hZ hx) hxa
  have he : (D.include b '' d.1ᶜ) ∪ closure (D.side (!b)) = Zᶜ := by
    rw [Set.image_compl_eq_range_sdiff_image (D.include_embedding b).injective,
      D.include_range]
    ext x
    have hcover : x ∈ closure (D.side b) ∨ x ∈ closure (D.side (!b)) := by
      rw [← Set.mem_union, hc]
      trivial
    have hdis : x ∈ Z → x ∉ closure (D.side (!b)) :=
      fun hx ↦ Set.disjoint_left.mp hzB hx
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff]
    tauto
  have hp : IsPreconnected (D.include b '' d.1ᶜ) :=
    hd.image _ (D.include_embedding b).continuous.continuousOn
  have hq : IsPreconnected (closure (D.side (!b))) :=
    (D.connected_side (!b)).isPreconnected.closure
  obtain ⟨x, hxa⟩ := a.nonempty
  have hxAB : x ∈ closure (D.side b) ∩ closure (D.side (!b)) :=
    (Set.ext_iff.mp hi x).mpr hxa
  have hxnotZ : x ∉ Z := fun hx ↦ D.side_avoids b (hZ hx) hxa
  have hxP : x ∈ D.include b '' d.1ᶜ := by
    rw [Set.image_compl_eq_range_sdiff_image (D.include_embedding b).injective,
      D.include_range]
    exact ⟨hxAB.1, hxnotZ⟩
  rw [← he]
  exact hp.union' ⟨x, hxP, hxAB.2⟩ hq

end Topo.GenusTwo

namespace Topo.GenusTwoInputs
open SurfaceCurves GenusTwo

theorem adjacent_separating_intersection_zero (hG : GeneralPosition)
    (hP : SeparatingParity) {a b : Vertex} (ha : Separating a)
    (hi : intersection a b ≤ 1) : intersection a b = 0 := by
  obtain ⟨c, d, hc, hd, ht, hn⟩ := intersection_attained (hG a b)
  have hsc : Separates c.1 := by simpa only [← hc, separating_classOf] using ha
  have hp := hP c d ht hsc
  have hn1 : (c.1 ∩ d.1).ncard ≤ 1 := by
    rw [hn] at hi
    exact_mod_cast hi
  have hn0 : (c.1 ∩ d.1).ncard = 0 := by
    obtain ⟨k, hk⟩ := hp
    omega
  rw [hn, hn0]
  rfl

theorem disjoint_separating_classes_equal (hC : SeparatingCut)
    (hT : TorusDichotomy) (hA : AnnulusIsotopy)
    (c d : Curve) (hc : Separates c.1) (hd : Separates d.1)
    (hdis : Disjoint c.1 d.1) : classOf c = classOf d := by
  obtain ⟨D⟩ := hC c hc
  obtain ⟨b, hb⟩ := D.localize hdis
  obtain ⟨e, hei, he⟩ := subsurfacePullback c d D b hb
  rcases hT e hei with hpar | hconn
  · have hm := annulus_map (D.include_embedding b) hpar
    rw [he, D.include_boundary] at hm
    exact (classOf_eq_iff c d).mpr (hA d c hm).symm
  · apply False.elim
    apply hd
    rw [← he]
    exact D.complement_preconnected b e hei hconn

/-- Lemma 6.4, conditional only on five separate classical inputs. -/
theorem separating_independent (hG : GeneralPosition) (hP : SeparatingParity)
    (hC : SeparatingCut) (hT : TorusDichotomy) (hA : AnnulusIsotopy) :
    K.IndependentVertices Sep := by
  intro a ha b hb hab hedge
  have hi := (C1_edge_iff hab).mp hedge
  have hzero := adjacent_separating_intersection_zero hG hP ha hi
  obtain ⟨c, d, hc, hd, hdis⟩ := (intersection_zero_iff a b).mp hzero
  have hsc : Separates c.1 := by
    change Separating a at ha
    simpa only [← hc, separating_classOf] using ha
  have hsd : Separates d.1 := by
    change Separating b at hb
    simpa only [← hd, separating_classOf] using hb
  have heq := disjoint_separating_classes_equal hC hT hA c d hsc hsd hdis
  exact hab (hc.symm.trans (heq.trans hd))

end Topo.GenusTwoInputs
