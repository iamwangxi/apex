import Topo.LoopBandCoordinates
import Topo.LoopFilledSphere

/-! Normalize original based loops through the actual one-vertex disk and
central band. The ambient target fills only the common marked base point. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.ClassicalInputs.RegularNeighborhood
open MarkedSphere RealRibbon Topo.LoopPaths
variable {E : Type} [Fintype E] {G : ArcSystem E}
  (N : RegularNeighborhood G) [Subsingleton G.Vertex] (v : G.Vertex)

theorem carrier_avoids_other_marks {x : Space} (hx : x ∈ N.carrier) :
    x ∉ marks \ {mark v.1} := by
  intro hm
  have hv := N.marks_exact ▸ (show x ∈ N.carrier ∩ marks from ⟨hx, hm.1⟩)
  obtain ⟨q, hq, heq⟩ := hv
  have hqv : q = v.1 := congrArg Subtype.val (Subsingleton.elim (⟨q, hq⟩ : G.Vertex) v)
  exact hm.2 (by simp only [Set.mem_singleton_iff, ← heq, hqv])

def filledDisk : C(ClosedDisc, FilledSphere v.1) :=
  ⟨fun z ↦ ⟨N.vertexDisk v z, N.carrier_avoids_other_marks v (by
      rw [N.union]
      exact Or.inl (Set.mem_iUnion.mpr ⟨v, Set.mem_range_self z⟩))⟩,
    (N.vertex_embedding v).continuous.subtype_mk _⟩

def filledBand (e : E) : C(Rectangle, FilledSphere v.1) :=
  ⟨fun z ↦ ⟨N.band e z, N.carrier_avoids_other_marks v (by
      rw [N.union]
      exact Or.inr (Set.mem_iUnion.mpr ⟨e, Set.mem_range_self z⟩))⟩,
    (N.band_embedding e).continuous.subtype_mk _⟩

theorem filledDisk_embedding : IsEmbedding (N.filledDisk v) := by
  apply Topology.IsEmbedding.of_comp (N.filledDisk v).continuous continuous_subtype_val
  exact (N.vertex_embedding v).isEmbedding

theorem filledDisk_center : N.filledDisk v discCenter = filledBase v.1 :=
  Subtype.ext (N.vertex_center v)

theorem mem_filledDisk {x : FilledSphere v.1}
    (hx : x.1 ∈ Set.range (N.vertexDisk v)) : x ∈ Set.range (N.filledDisk v) := by
  obtain ⟨z, hz⟩ := hx
  exact ⟨z, Subtype.ext hz⟩

def diskCoordinate (x : FilledSphere v.1) (hx : x ∈ Set.range (N.filledDisk v)) : ClosedDisc :=
  (N.filledDisk_embedding v).toHomeomorph.symm ⟨x, hx⟩

theorem diskCoordinate_image (x : FilledSphere v.1) (hx : x ∈ Set.range (N.filledDisk v)) :
    N.filledDisk v (N.diskCoordinate v x hx) = x := by
  change ((N.filledDisk_embedding v).toHomeomorph
    ((N.filledDisk_embedding v).toHomeomorph.symm _)).1 = _
  rw [Homeomorph.apply_symm_apply]

def connector (x : FilledSphere v.1) (hx : x ∈ Set.range (N.filledDisk v)) :
    Path (filledBase v.1) x :=
  ((discPath discCenter (N.diskCoordinate v x hx)).map (N.filledDisk v).continuous).cast
    (N.filledDisk_center v).symm (N.diskCoordinate_image v x hx).symm

theorem connector_range (x : FilledSphere v.1) (hx : x ∈ Set.range (N.filledDisk v))
    (s : unitInterval) : N.connector v x hx s ∈ Set.range (N.filledDisk v) := by
  exact Set.mem_range_self _

def centerPath (e : E) (b : Bool) :
    Path (N.filledBand v e (orient b 0, mid)) (N.filledBand v e (orient b 1, mid)) where
  toFun t := N.filledBand v e (orient b t, mid)
  continuous_toFun := (N.filledBand v e).continuous.comp ((orient_continuous b).prodMk continuous_const)
  source' := rfl
  target' := rfl

theorem centerPath_endpoint (e : E) (b : Bool) (h : unitInterval) (hh : h = 0 ∨ h = 1) :
    N.filledBand v e (orient b h, mid) ∈ Set.range (N.filledDisk v) := by
  apply N.mem_filledDisk v
  rcases hh with rfl | rfl <;> cases b <;>
    simp only [orient, Bool.false_eq_true, ↓reduceIte, unitInterval.symm_zero, unitInterval.symm_one]
  · exact (N.center_endpoints_disk v e).1
  · exact (N.center_endpoints_disk v e).2
  · exact (N.center_endpoints_disk v e).2
  · exact (N.center_endpoints_disk v e).1

def centerLoop (e : E) (b : Bool) : Path (filledBase v.1) (filledBase v.1) :=
  (N.connector v _ (N.centerPath_endpoint v e b 0 (Or.inl rfl))).trans
    ((N.centerPath v e b).trans
      (N.connector v _ (N.centerPath_endpoint v e b 1 (Or.inr rfl))).symm)

theorem normalize_ordered_loop (e : E) (w : CircleWitness (G.arc e).1)
    (O : OrderedBand N e w) :
    (cutCircle w v.1 (N.circle_base v e w)).Homotopic (N.centerLoop v e O.direction) := by
  let p := filledBase v.1
  let g : C(unitInterval, FilledSphere v.1) :=
    (circleFilled w v.1 (N.circle_base v e w)).comp ⟨circleCut, circleCut_continuous⟩
  let a := O.time 0
  let b := O.time 1
  let x := N.filledBand v e (orient O.direction 0, mid)
  let y := N.filledBand v e (orient O.direction 1, mid)
  have hg0 : p = g 0 := (cutCircle w v.1 (N.circle_base v e w)).source.symm
  have hg1 : p = g 1 := (cutCircle w v.1 (N.circle_base v e w)).target.symm
  have hga : x = g a := Subtype.ext (O.param 0).symm
  have hgb : y = g b := Subtype.ext (O.param 1).symm
  let A : Path p x := (subPath g 0 a).cast hg0 hga
  let M : Path x y := (subPath g a b).cast hga hgb
  let B : Path y p := (subPath g b 1).cast hgb hg1
  have hsplit : (cutCircle w v.1 (N.circle_base v e w)).Homotopic (A.trans (M.trans B)) := by
    have hs := ((Path.Homotopic.refl (subPath g 0 a)).hcomp (subPath_chain g a b 1)).trans
      (subPath_chain g 0 a 1)
    have hs' := hs.symm.pathCast hg0 hg1
    have hfull : (subPath g 0 1).cast hg0 hg1 = cutCircle w v.1 (N.circle_base v e w) := by
      apply Path.ext
      funext t
      have hi : intervalPath 0 1 t = t := by apply Subtype.ext; simp [intervalPath]
      change g (intervalPath 0 1 t) = _
      rw [hi]
      rfl
    have hj : (((subPath g 0 a).trans ((subPath g a b).trans (subPath g b 1))).cast hg0 hg1) =
        A.trans (M.trans B) := by
      apply Path.ext
      funext t
      rfl
    rw [hfull, hj] at hs'
    exact hs'
  have hA : A.Homotopic (N.connector v x (N.centerPath_endpoint v e O.direction 0 (Or.inl rfl))) := by
    apply paths_in_disk (N.filledDisk v) (N.filledDisk_embedding v)
    · intro t
      apply N.mem_filledDisk v
      apply N.cut_outside_ordered_band_in_disk v e w O
      left
      change ((1 - (t : ℝ)) * 0 + (t : ℝ) * (a : ℝ)) ≤ (a : ℝ)
      have ha := a.2.1
      have ht := t.2.2
      nlinarith
    · exact N.connector_range v x _
  have hB : B.Homotopic (N.connector v y (N.centerPath_endpoint v e O.direction 1 (Or.inr rfl))).symm := by
    apply paths_in_disk (N.filledDisk v) (N.filledDisk_embedding v)
    · intro t
      apply N.mem_filledDisk v
      apply N.cut_outside_ordered_band_in_disk v e w O
      right
      change (b : ℝ) ≤ (1 - (t : ℝ)) * b + (t : ℝ) * 1
      have hb := b.2.2
      have ht := t.2.1
      nlinarith
    · intro t
      exact N.connector_range v y _ (unitInterval.symm t)
  have hM : M.Homotopic (N.centerPath v e O.direction) := by
    let T : Path a b := {
      toFun t := O.time t
      continuous_toFun := O.time.continuous
      source' := rfl
      target' := rfl }
    let : ContractibleSpace unitInterval :=
      (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    have ht := (SimplyConnectedSpace.paths_homotopic (intervalPath a b) T).map g
    have ht' := ht.pathCast hga hgb
    have he : (T.map g.continuous).cast hga hgb = N.centerPath v e O.direction := by
      apply Path.ext
      funext t
      apply Subtype.ext
      exact O.param t
    rw [he] at ht'
    exact ht'
  exact hsplit.trans (hA.hcomp (hM.hcomp hB))

theorem normalize_loop_exists (e : E) (w : CircleWitness (G.arc e).1) :
    ∃ b, (cutCircle w v.1 (N.circle_base v e w)).Homotopic (N.centerLoop v e b) := by
  obtain ⟨O⟩ := N.orderedBand_exists v e w
  exact ⟨O.direction, N.normalize_ordered_loop v e w O⟩

theorem normalize_loop_to_direction (e : E) (w : CircleWitness (G.arc e).1) (b : Bool) :
    ∃ w' : CircleWitness (G.arc e).1,
      (cutCircle w' v.1 (N.circle_base v e w')).Homotopic (N.centerLoop v e b) := by
  obtain ⟨O⟩ := N.orderedBand_exists v e w
  by_cases hb : O.direction = b
  · exact ⟨w, by simpa only [hb] using N.normalize_ordered_loop v e w O⟩
  · have hb' : (!O.direction) = b := by cases h : O.direction <;> cases b <;> simp_all
    refine ⟨w.reverse, ?_⟩
    have hh := N.normalize_ordered_loop v e w.reverse O.reversed
    change (cutCircle w.reverse v.1 (N.circle_base v e w.reverse)).Homotopic
      (N.centerLoop v e !O.direction) at hh
    rw [hb'] at hh
    exact hh

end Topo.ClassicalInputs.RegularNeighborhood
