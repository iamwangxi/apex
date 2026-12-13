import Topo.CappedTorusRelations
import Mathlib.Topology.Separation.Regular

/-! Closedness of the polygon relation and Hausdorffness of its actual quotient. -/
noncomputable section
open Set Topology

namespace Topo.CappedTorusModel.CappedPolygon

theorem vertices_finite : vertices.Finite := Set.finite_range vertex

theorem paired_isClosed : IsClosed {p : Disk × Disk | Paired p.1 p.2} := by
  have he : {p : Disk × Disk | Paired p.1 p.2} =
      ⋃ k : Fin 4, Set.range (fun t : unitInterval ↦
        (edge k t, edge (mate k) (unitInterval.symm t))) := by
    ext p
    simp only [mem_ofPred_eq, Set.mem_iUnion, Set.mem_range, Paired]
    constructor
    · rintro ⟨k, t, hx, hy⟩
      exact ⟨k, t, Prod.ext hx.symm hy.symm⟩
    · rintro ⟨k, t, he⟩
      exact ⟨k, t, (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩
  rw [he]
  apply isClosed_iUnion_of_finite
  intro k
  exact (isCompact_range ((edge_continuous k).prodMk
    ((edge_continuous (mate k)).comp unitInterval.continuous_symm))).isClosed

theorem polygon_relation_isClosed :
    IsClosed {p : Disk × Disk | projection p.1 = projection p.2} := by
  have he : {p : Disk × Disk | projection p.1 = projection p.2} =
      {p : Disk × Disk | p.1 = p.2} ∪
      ({p : Disk × Disk | Paired p.1 p.2} ∪ vertices ×ˢ vertices) := by
    ext p
    exact projection_eq_normalForm _ _
  rw [he]
  exact (isClosed_eq continuous_fst continuous_snd).union
    (paired_isClosed.union (vertices_finite.isClosed.prod vertices_finite.isClosed))

theorem projection_fiber_isClosed (x : Disk) :
    IsClosed {y : Disk | projection x = projection y} :=
  polygon_relation_isClosed.preimage (continuous_const.prodMk continuous_id)

theorem projection_isClosedMap : IsClosedMap projection := by
  intro A hA
  apply isQuotientMap_quotient_mk'.isCoinducing.isClosed_preimage.mp
  change IsClosed (projection ⁻¹' (projection '' A))
  have he : projection ⁻¹' (projection '' A) =
      Prod.snd '' ({p : Disk × Disk | projection p.1 = projection p.2} ∩
        (A ×ˢ Set.univ)) := by
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨(x, y), ⟨hxy, hx, trivial⟩, rfl⟩
    · rintro ⟨⟨x, z⟩, ⟨hxz, hx, _⟩, rfl⟩
      exact ⟨x, hx, hxz⟩
  rw [he]
  exact isClosedMap_snd_of_compactSpace _
    (polygon_relation_isClosed.inter (hA.prod isClosed_univ))

/-- The four-edge quotient is Hausdorff; no regularity hypothesis is used. -/
instance spaceT2 : T2Space Space where
  t2 := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := projection_surjective x
    obtain ⟨b, rfl⟩ := projection_surjective y
    have hd : Disjoint {z : Disk | projection a = projection z}
        {z : Disk | projection b = projection z} := by
      apply Set.disjoint_left.mpr
      intro z haz hbz
      exact hxy (haz.trans hbz.symm)
    obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ :=
      normal_separation (projection_fiber_isClosed a) (projection_fiber_isClosed b) hd
    refine ⟨(projection '' Uᶜ)ᶜ, (projection '' Vᶜ)ᶜ,
      (projection_isClosedMap _ hU.isClosed_compl).isOpen_compl,
      (projection_isClosedMap _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
    · rintro ⟨z, hz, hza⟩
      exact hz (haU hza.symm)
    · rintro ⟨z, hz, hzb⟩
      exact hz (hbV hzb.symm)
    · apply Set.disjoint_left.mpr
      intro z hzU hzV
      obtain ⟨c, rfl⟩ := projection_surjective z
      have hcU : c ∈ U := by
        by_contra hc
        exact hzU ⟨c, hc, rfl⟩
      have hcV : c ∈ V := by
        by_contra hc
        exact hzV ⟨c, hc, rfl⟩
      exact Set.disjoint_left.mp hUV hcU hcV

theorem hausdorff : T2Space Space := inferInstance

end Topo.CappedTorusModel.CappedPolygon
