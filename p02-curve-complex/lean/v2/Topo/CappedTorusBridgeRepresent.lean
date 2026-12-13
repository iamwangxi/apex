import Topo.CappedTorusBridgeIntersection

/-! R1 as a standalone statement: every essential isotopy class of the closed standard torus
has a representative that avoids the WHOLE closed filling disk (not just a point). -/
noncomputable section
open Set Topology

namespace Topo.CappedTorusBridge
open SurfaceCurves CappedTorusModel CappedTorusModel.CappedPolygon

theorem exists_representative_avoiding_disk (hJ : GenusTwoSphereClassical.Jordan)
    (a : Class StandardTorus) :
    ∃ v : Curve StandardTorus, classOf v = a ∧ Disjoint v.1 fillingDisk ∧
      v.1 ⊆ standardInclude '' OneHoledTorus.inside := by
  obtain ⟨u, rfl⟩ := exists_representative a
  obtain ⟨Ψ, hΨ, _⟩ := exists_motion_avoiding_pair hJ u u
  refine ⟨u.mapHomeomorph (Ψ.slice 1), (classOf_eq_iff _ _).mpr (Isotopic.symm ⟨Ψ, rfl⟩), hΨ, ?_⟩
  intro y hy
  rw [← fillingDisk_compl]
  exact Set.disjoint_left.mp hΨ hy

end Topo.CappedTorusBridge
