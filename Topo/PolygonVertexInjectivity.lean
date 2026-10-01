import Topo.PolygonVertexSquare

/-! Injectivity of the vertex square map in the specified polygon quotient. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwo

theorem halfDiamond_boundary_cases (p : halfDiamond) (hp : p.1.2.1 = 0) :
    ∃ s : CornerDepth, p = outgoingCornerPoint s ∨ p = incomingCornerPoint s := by
  by_cases hu : 0 ≤ p.1.1.1
  · let s : CornerDepth := ⟨p.1.1.1, hu, p.1.1.2.2⟩
    refine ⟨s, Or.inl ?_⟩
    apply Subtype.ext
    exact Prod.ext (Subtype.ext rfl) (Subtype.ext hp)
  · let s : CornerDepth := ⟨-p.1.1.1, by linarith, by linarith [p.1.1.2.1]⟩
    refine ⟨s, Or.inr ?_⟩
    apply Subtype.ext
    exact Prod.ext (Subtype.ext (by change p.1.1.1 = -(-p.1.1.1); ring)) (Subtype.ext hp)

theorem cornerTime_strict (s : CornerDepth) (hs : 0 < s.1) :
    (0 : ℝ) < cornerTime s ∧ (cornerTime s : ℝ) < 1 :=
  ⟨hs, by change s.1 < 1; linarith [s.2.2]⟩

theorem cornerTime_symm_strict (s : CornerDepth) (hs : 0 < s.1) :
    (0 : ℝ) < unitInterval.symm (cornerTime s) ∧
      (unitInterval.symm (cornerTime s) : ℝ) < 1 := by
  rw [unitInterval.coe_symm_eq]
  have ht := cornerTime_strict s hs
  constructor <;> linarith

theorem cornerMap_zero_plot (i : Fin 8) (p : halfDiamond)
    (h : cornerMap (cornerOrder i) p = singularVertex) : vertexPlot i p = (0, 0) := by
  have hv : cornerDiskMap (cornerOrder i) p ∈ vertices :=
    (vertex_fiber 0 _).mp h.symm
  obtain ⟨k, hk⟩ := hv
  have hd : p.1.2.1 = 0 := by
    have hn := congrArg (fun z : Disk ↦ ‖z.1‖) hk
    rw [cornerDiskMap_norm] at hn
    have hb : ‖(vertex k).1‖ = 1 := edge_on_boundary k 0
    linarith
  obtain ⟨s, rfl | rfl⟩ := halfDiamond_boundary_cases p hd
  · rw [cornerMap_outgoing] at h
    have he := (edge_mem_vertices_iff (cornerOrder i) (cornerTime s)).mp
      ((vertex_fiber 0 _).mp h.symm)
    have hs0 : s.1 = 0 := by
      rcases he with he | he
      · exact congrArg (fun t : unitInterval ↦ (t : ℝ)) he
      · have ht := congrArg (fun t : unitInterval ↦ (t : ℝ)) he
        change s.1 = 1 at ht
        linarith [s.2.2]
    rw [vertexPlot_outgoing, hs0]
    simp
  · rw [cornerMap_incoming] at h
    have he := (edge_mem_vertices_iff (cornerOrder i - 1) (unitInterval.symm (cornerTime s))).mp
      ((vertex_fiber 0 _).mp h.symm)
    have hs0 : s.1 = 0 := by
      rcases he with he | he
      · have ht := congrArg (fun t : unitInterval ↦ (t : ℝ)) he
        rw [unitInterval.coe_symm_eq] at ht
        change 1 - s.1 = 0 at ht
        linarith [s.2.2]
      · have ht := congrArg (fun t : unitInterval ↦ (t : ℝ)) he
        rw [unitInterval.coe_symm_eq] at ht
        change 1 - s.1 = 1 at ht
        linarith
    rw [vertexPlot_incoming, hs0]
    simp

theorem outgoing_corner_ne_vertex_pos (k : Fin 8) (s : CornerDepth)
    (h : cornerMap k (outgoingCornerPoint s) ≠ singularVertex) : 0 < s.1 := by
  by_contra hs
  have hs0 : s.1 = 0 := le_antisymm (le_of_not_gt hs) s.2.1
  apply h
  rw [cornerMap_outgoing, show cornerTime s = 0 from Subtype.ext hs0]
  exact vertex_projection k

theorem incoming_corner_ne_vertex_pos (k : Fin 8) (s : CornerDepth)
    (h : cornerMap k (incomingCornerPoint s) ≠ singularVertex) : 0 < s.1 := by
  by_contra hs
  have hs0 : s.1 = 0 := le_antisymm (le_of_not_gt hs) s.2.1
  apply h
  rw [cornerMap_incoming, show cornerTime s = 0 from Subtype.ext hs0,
    unitInterval.symm_zero, edge_one, sub_add_cancel]
  exact vertex_projection k

theorem plots_incoming_outgoing {i j : Fin 8} {s t : CornerDepth}
    (hs : 0 < s.1) (ht : 0 < t.1)
    (h : cornerMap (cornerOrder i) (incomingCornerPoint s) =
      cornerMap (cornerOrder j) (outgoingCornerPoint t)) :
    vertexPlot i (incomingCornerPoint s) = vertexPlot j (outgoingCornerPoint t) := by
  rw [cornerMap_incoming, cornerMap_outgoing] at h
  rcases (edge_interior_fiber _ _ (cornerTime_symm_strict s hs) _).mp h with he | he
  · have he' := (edge_interior_unique (cornerTime_strict t ht) he).2
    have hev := congrArg (fun z : unitInterval ↦ (z : ℝ)) he'
    rw [unitInterval.coe_symm_eq] at hev
    change t.1 = 1 - s.1 at hev
    exfalso
    linarith [s.2.2, t.2.2]
  · have he' := edge_interior_unique (cornerTime_strict t ht) he
    have hij : j = i + 1 := cornerOrder_bijective.injective (by
      rw [← cornerOrder_next]
      exact he'.1)
    have hst : t = s := Subtype.ext (by
      have hv := congrArg (fun z : unitInterval ↦ (z : ℝ)) he'.2
      simpa only [unitInterval.symm_symm, cornerTime] using hv)
    subst j
    subst t
    exact vertexPlot_seam i s

theorem vertexPlot_eq_of_cornerMap_eq (i j : Fin 8) (p q : halfDiamond)
    (h : cornerMap (cornerOrder i) p = cornerMap (cornerOrder j) q) :
    vertexPlot i p = vertexPlot j q := by
  by_cases hv : cornerMap (cornerOrder i) p = singularVertex
  · rw [cornerMap_zero_plot i p hv, cornerMap_zero_plot j q (h.symm.trans hv)]
  have hw : cornerMap (cornerOrder j) q ≠ singularVertex := fun hq ↦ hv (h.trans hq)
  rcases related_eq_or_boundary ((projection_eq_iff _ _).mp h) with he | he
  · have he' := @cornerDiskMap_injective (cornerOrder i, p) (cornerOrder j, q) he
    have hij := cornerOrder_bijective.injective (Prod.mk.inj he').1
    have hpq := (Prod.mk.inj he').2
    subst j
    subst q
    rfl
  · have hd : p.1.2.1 = 0 := by
      have hp := he.1
      change ‖(cornerDiskMap (cornerOrder i) p).1‖ = 1 at hp
      rw [cornerDiskMap_norm] at hp
      linarith
    have hd' : q.1.2.1 = 0 := by
      have hq := he.2
      change ‖(cornerDiskMap (cornerOrder j) q).1‖ = 1 at hq
      rw [cornerDiskMap_norm] at hq
      linarith
    obtain ⟨s, rfl | rfl⟩ := halfDiamond_boundary_cases p hd
    · obtain ⟨t, rfl | rfl⟩ := halfDiamond_boundary_cases q hd'
      · have hs := outgoing_corner_ne_vertex_pos _ s hv
        have ht := outgoing_corner_ne_vertex_pos _ t hw
        rw [cornerMap_outgoing, cornerMap_outgoing] at h
        rcases (edge_interior_fiber _ _ (cornerTime_strict s hs) _).mp h with he | he
        · have he' := edge_interior_unique (cornerTime_strict s hs) he.symm
          have hij := cornerOrder_bijective.injective he'.1
          have hst : s = t := Subtype.ext (congrArg (fun z : unitInterval ↦ (z : ℝ)) he'.2)
          subst j
          subst t
          rfl
        · have ht' := (edge_interior_unique (cornerTime_strict t ht) he).2
          have htval := congrArg (fun z : unitInterval ↦ (z : ℝ)) ht'
          rw [unitInterval.coe_symm_eq] at htval
          change t.1 = 1 - s.1 at htval
          exfalso; linarith [s.2.2, t.2.2]
      · exact (plots_incoming_outgoing (incoming_corner_ne_vertex_pos _ t hw)
          (outgoing_corner_ne_vertex_pos _ s hv) h.symm).symm
    · obtain ⟨t, rfl | rfl⟩ := halfDiamond_boundary_cases q hd'
      · exact plots_incoming_outgoing (incoming_corner_ne_vertex_pos _ s hv)
          (outgoing_corner_ne_vertex_pos _ t hw) h
      · have hs := incoming_corner_ne_vertex_pos _ s hv
        have ht := incoming_corner_ne_vertex_pos _ t hw
        rw [cornerMap_incoming, cornerMap_incoming] at h
        rcases (edge_interior_fiber _ _ (cornerTime_symm_strict s hs) _).mp h with he | he
        · have he' := edge_interior_unique (cornerTime_symm_strict s hs) he.symm
          have horder : cornerOrder i = cornerOrder j := by
            have hk := congrArg (fun k : Fin 8 ↦ k + 1) he'.1
            simpa only [sub_add_cancel] using hk
          have hij := cornerOrder_bijective.injective horder
          have hst : s = t := Subtype.ext (by
            have hh := congrArg unitInterval.symm he'.2
            simp only [unitInterval.symm_symm] at hh
            exact congrArg (fun z : unitInterval ↦ (z : ℝ)) hh)
          subst j
          subst t
          rfl
        · have ht' := (edge_interior_unique (cornerTime_symm_strict t ht) he).2
          have htval := congrArg (fun z : unitInterval ↦ (z : ℝ)) ht'
          simp only [unitInterval.symm_symm, unitInterval.coe_symm_eq] at htval
          change 1 - t.1 = s.1 at htval
          exfalso; linarith [s.2.2, t.2.2]

theorem vertexSquareMap_injective : Function.Injective vertexSquareMap := by
  intro x y h
  obtain ⟨⟨i, p⟩, rfl⟩ := triangleSquareMap_surjective x
  obtain ⟨⟨j, q⟩, rfl⟩ := triangleSquareMap_surjective y
  rw [vertexSquareMap_squareMap, vertexSquareMap_squareMap] at h
  have he := vertexPlot_eq_of_cornerMap_eq i j (triangleToDiamond p) (triangleToDiamond q) h
  have hp : vertexPlot i (triangleToDiamond p) = trianglePlot i p := by
    change trianglePlot i (diamondToTriangle (triangleToDiamond p)) = trianglePlot i p
    rw [diamond_triangle_right]
  have hq : vertexPlot j (triangleToDiamond q) = trianglePlot j q := by
    change trianglePlot j (diamondToTriangle (triangleToDiamond q)) = trianglePlot j q
    rw [diamond_triangle_right]
  rw [hp, hq] at he
  apply Prod.ext <;> apply Subtype.ext
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

theorem vertexSquareMap_isClosedEmbedding : IsClosedEmbedding vertexSquareMap :=
  vertexSquareMap_continuous.isClosedEmbedding vertexSquareMap_injective

end Topo.GenusTwo
