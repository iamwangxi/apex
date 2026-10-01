import Topo.BranchedArcDictionaryTransport

/-! The non-loop part of the hyperelliptic dictionary: a well-defined map
on actual ambient-isotopy classes, and surjectivity from CC and MC. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwoDictionary
open GenusTwoCoverInputs GenusTwoPreimages SurfaceCurves

abbrev NonseparatingClass := {v : GenusTwo.Vertex // ¬ Separating v}

/-- A non-loop arc gives precisely a vertex of the actual sphere complex X. -/
def arcVertex (hA : GenusTwoSphereClassical.ArcComplement)
    (a : MarkedSphere.Arc) (hn : ¬ a.Loop) : GenusTwoSphere.Vertex :=
  ⟨MarkedSphere.classOf ⟨a, MarkedSphere.nonloop_essential_of_arcComplement hA a hn⟩, hn⟩

theorem arcVertex_eq_iff (hA : GenusTwoSphereClassical.ArcComplement)
    (a b : MarkedSphere.Arc) (ha : ¬ a.Loop) (hb : ¬ b.Loop) :
    arcVertex hA a ha = arcVertex hA b hb ↔
      AmbientIsotopic MarkedSphere.marks a.1 b.1 := by
  rw [Subtype.ext_iff]
  exact MarkedSphere.classOf_eq_iff _ _

theorem representative_nonloop (v : GenusTwoSphere.Vertex) : ¬ v.1.rep.1.Loop := by
  intro hl
  have he : MarkedSphere.classOf v.1.rep = v.1 := v.1.rep_class
  have hv : v.1.Loop := by rw [← he]; exact hl
  exact v.2 hv

theorem arcVertex_representative (hA : GenusTwoSphereClassical.ArcComplement)
    (v : GenusTwoSphere.Vertex) :
    arcVertex hA v.1.rep.1 (representative_nonloop v) = v := by
  apply Subtype.ext
  exact v.1.rep_class

/-- Every chosen representative gives the full-preimage curve class. -/
def liftedClass (C : Cover) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (a : MarkedSphere.Arc) (hn : ¬ a.Loop) : NonseparatingClass :=
  ⟨classOf (arcPreimageCurve C hL hJ hA a hn),
    (nonloop_arc_preimage_complete C hL hJ hA a hn).2.2⟩

/-- BranchedIsotopyLifting supplies the actual upstairs ambient isotopy, including branch points. -/
theorem liftedClass_eq_of_isotopic (C : Cover) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (a b : MarkedSphere.Arc) (ha : ¬ a.Loop) (hb : ¬ b.Loop)
    (hab : AmbientIsotopic MarkedSphere.marks a.1 b.1) :
    liftedClass C hL hJ hA a ha = liftedClass C hL hJ hA b hb := by
  apply Subtype.ext
  apply (classOf_eq_iff _ _).mpr
  exact C.isotopic_preimages hL hab

/-- Ψ: non-loop sphere vertices to nonseparating genus-two curve classes. -/
def psi (C : Cover) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (v : GenusTwoSphere.Vertex) : NonseparatingClass :=
  liftedClass C hL hJ hA v.1.rep.1 (representative_nonloop v)

/-- Computation on ANY representative; hence the choice in `psi` is immaterial. -/
theorem psi_arcVertex (C : Cover) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (a : MarkedSphere.Arc) (hn : ¬ a.Loop) :
    psi C hL hJ hA (arcVertex hA a hn) = liftedClass C hL hJ hA a hn := by
  apply liftedClass_eq_of_isotopic
  exact (MarkedSphere.classOf_eq_iff _ _).mp (arcVertex hA a hn).1.rep_class

/-- The target subtype is exactly the set of singleton vertices of K′. -/
theorem nonseparating_iff_KPrime_singleton (v : GenusTwo.Vertex) :
    ¬ Separating v ↔ {v} ∈ GenusTwo.KPrime.faces := by
  classical
  rw [SurfaceCurves.KPrime_mem]
  simp only [SurfaceCurves.C1_singleton, true_and, Finset.mem_singleton,
    forall_eq]

/-- CC transports the standard full-preimage circle to a target circle;
MC then changes this map within its mapping class to a fiber-preserving map.
Its image is isotopic to the target, which is exactly what surjectivity needs. -/
theorem exists_arc_lifting_class (C : Cover) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (hCC : ChangeCoordinates) (hMC : SymmetricMappingClasses)
    (d : GenusTwo.Curve) (hd : ¬ Separates d.1) :
    ∃ a : MarkedSphere.Arc, ∃ hn : ¬ a.Loop,
      classOf (arcPreimageCurve C hL hJ hA a hn) = classOf d := by
  let a₀ := ClassicalInputs.quarterArc
  have hn₀ : ¬ a₀.Loop := a₀.nonloop_iff_segment.mpr ⟨ClassicalInputs.quarterWitness⟩
  let c₀ := arcPreimageCurve C hL hJ hA a₀ hn₀
  have hc₀ : ¬ Separates c₀.1 :=
    (nonloop_arc_preimage_complete C hL hJ hA a₀ hn₀).2.2
  obtain ⟨f, hf⟩ := hCC c₀ d (iff_of_false hc₀ hd)
  obtain ⟨H, g, hgmarks, hover⟩ := hMC C f
  let a := a₀.mapNonloop hn₀ ⟨g, hgmarks⟩
  have hn : ¬ a.Loop := a₀.mapNonloop_nonloop hn₀ ⟨g, hgmarks⟩
  refine ⟨a, hn, (classOf_eq_iff _ _).mpr ?_⟩
  apply Isotopic.symm
  refine ⟨H, ?_⟩
  have he := image_preimage_of_over C (f.trans (H.slice 1)) g hover a₀.1
  change H.slice 1 '' d.1 = C.p ⁻¹' (g '' a₀.1)
  rw [← hf]
  rw [Set.image_image]
  exact he

/-- Surjectivity needs no Birman--Hilden or invariant-curve classification. -/
theorem psi_surjective (C : Cover) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (hCC : ChangeCoordinates) (hMC : SymmetricMappingClasses) :
    Function.Surjective (psi C hL hJ hA) := by
  intro v
  obtain ⟨d, hd⟩ := exists_representative v.1
  have hn : ¬ Separates d.1 := by
    have hv := v.2
    rw [← hd] at hv
    exact hv
  obtain ⟨a, ha, he⟩ := exists_arc_lifting_class C hL hJ hA hCC hMC d hn
  refine ⟨arcVertex hA a ha, ?_⟩
  rw [psi_arcVertex]
  apply Subtype.ext
  exact he.trans hd

end Topo.GenusTwoDictionary
