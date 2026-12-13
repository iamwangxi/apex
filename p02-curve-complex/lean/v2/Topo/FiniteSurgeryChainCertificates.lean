import Topo.FiniteSurgeryChainSphere

/-! Finite-label bookkeeping and the exact one-step geometric certificate.
The certificate is a data type. No supplier of certificates is postulated. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.MarkedSphere.FiniteSurgeryChain
open ClassicalInputs
open Complex.FiniteSurgeryChain
local instance (priority := 10000) finiteSurgeryChainCertificatesDecidableEq : DecidableEq Vertex :=
  Classical.decEq Vertex

def finiteLabels (F : Complex Vertex) (hF : F.faces.Finite) : Finset Vertex :=
  hF.toFinset.biUnion id

theorem mem_finiteLabels_iff (F : Complex Vertex) (hF : F.faces.Finite) (v : Vertex) :
    v ∈ finiteLabels F hF ↔ {v} ∈ F.faces := by
  constructor
  · intro hv
    obtain ⟨s, hs, hv⟩ := Finset.mem_biUnion.mp hv
    exact F.downward (Finset.singleton_subset_iff.mpr hv) (hF.mem_toFinset.mp hs)
  · intro hv
    exact Finset.mem_biUnion.mpr ⟨{v}, hF.mem_toFinset.mpr hv, by simp⟩

theorem face_subset_finiteLabels (F : Complex Vertex) (hF : F.faces.Finite)
    (s : Finset Vertex) (hs : s ∈ F.faces) : s ⊆ finiteLabels F hF := by
  intro v hv
  exact (mem_finiteLabels_iff F hF v).mpr
    (F.downward (Finset.singleton_subset_iff.mpr hv) hs)

def finiteComplexity (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (β : EssentialArc) (F : Complex Vertex) (hF : F.faces.Finite) (f : VertexMap F A) : ℕ :=
  VertexMap.complexity (finiteLabels F hF) (crossingRank ht hg β) f

/-- Zero complexity is exactly the star condition needed by the nullhomotopy
construction, for every simplicial map from the given finite subcomplex. -/
theorem finiteComplexity_zero_iff (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (hc : BigonCriterion) (hs : BigonSurgeryWithSpectators)
    (β : EssentialArc) (F : Complex Vertex) (hF : F.faces.Finite) (f : VertexMap F A) :
    finiteComplexity ht hg β F hF f = 0 ↔ f.InStar (classOf β) := by
  rw [finiteComplexity, VertexMap.complexity, Finset.sum_eq_zero_iff]
  constructor
  · intro hz s hface
    apply (face_in_star_iff_rank_zero ht hg hc hs β _ (f.map_face s hface)).mpr
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact hz v (face_subset_finiteLabels F hF s hface hv)
  · intro hstar v hv
    have hface := (mem_finiteLabels_iff F hF v).mp hv
    have he := hstar {v} hface
    apply (crossingRank_zero_iff ht hg hc hs β (f.toFun v)).mpr
    simpa using he

/-- Exactly the local geometric result still to be constructed. In particular,
`joined` includes old vertices as well as the new one, which is needed for the
straight-line homotopy, not merely for the endpoint map to be simplicial. -/
structure SurgeryStep (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (β : EssentialArc) (F : Complex Vertex) (hF : F.faces.Finite) (f : VertexMap F A) where
  source : Vertex
  replacement : Vertex
  source_used : source ∈ finiteLabels F hF
  lower : crossingRank ht hg β replacement < crossingRank ht hg β (f.toFun source)
  joined : ∀ s ∈ F.faces, source ∈ s → insert replacement (s.image f.toFun) ∈ A.faces

namespace SurgeryStep
variable {ht : RelativeTameness} {hg : GraphGeneralPosition}
  {β : EssentialArc} {F : Complex Vertex} {hF : F.faces.Finite} {f : VertexMap F A}

def next (S : SurgeryStep ht hg β F hF f) : VertexMap F A :=
  f.replace S.source S.replacement S.joined

theorem contiguous (S : SurgeryStep ht hg β F hF f) : f.Contiguous S.next :=
  f.contiguous_replace S.source S.replacement S.joined

theorem decreases (S : SurgeryStep ht hg β F hF f) :
    finiteComplexity ht hg β F hF S.next < finiteComplexity ht hg β F hF f :=
  VertexMap.complexity_replace_lt _ _ _ _ _ _ S.source_used S.lower

def homotopy (S : SurgeryStep ht hg β F hF f) :
    f.continuousMap.Homotopy S.next.continuousMap :=
  f.contiguityHomotopy S.next S.contiguous

end SurgeryStep
end Topo.MarkedSphere.FiniteSurgeryChain
