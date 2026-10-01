# Conditional Lean verification of the contractibility of the genus-two curve complex: strong deformation retraction of the real arc complex and the arc–curve correspondence

This repository constructs a **conditional strong deformation retraction of
the actual six-marked-sphere essential arc complex A onto X**, and derives
**conditional contractibility of the genus-two curve complex `C₁(S₂)`**.
The Chinese scope designation is “亏格二曲线复形可缩性的条件式 Lean 验证：真实弧复形强形变收缩与弧—曲线对应”.

<!-- BEGIN MAIN THEOREM SUMMARY -->
The main curve theorem `Topo.CurveComplexContractibility.genus_two_contractible` takes **43 explicit inputs**:
fourteen sphere specifications, eleven cover/coordinate/twist specifications,
**contractibility of the exact current A**, and seventeen curve/standard
subsurface specifications. The real A → X strong deformation retraction
`Topo.CurveComplexContractibility.real_strongDeformationRetraction_X_standard` takes **14 sphere inputs**: C1e is proved, and C4d
is replaced by two standard disk inputs. It uses `BasedLoopIsotopySplit`
and no filling parameter. Counts and complete types below come from Lean
machine output. Proposition 6.1 is assembled within the project as an actual
`MarkedSphere.X.SimplicialEquiv GenusTwo.KPrime` and is not a main premise.
<!-- END MAIN THEOREM SUMMARY -->

All main inputs are classical specifications or the exact current-A Hatcher
premise. Inputs still carrying key geometric content are **C5s
(`BigonSurgeryWithSpectators`) and curve input S (`TorusSlopes`)**; the Hatcher
instance remains a premise. C4d (the local core of paper Lemma 10.4), HR (arc
recovery in Lemma 4.10(ii)), and L and N (the main geometry of Lemma 6.6) are
now **derived inside the project from the listed standard theorems**.
**C1e is proved without premises.** In a disk with exactly two marked points,
two arcs with the same endpoints are isotopic **without a homotopy hypothesis**,
as in the statement of paper Lemma 10.4; the project proves this from the two
standard disk inputs. Proposition 6.1, Legal, Budget, Cone, the coarse uniform
bound and the retraction are constructed from the remaining explicit inputs.
The new standard inputs still have no unconditional Lean instances, and their
reviewed source/model bridges remain explicit. See
[the dependency ledger](docs/DEPENDENCIES.md) and
[public model review summaries](docs/REVIEWS.md). This is conditional verification.

The reference is Apex Intelligence, *The complex of curves pairwise intersecting
at most once is contractible in genus two*, the supplied 35-page
[paper](https://math.apexin.net/papers/curve-complex-genus-two.pdf), dated
11 September 2026. Its supplied PDF SHA-256 is
`d1eadd01f94e9af17ee9f5fb2ee1b05b326430f37296309fd9417340ea366fd4`.
The paper is not bundled. Packaging used local text and existing reviews;
this identifying PDF hash was supplied, not recomputed from a download.

## Main results

`Topo.CurveComplexContractibility.real_strongDeformationRetraction_X_standard`
returns deformation data for the natural inclusion of X into A. Its homotopy
is jointly continuous, starts at the identity, ends in X, and fixes every point
of X at every time. The proof retracts onto `Y₀`, then transports the target
along the proved equality `Y₀ = X`.

`Topo.CurveComplexContractibility.genus_two_contractible` concludes
`ContractibleSpace Topo.GenusTwo.K.Realization`. The chain is
`A contractible → X contractible → K′ contractible → K contractible`.
The last step uses the proved independent-vertex deletion construction and
the conditional geometric derivations of Lemmas 6.4/6.6, with L and N now
constructed from the listed standard surface inputs. Budget, Cone, flagness, simultaneous realization, the uniform bound
and Theorem 6.8 are derived in Lean rather than extra final hypotheses.

The retained 34-parameter direct theorem
`Topo.CurveComplexContractibility.genus_two_contractible_direct` receives
C1e, C4d, HR, L and N directly; its transfer chain is
`Topo.CurveComplexContractibility.conditional_contractibility_chain_direct`.
The earlier 35-parameter theorem
`Topo.ClassicalCurveContractibility.genus_two_contractible_of_classical`
and 26-parameter theorem
`Topo.ConditionalCurveContractibility.genus_two_contractible` remain as
**superseded intermediate interfaces**, with their original loop-filling
hypotheses visible in the printed types. The 26-parameter interface also
assumes Proposition 6.1. These types are not the strengthened main theorem's
premises. The retained `OpenEdgeFlatness` assembly has 33 inputs and removes
only C1e from the direct interface.

The real bound is **1920**, proved for all A faces, including loops, parallel
arcs and unused marks. It is a coarse bound, **not the paper's 12**; dimension
11 and sharpness are not established. Realizations have finite barycentric
supports and the final topology from closed simplices. The abstract topology
proofs allow infinite, non-locally-finite complexes.

## Correspondence with the paper

“Proved” means the indicated abstract/model theorem or a construction from the
listed inputs. “Conditional” identifies its remaining premises.

| Paper item | Proved | Conditional | Unfinished |
| --- | --- | --- | --- |
| Definition 2.3 | Unit sphere in ℝ³, six labelled marks, embedded segment/based-circle subsets, essentiality and mark-fixing ambient-isotopy quotient | Classical topology is used only by subsequent results | Full smooth/topological comparison for the paper |
| Observation 2.4 | Nonloop essentiality and inessential-loop classification from arc nonseparation | `ArcNonseparation` | Classical instance |
| Definition 2.5 | A uses actual simultaneous representatives; X is the intended nonloop flag graph with unequal endpoint pairs; finite/relative realization, A flagness and `Y₀ = X` | Tameness, graph general position, bigon criterion and spectator surgery | Unconditional instances; full geodesic/minimum-intersection Theorem 3.13 not claimed |
| §6.1, Proposition 6.1 | Actual vertex equivalence, both adjacency directions, flag assembly and `SimplicialEquiv X KPrime` | Eleven cover/coordinate/twist inputs, relative tameness, homotopy lifting and Jordan/arc facts; HR derived | Unconditional classical instances; full intersection formula is not claimed |
| §6.1, Proposition 6.2 | Coarse A face bound 1920 | Sphere classical inputs, including the split based-loop interface | Bound 12, dimension 11 and triangulation facets |
| §6.2, Lemmas 6.4/6.6 | Conditional separating independence and actual links identified with Farey * Farey; Farey contractibility and joins | Standard surface inputs derive L/N; S remains a geometric premise | Precise classical instances |
| §6.2, Corollary 6.5, Proposition 6.7, Theorem 6.8 | Independent-vertex star/deletion identities, relative cone deformation, weak-topology gluing and actual conditional K → K′ bridge | Derived separating independence and link identifications | Unconditional geometry; no extra Theorem 6.8 premise |
| §8, Definitions 8.2/8.4 and Lemmas 8.3/8.5/8.6 | Bad-face decomposition, layer/block identities, real endpoint-loop/repeated-pair filtration, zero layer X and finite bound | Classical inputs for real instances; `LayerFace p` has cardinality `p+1` | Sharp `Y₁₂ = A` |
| §8, Proposition 8.7 and spectral sequence | Replacement direct strong-deformation-retraction route | Real Budget/Cone built from named inputs | **Relative chains, spectral sequence, convergence and homology argument not verified** |
| §9, objects/gaps and Lemmas 9.5–9.14 | All-retained-subset dictionaries, object separation/boundary shape, gap counts, freedom/cleanliness and real good-face Jordan patches | C1/C1r/corrected C3/C2a; C1e proved; Legal uses C4i and BasedLoopIsotopySplit | Unconditional classical instances |
| §9, Lemma 9.15 / Corollary 9.16 | Independent ribbon Budget/numerical corollary and real positive-layer Budget | Sphere classical inputs; no Budget provider | Unconditional instances |
| §10.2, Lemmas 10.2/10.4 | Standard disc coordinates, punctured-disc ℤ path classes and real Jordan-chart coverage/soundness | C4m/point transport; **C4d derived from the two standard disk inputs** | Classical isotopy instances; ordinary path uniqueness alone is insufficient |
| §10.3–10.4, Lemmas 10.5/10.6/10.8 | Clean endpoint exclusions, original-graph localization, local/global compatibility, genuine good-link cone and A → X strong retraction | 14 sphere classical inputs | Remaining inputs; no global Chart/Cone provider |
| Genus-two conclusion | Complete conditional implication to `ContractibleSpace K.Realization` | **43 explicit inputs**, including current A contractibility | Hatcher applicability bridge and classical instances; not full-paper verification |

## Classical inputs, review history and limits

The main sphere inputs include relative tameness, PL regular neighborhoods,
corrected planar complements, Jordan–Schoenflies, arc nonseparation, proper
interior-endpoint, split based-loop and mixed-endpoint isotopy, two standard
disk inputs, labelled point transport, graph general position, bigon criterion
and spectator surgery. C1e is proved and C4d derived. The curve route uses the
listed closed-surface and eight standard subsurface inputs to derive L and N;
the TorusSlopes input remains explicit.
[DEPENDENCIES](docs/DEPENDENCIES.md) explains every argument and its use;
[CLASSICAL-INPUTS](docs/CLASSICAL-INPUTS.md) records sphere source applicability
and counterexamples; [PARAMETER-TYPES](docs/PARAMETER-TYPES.md) prints the input
definitions directly from Lean.

**Old C3, C4i and C4d were independently found false, then corrected.** C3 now
permits per-band side choices. C4i requires every intermediate arc interior to
avoid all marks. C4d requires exactly two interior marks. Corrected statements
were independently judged true, as were new C1e, `BigonSurgeryWithSpectators`
and compatible-square-chart specifications. These are existing independent model
review judgments, not Lean instances or human expert certification. Compatible square charts are now a main-theorem input.

EquivariantCollar, TwistComparison and the historical HalfTwistRigidity
specification were independently reviewed as **true as literally stated in
Lean, with no counterexample or hidden parameter found** ([independent twist review](docs/REVIEWS.md#twist-inputs)).
HR, previously carrying the arc-recovery step of paper Lemma 4.10(ii), is now
derived from the four standard disk/twist inputs ([two-point disk/twist review](docs/REVIEWS.md#two-point-disk-twist)).
E has no directly matching original theorem: its standard two-branch-point
quotient-disc/annulus construction is locally corroborated by Farb–Margalit.
TC covers nonorientable surfaces as well; the book's orientable version needs
a supplementary local annulus argument. Epstein Theorem 3.1 requires boundary
endpoints and cannot directly replace the two-interior-endpoint HR case.
The retained older twist sanity check proves only mark exchange and
nonidentity. The new concrete generator and square normal-form interfaces
are separately reviewed; their source conversions and Lean instances remain
pending as recorded in the ledger.

C4d, HR, L and N are conditional Lean derivations, with their premises shown
in the ledger's "Derived in this release" section. Hatcher remains exactly
`ContractibleSpace A.Realization` for this A and weak topology; its external
applicability bridge is unproved. The completed Legal route removes the
same-base-loop filling premise. C5s and S retain key geometric content.

The fixed octagon quotient is proved compact, connected and Hausdorff with
two-dimensional charts. `ChartedSpace ℂ` alone does not certify orientation or
genus. The edge word is explicitly `a b a⁻¹ b⁻¹ c d c⁻¹ d⁻¹`. This release
does not verify the entire paper or §7 all-genus simple connectivity. It uses
a **replacement contraction route**, without the §8 spectral sequence.

Representatives are **topological embeddings** and crossings are topological
transverse crossings; comparison with smooth conventions remains a classical
conversion. Geometric intersection numbers take values in **ℕ∞**, with an
empty candidate spectrum giving infinity. Simultaneous realization only
covers **pairwise zero intersection**, not general simultaneous minima.
`BasedLoopIsotopySplit` is the seventh main input. Both fields were independently
reviewed as true, with Epstein (1966) §1.7, §4.1, Appendix A1 and common
compact-support extension as provenance. The split is a proof route, not a
repair of an old C4l judged false: the old unoriented-image specification was
reviewed true. The completed Legal route uses the split directly.

## Independent statements and full machine types

[Statements.lean](Statements.lean) imports **only Mathlib**, freezing five
independently readable propositions: independent deletion, joins with a
contractible factor, Farey contractibility, standard punctured-disc path
classification and finite ribbon Budget. The checking theorems in
[StatementVerification.lean](Topo/StatementVerification.lean) prove these exact
statements using project proofs. Ribbon definitions are shared verbatim through
the statement file. See [STATEMENTS](docs/STATEMENTS.md).

This block is generated from elaborated Lean types with named Pi binders. It
includes **complete types** of the sphere retraction, the 43-parameter main
result, its Proposition 6.1 construction and retained auxiliary declarations.
Verification compares every character with fresh machine output.

<!-- BEGIN MACHINE-CHECKED TYPES -->

```text
CurveCoreVerification.independentDeletion_verified :
∀ (V : Type u) (K : CurveCoreStatement.Complex V) (S : Set V),
  (∀ a ∈ S, ∀ b ∈ S, a ≠ b → {a, b} ∉ K.faces) →
    (∀ (a : V) (_hSa : a ∈ S) (ha : {a} ∈ K.faces), ContractibleSpace (K.link a ha).Realization) →
      K.StrongRetracts (K.full Sᶜ)

CurveCoreVerification.joinContractible_verified :
∀ (V : Type u) (W : Type v) (K : CurveCoreStatement.Complex V) (L : CurveCoreStatement.Complex W),
  ContractibleSpace K.Realization → ContractibleSpace (K.join L).Realization

CurveCoreVerification.fareyContractible_verified :
ContractibleSpace CurveCoreStatement.Farey.complex.Realization

CurveCoreVerification.puncturedDiskClassification_verified :
∃ (reps : ℤ → Path CurveCoreStatement.Disk.boundaryPoint CurveCoreStatement.Disk.targetPoint),
  (∀ (n : ℤ) (t : ↑unitInterval), ↑((reps n) t) = CurveCoreStatement.Disk.representative n t) ∧
    Function.Bijective fun (n : ℤ) => Path.Homotopic.Quotient.mk (reps n)

CurveCoreVerification.ribbonBudget_verified :
∀ (E F : Type) [inst : Fintype E] [inst_1 : DecidableEq E] [inst_2 : Fintype F] [inst_3 : DecidableEq F] [Nonempty E]
  (M : Topo.Budget.Map E F),
  M.ObjectPlanarity → M.Legal → M.PureBad → ∃ (r : Finset (Topo.Budget.Atom E F)), M.GoodFace r

Topo.BadFiltration.nonempty_strongDeformationRetraction :
∀ {V : Type u} {A : Topo.Complex V} (F : Topo.BadFiltration A) (N : ℕ) (hcone : F.ConeHypothesis)
  (hbound : ∀ s ∈ A.faces, (F.bv s).card ≤ N),
  Nonempty (Topo.Complex.StrongDeformationRetract (Topo.BadFiltration.stage_subset F 0))

Topo.BadFiltration.twelveStepRetraction :
{V : Type u} →
  {A : Topo.Complex V} →
    (F : Topo.BadFiltration A) →
      (hcone : F.ConeHypothesis) →
        (hbound : ∀ s ∈ A.faces, (F.bv s).card ≤ 12) →
          Topo.Complex.StrongDeformationRetract (Topo.BadFiltration.stage_subset F 0)

Topo.BadFiltration.good_contractible :
∀ {V : Type u} {A : Topo.Complex V} (F : Topo.BadFiltration A) (N : ℕ) (hcone : F.ConeHypothesis)
  (hbound : ∀ s ∈ A.faces, (F.bv s).card ≤ N) [ContractibleSpace A.Realization],
  ContractibleSpace (F.stage 0).Realization

Topo.Budget.Map.budget :
∀ {E : Type u_1} {F : Type u_2} [inst : Fintype E] [inst_1 : DecidableEq E] [inst_2 : Fintype F]
  [inst_3 : DecidableEq F] (M : Topo.Budget.Map E F) (P : M.ObjectPlanarity) (hl : M.Legal) (hb : M.PureBad)
  [Nonempty E], ∃ (r : Finset (Topo.Budget.Atom E F)), M.GoodFace r

Topo.Budget.Map.used_le_four :
∀ {E : Type u_1} {F : Type u_2} [inst : Fintype E] [inst_1 : DecidableEq E] [inst_2 : Fintype F]
  [inst_3 : DecidableEq F] (M : Topo.Budget.Map E F) (P : M.ObjectPlanarity) (hl : M.Legal) (hb : M.PureBad)
  [Nonempty E], (M.used Finset.univ).card ≤ 4 ∧ 2 ≤ M.unused.card

Topo.Budget.budget_for_stratum :
∀ {V : Type u} [inst : DecidableEq V] {A : Topo.Complex V} (loop : V → Prop) (ends : V → Finset Topo.Budget.Mark)
  {R : Type u_1} [inst_1 : Fintype R] [inst_2 : DecidableEq R] (s : Finset V) (hne : s.Nonempty)
  (M : Topo.Budget.Map (Topo.Budget.LocalEdge s) R) (hloop : ∀ (e : Topo.Budget.LocalEdge s), M.Loop e ↔ loop ↑e)
  (hends : ∀ (e : Topo.Budget.LocalEdge s), M.ends e = ends ↑e)
  (hb : (Topo.BadFiltration.ofEndpoints A loop ends).bv s = s) (P : M.ObjectPlanarity) (hl : M.Legal),
  ∃ (r : Finset (Topo.Budget.Atom (Topo.Budget.LocalEdge s) R)), M.GoodFace r

Topo.DiskArc.Geometry.puncturedDisk_class_equiv :
ℤ ≃ Path.Homotopic.Quotient Topo.DiskArc.Geometry.diskBoundaryPoint Topo.DiskArc.Geometry.diskTargetPoint

Topo.DiskArc.Geometry.simpleSpokeClass_equiv :
Topo.DiskArc.Geometry.SimpleSpokeClass ≃ ℤ

Topo.DiskArc.Geometry.simpleCore_class_unique :
∀ (a : Topo.DiskArc.Geometry.SimpleCoreClass), a = Topo.DiskArc.Geometry.geometricCore

Topo.DiskArc.Geometry.simpleSpoke_core_disjoint :
∀ (a : Topo.DiskArc.Geometry.SimpleSpokeClass),
  ∃ (w : Topo.DiskArc.Geometry.SimpleSpoke),
    ⟦w⟧ = a ∧ ∀ (s t : ↑unitInterval), ↑t < 1 → ↑(Topo.DiskArc.Geometry.standardSimpleCore.path s) ≠ ↑(w.path t)

Topo.Farey.contractible :
ContractibleSpace Topo.Farey.complex.Realization

Topo.Complex.contractible_join :
∀ {V : Type u} {W : Type v} (X : Topo.Complex V) (Y : Topo.Complex W) [ContractibleSpace X.Realization],
  ContractibleSpace (X.join Y).Realization

Topo.Complex.strongDeformationRetract_deletion :
{V : Type u} →
  (K : Topo.Complex V) →
    (S : Set V) →
      (h : K.IndependentVertices S) →
        (hc : ∀ (a : V) (_hSa : a ∈ S) (ha : {a} ∈ K.faces), ContractibleSpace (K.link a ha).Realization) →
          Topo.Complex.StrongDeformationRetract (Topo.Complex.deletion_subset K S)

Topo.Complex.theorem68 :
{V : Type u} →
  (K : Topo.Complex V) →
    (Sep : Set V) →
      (hsep : K.IndependentVertices Sep) →
        (hlink :
            (a : V) →
              (_hSa : a ∈ Sep) →
                (ha : {a} ∈ K.faces) → (K.link a ha).SimplicialEquiv (Topo.Farey.complex.join Topo.Farey.complex)) →
          Topo.Complex.StrongDeformationRetract (Topo.Complex.deletion_subset K Sep)

Topo.DiskArc.Chart.cone :
∀ {V : Type u} {Mark : Type v} {Face : Type w} {K : Topo.Complex V} {I : Topo.DiskArc.Incidence K Mark Face} {d : Face}
  (C : Topo.DiskArc.Chart I d) (hflag : K.IsFlagDisk), K.IsConeVertex C.apexVertex

Topo.Budget.coneHypothesis_of_disk_charts :
∀ {V : Type u} [inst : DecidableEq V] {A : Topo.Complex V} (loop : V → Prop) (ends : V → Finset Topo.Budget.Mark)
  (hflag : A.IsFlagDisk) (R : (s : Finset V) → Type u) [inst_1 : (s : Finset V) → Fintype (R s)]
  [inst_2 : (s : Finset V) → DecidableEq (R s)]
  (models : (s : Finset V) → Topo.Budget.Map (Topo.Budget.LocalEdge s) (R s))
  (model_loop : ∀ (s : Finset V) (e : Topo.Budget.LocalEdge s), (models s).Loop e ↔ loop ↑e)
  (model_ends : ∀ (s : Finset V) (e : Topo.Budget.LocalEdge s), (models s).ends e = ends ↑e)
  (planar :
    ∀ (s : Finset V), s.Nonempty → (Topo.BadFiltration.ofEndpoints A loop ends).bv s = s → (models s).ObjectPlanarity)
  (legal : ∀ s ∈ A.faces, (models s).Legal)
  (incidence :
    (S : (Topo.BadFiltration.ofEndpoints A loop ends).GoodFace) →
      Topo.DiskArc.Incidence ((Topo.BadFiltration.ofEndpoints A loop ends).goodLink S) Topo.Budget.Mark (R ↑S))
  (charts :
    ∀ (S : (Topo.BadFiltration.ofEndpoints A loop ends).GoodFace) (d : R ↑S),
      (models ↑S).GoodFace ((models ↑S).faceAtoms d) →
        Nonempty (Topo.Budget.FaceChart loop ends S (models ↑S) (incidence S) d)),
  (Topo.BadFiltration.ofEndpoints A loop ends).ConeHypothesis

Topo.ClassicalInputs.tame_system :
∀ (h : Topo.ClassicalInputs.RelativeTameness) {E : Type} [inst : Fintype E] (G : Topo.ClassicalInputs.ArcSystem E),
  ∃ (G' : Topo.ClassicalInputs.ArcSystem E),
    (∀ (e : E), Topo.ClassicalInputs.OctahedralPL ↑(G'.arc e)) ∧
      ∀ (e : E), Topo.AmbientIsotopic Topo.MarkedSphere.marks ↑(G.arc e) ↑(G'.arc e)

Topo.ClassicalInputs.face_arcSystem :
∀ (s : Finset Topo.MarkedSphere.Vertex) (hs : Topo.MarkedSphere.IsFace s),
  ∃ (G : Topo.ClassicalInputs.ArcSystem ↥s),
    (∀ (e : ↥s), Topo.MarkedSphere.ArcClass.mk (G.arc e) = ↑↑e) ∧ ∀ (e : ↥s), Topo.MarkedSphere.Essential ↑(G.arc e)

Topo.ClassicalInputs.DiskInteriorEndpointIsotopy.global :
∀ (hC4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy) {D Z Z' : Set ↑Topo.MarkedSphere.Space}
  (P : Topo.ClassicalInputs.DiskPatch D) (a : Topo.MarkedSphere.SegmentWitness Z)
  (b : Topo.MarkedSphere.SegmentWitness Z') (hfirst : a.first = b.first) (hlast : a.last = b.last)
  (hmarks : Topo.ClassicalInputs.TwoEndpointInteriorMarks D a.first a.last) (hZ : Z ⊆ interior D)
  (hZ' : Z' ⊆ interior D) (H : Topo.ClassicalInputs.SegmentHomotopy a b (interior D)),
  Topo.AmbientIsotopic Topo.MarkedSphere.marks Z Z'

Topo.RealRibbon.construct :
{E : Type} →
  [inst : Fintype E] →
    (c1 : Topo.ClassicalInputs.RelativeTameness) →
      (c1r : Topo.ClassicalInputs.PLRegularNeighborhood) →
        (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) →
          (G : Topo.ClassicalInputs.ArcSystem E) → Topo.RealRibbon.Certificate G

Topo.RealRibbon.Certificate.model_structure :
∀ {E : Type} [inst : Fintype E] {G : Topo.ClassicalInputs.ArcSystem E} (C : Topo.RealRibbon.Certificate G),
  (∀ (d : Topo.Budget.Dart E), C.model.origin (C.model.rotation d) = C.model.origin d) ∧
    (∀ (d d' : Topo.Budget.Dart E),
        C.model.origin d = C.model.origin d' → ∃ n < Fintype.card (Topo.Budget.Dart E), (C.model.rotation ^ n) d = d') ∧
      (∀ (d : Topo.Budget.Dart E), C.model.side (C.model.facePerm d) = C.model.side d) ∧
        (∀ (f : Fin C.faceCount), Fintype.card E = 0 ∨ ∃ (d : Topo.Budget.Dart E), C.model.side d = f) ∧
          Topo.Budget.Connected C.model.adj Finset.univ ∧
            ↑(C.model.used Finset.univ).card + ∑ f : Fin C.faceCount, (2 - ↑(C.model.boundaryCount f)) =
              ↑(Fintype.card E) + 2

Topo.RealRibbon.Certificate.fullDictionary :
{E : Type} →
  [inst : Fintype E] →
    {G : Topo.ClassicalInputs.ArcSystem E} →
      (C : Topo.RealRibbon.Certificate G) →
        C.complement.Regions Finset.univ ≃ Topo.RealRibbon.Components (Topo.RealRibbon.retainedGraph G Finset.univ)ᶜ

Topo.RealRibbon.Certificate.emptyDictionary :
{E : Type} →
  [inst : Fintype E] →
    {G : Topo.ClassicalInputs.ArcSystem E} →
      (C : Topo.RealRibbon.Certificate G) →
        C.complement.Regions ∅ ≃ Topo.RealRibbon.Components (Topo.RealRibbon.retainedGraph G ∅)ᶜ

Topo.RealRibbon.Certificate.dictionary_all_subsingleton :
∀ {E : Type} [inst : Fintype E] {G : Topo.ClassicalInputs.ArcSystem E} (C : Topo.RealRibbon.Certificate G)
  [Subsingleton E] (Q : Finset E),
  ∃ (D : C.complement.Regions Q ≃ Topo.RealRibbon.Components (Topo.RealRibbon.retainedGraph G Q)ᶜ),
    ∀ (r : C.complement.Regions Q), ↑(D r) = C.realize ↑r

Topo.RealRibbon.Certificate.active_carriers_cover :
∀ {E : Type} [inst : Fintype E] {G : Topo.ClassicalInputs.ArcSystem E} (C : Topo.RealRibbon.Certificate G)
  (Q : Finset E),
  ⋃ a ∈ ↑(C.model.active Q), ⇑(C.motion.slice 1) ⁻¹' C.complement.atomCarrier a = (Topo.RealRibbon.retainedGraph G Q)ᶜ

Topo.AmbientIsotopy.extendByIdentity :
{X : Type u} →
  [inst : TopologicalSpace X] →
    {D B : Set X} → (hD : IsClosed D) → (H : Topo.AmbientIsotopy {x : ↑D | ↑x ∈ B ∪ frontier D}) → Topo.AmbientIsotopy B

Topo.ConditionalCurveContractibility.real_strongDeformationRetraction_X :
(c1 : Topo.ClassicalInputs.RelativeTameness) →
  (c1r : Topo.ClassicalInputs.PLRegularNeighborhood) →
    (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) →
      (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem) →
        (c2a : Topo.ClassicalInputs.JordanSchoenflies) →
          (c2b : Topo.ClassicalInputs.ArcNonseparation) →
            (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) →
              (c4l : Topo.ClassicalInputs.BasedLoopIsotopy) →
                (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) →
                  (c4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy) →
                    (c5e : Topo.ClassicalInputs.DiskPointTransport) →
                      (c5g : Topo.ClassicalInputs.GraphGeneralPosition) →
                        (c5c : Topo.ClassicalInputs.BigonCriterion) →
                          (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators) →
                            (fill : Topo.ConditionalCurveContractibility.SameBaseLoopFillings) →
                              Topo.Complex.StrongDeformationRetract
                                (Topo.ConditionalCurveContractibility.X_subset_A c1 c5g c5c c5s)

Topo.ConditionalCurveContractibility.genus_two_contractible :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c2b : Topo.ClassicalInputs.ArcNonseparation)
  (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) (c4l : Topo.ClassicalInputs.BasedLoopIsotopy)
  (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) (c4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy)
  (c5e : Topo.ClassicalInputs.DiskPointTransport) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators)
  (fill : Topo.ConditionalCurveContractibility.SameBaseLoopFillings)
  (proposition61 : Topo.ConditionalCurveContractibility.Proposition61)
  (hHatcher : ContractibleSpace Topo.MarkedSphere.A.Realization) (curveG : Topo.GenusTwoInputs.GeneralPosition)
  (curveP : Topo.GenusTwoInputs.SeparatingParity) (curveC : Topo.GenusTwoInputs.SeparatingCut)
  (curveA : Topo.GenusTwoInputs.AnnulusIsotopy) (curveT : Topo.GenusTwoInputs.TorusDichotomy)
  (curveI : Topo.GenusTwoInputs.IncompressibleEssential) (curveL : Topo.GenusTwoInputs.IncompressibleIsotopy)
  (curveN : Topo.GenusTwoInputs.SubsurfaceIntersection) (curveS : Topo.GenusTwoInputs.TorusSlopes),
  ContractibleSpace Topo.GenusTwo.K.Realization

Topo.ConditionalCurveContractibility.real_strongDeformationRetraction_Y0 :
(c1 : Topo.ClassicalInputs.RelativeTameness) →
  (c1r : Topo.ClassicalInputs.PLRegularNeighborhood) →
    (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) →
      (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem) →
        (c2a : Topo.ClassicalInputs.JordanSchoenflies) →
          (c2b : Topo.ClassicalInputs.ArcNonseparation) →
            (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) →
              (c4l : Topo.ClassicalInputs.BasedLoopIsotopy) →
                (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) →
                  (c4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy) →
                    (c5e : Topo.ClassicalInputs.DiskPointTransport) →
                      (c5g : Topo.ClassicalInputs.GraphGeneralPosition) →
                        (c5c : Topo.ClassicalInputs.BigonCriterion) →
                          (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators) →
                            (fill : Topo.ConditionalCurveContractibility.SameBaseLoopFillings) →
                              Topo.Complex.StrongDeformationRetract
                                (Topo.BadFiltration.stage_subset Topo.MarkedSphere.badFiltration 0)

Topo.ConditionalCurveContractibility.real_nonempty_strongDeformationRetraction_X :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c2b : Topo.ClassicalInputs.ArcNonseparation)
  (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) (c4l : Topo.ClassicalInputs.BasedLoopIsotopy)
  (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) (c4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy)
  (c5e : Topo.ClassicalInputs.DiskPointTransport) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators)
  (fill : Topo.ConditionalCurveContractibility.SameBaseLoopFillings),
  Nonempty (Topo.Complex.StrongDeformationRetract (Topo.ConditionalCurveContractibility.X_subset_A c1 c5g c5c c5s))

Topo.ConditionalCurveContractibility.X_contractible_of_A :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c2b : Topo.ClassicalInputs.ArcNonseparation)
  (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) (c4l : Topo.ClassicalInputs.BasedLoopIsotopy)
  (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) (c4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy)
  (c5e : Topo.ClassicalInputs.DiskPointTransport) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators)
  (fill : Topo.ConditionalCurveContractibility.SameBaseLoopFillings)
  (hHatcher : ContractibleSpace Topo.MarkedSphere.A.Realization), ContractibleSpace Topo.MarkedSphere.X.Realization

Topo.ConditionalCurveContractibility.conditional_contractibility_chain :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c2b : Topo.ClassicalInputs.ArcNonseparation)
  (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) (c4l : Topo.ClassicalInputs.BasedLoopIsotopy)
  (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) (c4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy)
  (c5e : Topo.ClassicalInputs.DiskPointTransport) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators)
  (fill : Topo.ConditionalCurveContractibility.SameBaseLoopFillings)
  (proposition61 : Topo.ConditionalCurveContractibility.Proposition61)
  (hHatcher : ContractibleSpace Topo.MarkedSphere.A.Realization) (curveG : Topo.GenusTwoInputs.GeneralPosition)
  (curveP : Topo.GenusTwoInputs.SeparatingParity) (curveC : Topo.GenusTwoInputs.SeparatingCut)
  (curveA : Topo.GenusTwoInputs.AnnulusIsotopy) (curveT : Topo.GenusTwoInputs.TorusDichotomy)
  (curveI : Topo.GenusTwoInputs.IncompressibleEssential) (curveL : Topo.GenusTwoInputs.IncompressibleIsotopy)
  (curveN : Topo.GenusTwoInputs.SubsurfaceIntersection) (curveS : Topo.GenusTwoInputs.TorusSlopes),
  ContractibleSpace Topo.MarkedSphere.X.Realization ∧
    ContractibleSpace Topo.GenusTwo.KPrime.Realization ∧ ContractibleSpace Topo.GenusTwo.K.Realization

Topo.ConditionalCurveContractibility.real_budget_for_layer :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy)
  (c4l : Topo.ClassicalInputs.BasedLoopIsotopy) (fill : Topo.ConditionalCurveContractibility.SameBaseLoopFillings)
  (p : ℕ) (S : Topo.MarkedSphere.badFiltration.LayerFace p),
  ∃ (D : Topo.ConditionalCurveContractibility.FaceData ↑↑S),
    D.certificate.model.ObjectPlanarity ∧
      D.certificate.model.Legal ∧
        D.certificate.model.PureBad ∧
          ∃ (r : Finset (Topo.Budget.Atom (Topo.Budget.LocalEdge ↑↑S) (Fin D.certificate.faceCount))),
            D.certificate.model.GoodFace r

Topo.ConditionalCurveContractibility.real_coneHypothesis :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c2b : Topo.ClassicalInputs.ArcNonseparation)
  (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) (c4l : Topo.ClassicalInputs.BasedLoopIsotopy)
  (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) (c4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy)
  (c5e : Topo.ClassicalInputs.DiskPointTransport) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators)
  (fill : Topo.ConditionalCurveContractibility.SameBaseLoopFillings), Topo.MarkedSphere.badFiltration.ConeHypothesis

Topo.ConditionalCurveContractibility.face_card_le_1920 :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy)
  (c4l : Topo.ClassicalInputs.BasedLoopIsotopy) (fill : Topo.ConditionalCurveContractibility.SameBaseLoopFillings)
  (s : Finset Topo.MarkedSphere.Vertex) (hs : s ∈ Topo.MarkedSphere.A.faces), s.card ≤ 1920

Topo.ConditionalCurveContractibility.bad_card_le_1920 :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy)
  (c4l : Topo.ClassicalInputs.BasedLoopIsotopy) (fill : Topo.ConditionalCurveContractibility.SameBaseLoopFillings)
  (s : Finset Topo.MarkedSphere.Vertex) (hs : s ∈ Topo.MarkedSphere.A.faces),
  (Topo.MarkedSphere.badFiltration.bv s).card ≤ 1920

Topo.CurveComplexContractibility.real_strongDeformationRetraction_X_standard :
(c1 : Topo.ClassicalInputs.RelativeTameness) →
  (c1r : Topo.ClassicalInputs.PLRegularNeighborhood) →
    (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) →
      (c2a : Topo.ClassicalInputs.JordanSchoenflies) →
        (c2b : Topo.ClassicalInputs.ArcNonseparation) →
          (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) →
            (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit) →
              (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) →
                (hS : Topo.TwoPointDiskTwist.DiskArcStraightening) →
                  (hB : Topo.TwoPointDiskTwist.TwoStrandBraidGeneration) →
                    (c5e : Topo.ClassicalInputs.DiskPointTransport) →
                      (c5g : Topo.ClassicalInputs.GraphGeneralPosition) →
                        (c5c : Topo.ClassicalInputs.BigonCriterion) →
                          (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators) →
                            Topo.Complex.StrongDeformationRetract
                              (Topo.ConditionalCurveContractibility.X_subset_A c1 c5g c5c c5s)

Topo.CurveComplexContractibility.genus_two_contractible :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c2a : Topo.ClassicalInputs.JordanSchoenflies)
  (c2b : Topo.ClassicalInputs.ArcNonseparation) (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy)
  (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit) (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy)
  (hS : Topo.TwoPointDiskTwist.DiskArcStraightening) (hB : Topo.TwoPointDiskTwist.TwoStrandBraidGeneration)
  (c5e : Topo.ClassicalInputs.DiskPointTransport) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators)
  (hHcone : Topo.GenusTwoCoverInputs.ConeCompatibleCoverExists)
  (hHL : Topo.GenusTwoCoverInputs.UnbranchedHomotopyLifting) (hMC : Topo.GenusTwoCoverInputs.SymmetricMappingClasses)
  (hCC : Topo.GenusTwoCoverInputs.ChangeCoordinates) (hBH : Topo.GenusTwoCoverInputs.BirmanHilden)
  (hDCC : Topo.LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : Topo.LiftReverseAdjacency.CrossingPairCoordinates)
  (hE : Topo.TwistClassical.EquivariantCollar) (hTC : Topo.TwistClassical.TwistComparison)
  (hSquare : Topo.TwoPointDiskTwist.HalfTwistSquareNormalForm)
  (hPower : Topo.TwoPointDiskTwist.NonzeroDehnTwistPowerRigidity)
  (hHatcher : ContractibleSpace Topo.MarkedSphere.A.Realization) (curveG : Topo.GenusTwoInputs.GeneralPosition)
  (curveP : Topo.GenusTwoInputs.SeparatingParity) (curveC : Topo.GenusTwoInputs.SeparatingCut)
  (curveA : Topo.GenusTwoInputs.AnnulusIsotopy) (curveT : Topo.GenusTwoInputs.TorusDichotomy)
  (curveI : Topo.GenusTwoInputs.IncompressibleEssential) (curveB : Topo.GenusTwoInputs.BigonCriterion)
  (curveE : Topo.GenusTwoInputs.ClosedCurveBaer) (diskJ : Topo.StandardSubsurfaceCurves.DiskSchoenflies)
  (boundary : Topo.StandardSubsurfaceCurves.BoundaryPreservation)
  (interiorG : Topo.StandardSubsurfaceCurves.InteriorGeneralPosition)
  (interiorB : Topo.StandardSubsurfaceCurves.InteriorBigonCriterion)
  (annulusC : Topo.StandardSubsurfaceCurves.AnnulusCircleClassification)
  (disjointA : Topo.StandardSubsurfaceCurves.DisjointIsotopicAnnulus)
  (interiorE : Topo.StandardSubsurfaceCurves.InteriorCurveBaer) (parallel : Topo.StandardSubsurfaceCurves.ParallelCopy)
  (curveS : Topo.GenusTwoInputs.TorusSlopes), ContractibleSpace Topo.GenusTwo.K.Realization

Topo.CurveComplexContractibility.conditional_contractibility_chain_direct :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c2b : Topo.ClassicalInputs.ArcNonseparation)
  (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit)
  (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) (c4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy)
  (c5e : Topo.ClassicalInputs.DiskPointTransport) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators)
  (hHcone : Topo.GenusTwoCoverInputs.ConeCompatibleCoverExists)
  (hHL : Topo.GenusTwoCoverInputs.UnbranchedHomotopyLifting) (hMC : Topo.GenusTwoCoverInputs.SymmetricMappingClasses)
  (hCC : Topo.GenusTwoCoverInputs.ChangeCoordinates) (hBH : Topo.GenusTwoCoverInputs.BirmanHilden)
  (hDCC : Topo.LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : Topo.LiftReverseAdjacency.CrossingPairCoordinates)
  (hE : Topo.TwistClassical.EquivariantCollar) (hTC : Topo.TwistClassical.TwistComparison)
  (hHR : Topo.TwistClassical.HalfTwistRigidity) (hHatcher : ContractibleSpace Topo.MarkedSphere.A.Realization)
  (curveG : Topo.GenusTwoInputs.GeneralPosition) (curveP : Topo.GenusTwoInputs.SeparatingParity)
  (curveC : Topo.GenusTwoInputs.SeparatingCut) (curveA : Topo.GenusTwoInputs.AnnulusIsotopy)
  (curveT : Topo.GenusTwoInputs.TorusDichotomy) (curveI : Topo.GenusTwoInputs.IncompressibleEssential)
  (curveL : Topo.GenusTwoInputs.IncompressibleIsotopy) (curveN : Topo.GenusTwoInputs.SubsurfaceIntersection)
  (curveS : Topo.GenusTwoInputs.TorusSlopes),
  ContractibleSpace Topo.MarkedSphere.X.Realization ∧
    ContractibleSpace Topo.GenusTwo.KPrime.Realization ∧ ContractibleSpace Topo.GenusTwo.K.Realization

Topo.ClassicalCurveContractibility.proposition61_of_classical :
(hH : Topo.GenusTwoCoverInputs.ConeCompatibleCoverExists) →
  (hT : Topo.ClassicalInputs.RelativeTameness) →
    (hL : Topo.GenusTwoCoverInputs.UnbranchedHomotopyLifting) →
      (hJ : Topo.GenusTwoSphereClassical.Jordan) →
        (hA : Topo.GenusTwoSphereClassical.ArcComplement) →
          (hBH : Topo.GenusTwoCoverInputs.BirmanHilden) →
            (hE : Topo.TwistClassical.EquivariantCollar) →
              (hTC : Topo.TwistClassical.TwistComparison) →
                (hHR : Topo.TwistClassical.HalfTwistRigidity) →
                  (hCC : Topo.GenusTwoCoverInputs.ChangeCoordinates) →
                    (hMC : Topo.GenusTwoCoverInputs.SymmetricMappingClasses) →
                      (hDCC : Topo.LiftReverseAdjacency.DisjointPairCoordinates) →
                        (hOCC : Topo.LiftReverseAdjacency.CrossingPairCoordinates) →
                          Topo.ConditionalCurveContractibility.Proposition61

Topo.ClassicalCurveContractibility.actualVertexEquiv :
(C : Topo.GenusTwoCoverInputs.Cover) →
  (hL : Topo.GenusTwoCoverInputs.UnbranchedHomotopyLifting) →
    (hJ : Topo.GenusTwoSphereClassical.Jordan) →
      (hA : Topo.GenusTwoSphereClassical.ArcComplement) →
        (hBH : Topo.GenusTwoCoverInputs.BirmanHilden) →
          (hE : Topo.TwistClassical.EquivariantCollar) →
            (hTC : Topo.TwistClassical.TwistComparison) →
              (hHR : Topo.TwistClassical.HalfTwistRigidity) →
                (hCC : Topo.GenusTwoCoverInputs.ChangeCoordinates) →
                  (hMC : Topo.GenusTwoCoverInputs.SymmetricMappingClasses) →
                    Topo.MarkedSphere.X.FaceVertex ≃ Topo.GenusTwo.KPrime.FaceVertex

Topo.CurveComplexContractibility.genus_two_contractible_direct :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c2b : Topo.ClassicalInputs.ArcNonseparation)
  (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit)
  (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) (c4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy)
  (c5e : Topo.ClassicalInputs.DiskPointTransport) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators)
  (hHcone : Topo.GenusTwoCoverInputs.ConeCompatibleCoverExists)
  (hHL : Topo.GenusTwoCoverInputs.UnbranchedHomotopyLifting) (hMC : Topo.GenusTwoCoverInputs.SymmetricMappingClasses)
  (hCC : Topo.GenusTwoCoverInputs.ChangeCoordinates) (hBH : Topo.GenusTwoCoverInputs.BirmanHilden)
  (hDCC : Topo.LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : Topo.LiftReverseAdjacency.CrossingPairCoordinates)
  (hE : Topo.TwistClassical.EquivariantCollar) (hTC : Topo.TwistClassical.TwistComparison)
  (hHR : Topo.TwistClassical.HalfTwistRigidity) (hHatcher : ContractibleSpace Topo.MarkedSphere.A.Realization)
  (curveG : Topo.GenusTwoInputs.GeneralPosition) (curveP : Topo.GenusTwoInputs.SeparatingParity)
  (curveC : Topo.GenusTwoInputs.SeparatingCut) (curveA : Topo.GenusTwoInputs.AnnulusIsotopy)
  (curveT : Topo.GenusTwoInputs.TorusDichotomy) (curveI : Topo.GenusTwoInputs.IncompressibleEssential)
  (curveL : Topo.GenusTwoInputs.IncompressibleIsotopy) (curveN : Topo.GenusTwoInputs.SubsurfaceIntersection)
  (curveS : Topo.GenusTwoInputs.TorusSlopes), ContractibleSpace Topo.GenusTwo.K.Realization

Topo.CurveComplexContractibility.real_strongDeformationRetraction_X :
(c1 : Topo.ClassicalInputs.RelativeTameness) →
  (c1r : Topo.ClassicalInputs.PLRegularNeighborhood) →
    (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) →
      (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem) →
        (c2a : Topo.ClassicalInputs.JordanSchoenflies) →
          (c2b : Topo.ClassicalInputs.ArcNonseparation) →
            (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) →
              (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit) →
                (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) →
                  (c4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy) →
                    (c5e : Topo.ClassicalInputs.DiskPointTransport) →
                      (c5g : Topo.ClassicalInputs.GraphGeneralPosition) →
                        (c5c : Topo.ClassicalInputs.BigonCriterion) →
                          (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators) →
                            Topo.Complex.StrongDeformationRetract
                              (Topo.ConditionalCurveContractibility.X_subset_A c1 c5g c5c c5s)

Topo.OpenEdgeFlatness.openEdgeLocalFlatness :
∀ (E : Type) [inst : Fintype E] (G : Topo.ClassicalInputs.ArcSystem E),
  (∀ (e : E), Topo.ClassicalInputs.OctahedralPL ↑(G.arc e)) → G.OpenEdgeLocalFlatness

Topo.TwoPointDiskTwist.diskInteriorEndpointIsotopy_of_schoenflies_braid :
∀ (hS : Topo.TwoPointDiskTwist.DiskArcStraightening) (hB : Topo.TwoPointDiskTwist.TwoStrandBraidGeneration),
  Topo.ClassicalInputs.DiskInteriorEndpointIsotopy

Topo.TwoPointDiskTwist.halfTwistRigidity_of_square_power_schoenflies_braid :
∀ (hS : Topo.TwoPointDiskTwist.DiskArcStraightening) (hB : Topo.TwoPointDiskTwist.TwoStrandBraidGeneration)
  (hSquare : Topo.TwoPointDiskTwist.HalfTwistSquareNormalForm)
  (hPower : Topo.TwoPointDiskTwist.NonzeroDehnTwistPowerRigidity), Topo.TwistClassical.HalfTwistRigidity

Topo.StandardSubsurfaceCurves.incompressibleIsotopy_of_bigon_annulus :
∀ (hM : Topo.GenusTwoInputs.PolygonRegularity) (hJ : Topo.ClassicalInputs.JordanSchoenflies)
  (hDS : Topo.StandardSubsurfaceCurves.DiskSchoenflies) (hB : Topo.GenusTwoInputs.BigonCriterion)
  (hE : Topo.GenusTwoInputs.ClosedCurveBaer) (hI : Topo.GenusTwoInputs.IncompressibleEssential)
  (hBP : Topo.StandardSubsurfaceCurves.BoundaryPreservation)
  (hGP : Topo.StandardSubsurfaceCurves.InteriorGeneralPosition)
  (hIB : Topo.StandardSubsurfaceCurves.InteriorBigonCriterion)
  (hAC : Topo.StandardSubsurfaceCurves.AnnulusCircleClassification)
  (hDA : Topo.StandardSubsurfaceCurves.DisjointIsotopicAnnulus) (hEB : Topo.StandardSubsurfaceCurves.InteriorCurveBaer)
  (hPC : Topo.StandardSubsurfaceCurves.ParallelCopy), Topo.GenusTwoInputs.IncompressibleIsotopy

Topo.StandardSubsurfaceCurves.subsurfaceIntersection_of_bigon :
∀ (hM : Topo.GenusTwoInputs.PolygonRegularity) (hJ : Topo.ClassicalInputs.JordanSchoenflies)
  (hDS : Topo.StandardSubsurfaceCurves.DiskSchoenflies) (hB : Topo.GenusTwoInputs.BigonCriterion)
  (hE : Topo.GenusTwoInputs.ClosedCurveBaer) (hI : Topo.GenusTwoInputs.IncompressibleEssential)
  (hBP : Topo.StandardSubsurfaceCurves.BoundaryPreservation)
  (hGP : Topo.StandardSubsurfaceCurves.InteriorGeneralPosition)
  (hIB : Topo.StandardSubsurfaceCurves.InteriorBigonCriterion), Topo.GenusTwoInputs.SubsurfaceIntersection

Topo.ClassicalCurveContractibility.genus_two_contractible_of_classical :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c2b : Topo.ClassicalInputs.ArcNonseparation)
  (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) (c4l : Topo.ClassicalInputs.BasedLoopIsotopy)
  (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) (c4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy)
  (c5e : Topo.ClassicalInputs.DiskPointTransport) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators)
  (fill : Topo.ConditionalCurveContractibility.SameBaseLoopFillings)
  (hHcone : Topo.GenusTwoCoverInputs.ConeCompatibleCoverExists)
  (hHL : Topo.GenusTwoCoverInputs.UnbranchedHomotopyLifting) (hMC : Topo.GenusTwoCoverInputs.SymmetricMappingClasses)
  (hCC : Topo.GenusTwoCoverInputs.ChangeCoordinates) (hBH : Topo.GenusTwoCoverInputs.BirmanHilden)
  (hDCC : Topo.LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : Topo.LiftReverseAdjacency.CrossingPairCoordinates)
  (hE : Topo.TwistClassical.EquivariantCollar) (hTC : Topo.TwistClassical.TwistComparison)
  (hHR : Topo.TwistClassical.HalfTwistRigidity) (hHatcher : ContractibleSpace Topo.MarkedSphere.A.Realization)
  (curveG : Topo.GenusTwoInputs.GeneralPosition) (curveP : Topo.GenusTwoInputs.SeparatingParity)
  (curveC : Topo.GenusTwoInputs.SeparatingCut) (curveA : Topo.GenusTwoInputs.AnnulusIsotopy)
  (curveT : Topo.GenusTwoInputs.TorusDichotomy) (curveI : Topo.GenusTwoInputs.IncompressibleEssential)
  (curveL : Topo.GenusTwoInputs.IncompressibleIsotopy) (curveN : Topo.GenusTwoInputs.SubsurfaceIntersection)
  (curveS : Topo.GenusTwoInputs.TorusSlopes), ContractibleSpace Topo.GenusTwo.K.Realization

Topo.ClassicalCurveContractibility.conditional_contractibility_chain_of_classical :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c2b : Topo.ClassicalInputs.ArcNonseparation)
  (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) (c4l : Topo.ClassicalInputs.BasedLoopIsotopy)
  (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) (c4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy)
  (c5e : Topo.ClassicalInputs.DiskPointTransport) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators)
  (fill : Topo.ConditionalCurveContractibility.SameBaseLoopFillings)
  (hHcone : Topo.GenusTwoCoverInputs.ConeCompatibleCoverExists)
  (hHL : Topo.GenusTwoCoverInputs.UnbranchedHomotopyLifting) (hMC : Topo.GenusTwoCoverInputs.SymmetricMappingClasses)
  (hCC : Topo.GenusTwoCoverInputs.ChangeCoordinates) (hBH : Topo.GenusTwoCoverInputs.BirmanHilden)
  (hDCC : Topo.LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : Topo.LiftReverseAdjacency.CrossingPairCoordinates)
  (hE : Topo.TwistClassical.EquivariantCollar) (hTC : Topo.TwistClassical.TwistComparison)
  (hHR : Topo.TwistClassical.HalfTwistRigidity) (hHatcher : ContractibleSpace Topo.MarkedSphere.A.Realization)
  (curveG : Topo.GenusTwoInputs.GeneralPosition) (curveP : Topo.GenusTwoInputs.SeparatingParity)
  (curveC : Topo.GenusTwoInputs.SeparatingCut) (curveA : Topo.GenusTwoInputs.AnnulusIsotopy)
  (curveT : Topo.GenusTwoInputs.TorusDichotomy) (curveI : Topo.GenusTwoInputs.IncompressibleEssential)
  (curveL : Topo.GenusTwoInputs.IncompressibleIsotopy) (curveN : Topo.GenusTwoInputs.SubsurfaceIntersection)
  (curveS : Topo.GenusTwoInputs.TorusSlopes),
  ContractibleSpace Topo.MarkedSphere.X.Realization ∧
    ContractibleSpace Topo.GenusTwo.KPrime.Realization ∧ ContractibleSpace Topo.GenusTwo.K.Realization

Topo.CurveComplexContractibility.real_budget_for_layer :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy)
  (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit) (p : ℕ) (S : Topo.MarkedSphere.badFiltration.LayerFace p),
  ∃ (D : Topo.ConditionalCurveContractibility.FaceData ↑↑S),
    D.certificate.model.ObjectPlanarity ∧
      D.certificate.model.Legal ∧
        D.certificate.model.PureBad ∧
          ∃ (r : Finset (Topo.Budget.Atom (Topo.Budget.LocalEdge ↑↑S) (Fin D.certificate.faceCount))),
            D.certificate.model.GoodFace r

Topo.CurveComplexContractibility.real_coneHypothesis :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c2b : Topo.ClassicalInputs.ArcNonseparation)
  (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit)
  (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) (c4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy)
  (c5e : Topo.ClassicalInputs.DiskPointTransport) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators),
  Topo.MarkedSphere.badFiltration.ConeHypothesis

Topo.CurveComplexContractibility.face_card_le_1920 :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy)
  (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit) (s : Finset Topo.MarkedSphere.Vertex)
  (hs : s ∈ Topo.MarkedSphere.A.faces), s.card ≤ 1920

Topo.CurveComplexContractibility.bad_card_le_1920 :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy)
  (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit) (s : Finset Topo.MarkedSphere.Vertex)
  (hs : s ∈ Topo.MarkedSphere.A.faces), (Topo.MarkedSphere.badFiltration.bv s).card ≤ 1920

Topo.CurveComplexContractibility.real_strongDeformationRetraction_Y0 :
(c1 : Topo.ClassicalInputs.RelativeTameness) →
  (c1r : Topo.ClassicalInputs.PLRegularNeighborhood) →
    (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) →
      (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem) →
        (c2a : Topo.ClassicalInputs.JordanSchoenflies) →
          (c2b : Topo.ClassicalInputs.ArcNonseparation) →
            (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) →
              (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit) →
                (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) →
                  (c4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy) →
                    (c5e : Topo.ClassicalInputs.DiskPointTransport) →
                      (c5g : Topo.ClassicalInputs.GraphGeneralPosition) →
                        (c5c : Topo.ClassicalInputs.BigonCriterion) →
                          (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators) →
                            Topo.Complex.StrongDeformationRetract
                              (Topo.BadFiltration.stage_subset Topo.MarkedSphere.badFiltration 0)

Topo.CurveComplexContractibility.real_nonempty_strongDeformationRetraction_X :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c2b : Topo.ClassicalInputs.ArcNonseparation)
  (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit)
  (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) (c4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy)
  (c5e : Topo.ClassicalInputs.DiskPointTransport) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators),
  Nonempty (Topo.Complex.StrongDeformationRetract (Topo.ConditionalCurveContractibility.X_subset_A c1 c5g c5c c5s))
```

<!-- END MACHINE-CHECKED TYPES -->

## Build and verification

Requirements: elan, the toolchain in `lean-toolchain`
(`leanprover/lean4:v4.35.0-rc3`), Mathlib `v4.35.0-rc3` with dependency revisions
locked by `lake-manifest.json`, and Python 3.9 or newer. On a new machine,
install elan and prepare the pinned toolchain/packages first. Initial setup
may require network access:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get
```

With the locked dependencies and toolchain present, checking is offline:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake --no-cache build
python3 verification/verify.py
```

The verifier uses Python's standard library and Lake/Lean, without a downloader,
Git commands or secret-file reads. It checks frozen statement/specification
and configuration hashes; Mathlib-only imports; all public Lean sources for
forbidden shortcuts and kernel-check overrides; default-build coverage;
portable source paths; the full default build; README machine types; complete main and sphere type prints;
parameter definitions; and actual `#print axioms` for **61 key declarations**. It also checks every project declaration, including private/generated constants,
for axiom dependencies, declaration kind, unsafe flags and implementation attributes,
and independently replays all project declarations in a fresh trust-zero kernel environment,
and runs disposable-copy negative regressions, including diagnostic interpolation across
line breaks and intervening comments. Brace expressions in all string literals receive
conservative forbidden-item checks, independent of prefixes or macro context.
Every Lean source, printer and verifier/configuration file is frozen. It
records every exported project signature and writes
`verification/results/summary.json`. Failure exits nonzero. Historical module
audits are imported by the default target as well.

For a clean project build, remove only generated `.lake/build` before checking;
retain installed dependencies. Release acceptance also uses a separate
source-only copy without a project build cache. Package symlinks are local
environment conveniences; no package location is embedded in sources.
CI prepares dependencies online, then runs the same verifier and uploads results.

## File map

| Files | Purpose |
| --- | --- |
| `Statements.lean`, `Topo/StatementVerification.lean` | Mathlib-only statements and exact checking proofs |
| `Topo/Basic.lean`, `WeakRealization.lean`, `StrongDeformation.lean`, `BlockGluing.lean`, `CompactSubcomplex.lean`, `FiniteNullContractible.lean` | Infinite weak realization and topology core |
| `Topo/BadFiltration.lean`, `StratifiedRetraction.lean`, `StratifiedContraction.lean` | Bad-face filtration and finite-stage relative contraction |
| `Topo/Budget*.lean`, `RibbonBudget.lean`, `Disk*.lean`, `PuncturedDiskClassification.lean` | Ribbon Budget, standard local path models and chart interfaces |
| `Topo/MarkedSphere.lean`, `Sphere*.lean`, `SixMarkedSphereArcs.lean` | Actual sphere, essential arc classes and A/X |
| `Topo/ClassicalInputs.lean`, `OpenEdgeLocalFlatness.lean`, `ArcCrossingControl.lean` | Corrected/strengthened classical specifications |
| `Topo/RealRibbon.lean`, `Ribbon*.lean`, `OpenEdgeDictionary.lean`, `RealRibbonObjects.lean`, `RealRibbonLegality.lean` | Real certificates, all-Q dictionaries, planarity and conditional Legal |
| `Topo/WeakJordanChart.lean`, `Jordan*.lean`, `OneMarkedJordanDisk.lean`, `TwoMarkedJordanDisk.lean` | Genuine global-valued weak Jordan charts |
| `Topo/RealArcFlagness.lean`, `ArcFiniteRealization.lean`, `SphereArcRealization.lean` | Finite/relative realization, flagness and zero-stage equality |
| `Topo/RealArcBudget.lean`, `RealArcCone.lean`, `ArcComplexUniformBound.lean`, `CurveContractibilityAssembly.lean`, `ClassicalCurveContractibilityAssembly.lean` | Superseded intermediate Budget/Cone and 26-/35-parameter assemblies |
| `Topo/TamedOpenEdgeTransport.lean`, `LegalArcBudget.lean`, `LegalArcCone.lean`, `LegalArcUniformBound.lean`, `LegalArcRetraction.lean`, `CurveComplexContractibilityAssembly.lean` | Legal-based Budget/Cone, bound 1920, direct 14-input retraction and retained 34-input direct theorem |
| `Topo/CurveComplexContractibilityStandard.lean` | Current strengthened 43-input main theorem and standard 14-input sphere retraction |
| `Topo/TwoPoint*.lean`, `MarkedMappingClasses.lean`, `StandardTwistInputs.lean`, `HalfTwist*.lean` | Two-point disk geometry, C4d and HR derivations |
| `Topo/Subsurface*.lean`, `StandardSubsurface*.lean` | Standard surface inputs, L and N derivations |
| `Topo/OpenEdgeCentralChart.lean`, `OpenEdgeArcParameters.lean`, `OpenEdgeTwoRays.lean`, `OpenEdgeSectors.lean`, `OpenEdgeLocalFlatnessProof.lean`, `OpenEdgeFlatness*.lean` | Zero-premise C1e proof and retained open-edge assembly |
| `Topo/GenusTwo*.lean`, `Polygon*.lean`, `Separating*.lean`, `OneHoledTorusFarey.lean` | Fixed surface, regularity, curve inputs and link/deletion geometry |
| `Topo/Farey*.lean`, `Join.lean`, `IndependentDeletion.lean`, `DeletionPushout.lean` | Farey, joins and independent deletion |
| `Topo/*Audit.lean`, `ReleaseTypes.lean`, `ReleaseAudit.lean`, `Topo.lean` | Default-build audits, machine types and complete entry point |
| `docs/`, `verification/`, `.github/workflows/ci.yml` | Documentation, reproducible verifier and CI |

Historical task reports, logs, disposable scripts and packaging records are
outside the public source tree. Every proof/example/audit library module is
reachable from `Topo.lean`.

## Axioms, license and AI assistance

The kernel-axiom whitelist is `propext`, `Classical.choice`, `Quot.sound`.
No project `axiom`, `sorry`, `admit`, unsafe implementation or native decision
shortcut is permitted. Ordinary classical parameters remain mathematical
premises; the whitelist does not prove their truth or joint satisfiability.

Released under [Apache License 2.0](LICENSE). Dependencies retain their licenses.

The code was written by GPT models in **OpenAI Codex**, under human guidance.
**Anthropic Claude** provided planning and independent review. The work has
**not been certified by human experts**. Compilation, specification reviews
and axiom audits apply within the explicit conditional scope above.
