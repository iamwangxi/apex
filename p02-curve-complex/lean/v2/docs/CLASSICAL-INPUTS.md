# Classical surface specifications

The current final theorem's 40 parameters and exact uses are listed in
[DEPENDENCIES](DEPENDENCIES.md). This document also retains auxiliary
specifications that are not parameters of that theorem. Full current Lean
definitions are printed in [PARAMETER-TYPES](PARAMETER-TYPES.md).

The propositions in `Topo/ClassicalInputs.lean` are explicit proof parameters.
They are not kernel axioms and are not globally instantiated. Checking their
definitions with `#print axioms` does not prove the mathematical propositions.
No public theorem takes a conjunction of the entire classical input list.

The underlying space is the unit two-sphere in ℝ³ with six fixed labelled points.
`ArcSystem` is a finite family of actual embedded intervals or based circles,
with pairwise disjoint interiors. Its vertex set includes all endpoints and may
include isolated marked points. It does not assume essentiality or distinct
isotopy classes. `DiskPatch` supplies a homeomorphism from the actual closed
unit disc, matching its interior and boundary to the ambient interior and
frontier of the specified closed subset.

The source references below document the intended classical provenance. The
previous local review checked the available Epstein and Farb–Margalit texts;
Moise, Rourke–Sanderson, Mohar–Thomassen and Massey were not checked page by
page. Their standard results still require derivation into the precise Lean
certificate format. This release preparation used local material only.

| ID and Lean proposition | Statement and applicable conditions | Source and use |
| --- | --- | --- |
| C1 `RelativeTameness` | One ambient isotopy fixing all six marks throughout sends an entire finite embedded graph to finite radial PL segments in subdivisions of the octahedron; loops and parallel edges are allowed | Moise, *Geometric Topology in Dimensions 2 and 3* (1977), relative two-dimensional tameness/PL approximation. Triangulability alone does not prove this relative whole-graph statement. Consumed by `tame_system` and ribbon-certificate construction. |
| C1r `PLRegularNeighborhood` | A common PL graph has an arbitrarily small disk-and-band regular neighborhood, with exact attaching sides, midlines, mark intersections and a deformation fixing the graph | Moise; Rourke–Sanderson, *Introduction to Piecewise-Linear Topology* (1972), regular neighborhoods. Includes empty edge families, isolated vertices and loops. Consumed by ribbon-certificate construction. |
| C2a `JordanSchoenflies` | A continuous embedded circle on the sphere has two disjoint nonempty connected open complementary sides; each closure is a closed disc with the specified interior and boundary | Classical Jordan–Schoenflies, Moise. Used only when an actual Jordan witness has been supplied; not every graph-complement closure is a disc. |
| C2b `ArcNonseparation` | The complement of any embedded closed interval on the sphere is connected and nonempty | Jordan arc nonseparation, Moise. Converted to `JordanArcNonseparation`; relevant to Observation 2.4 and nonloop essentiality. |
| C3 `PlanarComplementTheorem` | For every finite graph and actual regular neighborhood, finite actual open complement components and compact genus-zero pieces, charts, boundary circles, rotations, selected band sides, boundary walks, and `V - E + Σ(2-b) = 2` | Mohar–Thomassen, *Graphs on Surfaces* (2001), disk-and-band/rotation descriptions; Massey, *A Basic Course in Algebraic Topology* (1991), compact surfaces; Hatcher, *Algebraic Topology* (2002), §2.2, Euler additivity. A derived certificate specification, not a theorem asserting the ribbon model's subgraph dictionary. |
| C4i `InteriorEndpointIsotopy` | Same distinct interior endpoints and a **proper** segment homotopy: every interior arc parameter at every time avoids every mark. Gives a sphere ambient isotopy fixing the marks | Derived from Epstein (1966), §3.1, pp. 89–90, and Farb–Margalit, *A Primer on Mapping Class Groups* (2012), §1.2.7, pp. 35–36, with puncturing, freely moving endpoint directions, and filling. These conversions remain external. |
| C4d `DiskInteriorEndpointIsotopy` (derived; direct interfaces retain it) | A `DiskPatch`, same distinct interior endpoints, **exactly those two marks in the disc interior**, and ordinary relative segment homotopy. Gives a local isotopy fixing all boundary points and interior marks | Two-point disc consequence of relative coordinates and `PMod(D₂) ≅ PB₂ ≅ ℤ`: Farb–Margalit §§1.3, 9.1.3, 9.3. A full twist supported outside the chosen arc corrects the mapping class. `DiskInteriorEndpointIsotopy.global` retains the exact mark condition. Now derived by `TwoPointDiskTwist.diskInteriorEndpointIsotopy_of_schoenflies_braid` from two standard disk inputs, without needing homotopy for two-point arc uniqueness. |
| C4b `BoundaryEndpointIsotopy` | Both endpoints on the disc boundary, arc interiors proper and avoiding marks, relative homotopy. Gives a local isotopy fixing the entire boundary and marks | Epstein §3.1, together with deleting other marked points and compact support. |
| C4m `MixedEndpointIsotopy` | One boundary endpoint and one interior marked endpoint, arc interior in the disc and avoiding marks, ordinary relative homotopy. Gives a boundary- and mark-fixing local isotopy | Derived point-pushing/cutting-spoke argument. The one-interior-mark case also follows from Farb–Margalit §§1.3, 9.1.3 and `B₁ = 1`. Additional interior marks retain the appropriate winding information. Not a direct citation of Epstein §3.1. |
| C4ls `BasedLoopIsotopySplit` (current main input) | Null based loops bound empty discs; nonzero based-homotopic loops have ambiently isotopic images | Independently reviewed true; Epstein (1966) §1.7, §4.1, Appendix A1 and common compact-support extension. A proof-route split, not a repair of a rejected old C4l. |
| C4l `BasedLoopIsotopy` (retained historical input) | Embedded based circles with a marked basepoint, based homotopy avoiding the other marks. Gives an unoriented-image ambient isotopy fixing the marks | Epstein §4.1 for nonzero classes; Schoenflies for null classes. Cases must be separated. |
| C4 local loop `DiskBasedLoopIsotopy` | The same based-loop comparison inside a `DiskPatch`, with image in its interior and local isotopy fixing boundary and marks | The preceding argument with support chosen in the disc interior. |
| C5a `OpenArcwiseConnected` | Distinct points in a connected open subset of the sphere can be joined by an embedded interval wholly inside it | Surface local charts, local arcwise connectedness and simple-path extraction; Moise. No fixed isotopy class is promised. |
| C5e `DiskPointTransport` | Two equally sized injective labelled interior point configurations in a disc are transported by a boundary-fixing homeomorphism | Farb–Margalit §1.3, change of coordinates. It does not fix the points being transported. |
| C5b `PairGeneralPosition` | Two PL arcs can be made finitely transverse by isotoping just one, fixing the marks | PL general position, Moise/Rourke–Sanderson. No minimal or zero intersection assertion. |
| C5 graph `GraphGeneralPosition` | A PL arc can be made finitely transverse to an existing finite disjoint PL arc system | The same finite PL perturbation tools. No simultaneous-minimum or flagness conclusion. |
| C5c `BigonCriterion` | Two finitely transverse arcs with disjoint isotopic representatives and current intersections admit an empty bigon, including a marked-corner half-bigon | Farb–Margalit §1.2. The point-endpoint/loop conversion remains a derived obligation. `EmptyBigon` supplies an actual closed Jordan disc and precise corner/interior conditions. |
| C5d `BigonCancellation` | An empty bigon can be cancelled by a mark-fixing isotopy supported in any specified suitable open neighborhood, preserving finite transversality and strictly reducing intersection count | Standard local bigon cancellation. Preservation of any other obstacle arcs requires a separate argument. |
| C1e `OpenEdgeLocalFlatnessTheorem` | The same finite PL graph has an unlabelled two-sided local normal form at each open-edge point; no face labels or dictionary are output | Moise/Rourke–Sanderson, two-dimensional PL local straightening; separate independent review judged the precise specification true. The direct PL-chart existence proof is now formalized as `Topo.OpenEdgeFlatness.openEdgeLocalFlatness` without premises. Its flank fields are weaker than a full disjoint open-side chart and may not be treated as such. |
| C5s `BigonSurgeryWithSpectators` | An empty-disc local move reduces target crossings and injects each finite spectator's new crossing set into its old one | Derived controlled-support bigon surgery, rather than ordinary cancellation with an arbitrary witness. Separate independent review judged it true. Local geometric existence is now derived internally from the three reviewed disk statements; finite measures, descent, termination and zero-intersection simultaneous realization are proved downstream. |

C3 groups several boundary circles into a single complementary region. The
connected-graph case gives discs for the compact complement pieces and charts
for the open faces. Bridges or repeated vertices can still prevent a graph
face's closure from being a closed disc. An arbitrary retained-edge dictionary
for the **fixed** ribbon model is not included in C3.

## Correction of false specifications

The old C3, C4i and C4d specifications were judged false in an independent local
review. That finding concerns the old literal quantifiers, not just missing
proofs. They were corrected before this release. The historical Chinese review
and reports are kept outside the public tree.

C3 previously required a fixed reading of both sides of every arbitrarily
parameterized band. Reflecting the transverse coordinate of one band in a
two-edge path forced a turn between disconnected pieces of a vertex-disc
boundary. The corrected output contains `sideChoice : E → Bool`. The proved
`reflectBands` construction and `sideCurve_reflectBands` show that transverse
reflection together with the corresponding side switch preserves the side
curves pointwise. This removes that counterexample; it does not prove all of C3.

C4i and C4d previously allowed an ordinary path homotopy to pass through its own
two marked endpoints at intermediate interior parameters. In a disc containing
three marks p,q,r, a commutator of twists around {p,r} and {q,r} preserves the
ordinary p-to-q class in the disc punctured only at r, yet changes the isotopy
class with all marks fixed. A four-marked-sphere double branched cover detects
the change on torus homology. C4i now requires all intermediate arc interiors to
avoid all marks. C4d instead restricts the disc interior to exactly p and q.
Boundary and exterior marks remain allowed.

Lean proves endpoint-hit exclusion for the proper condition and exclusion of a
third interior mark by the exact two-point condition. It also supplies a proper
reflexive homotopy of the concrete quarter-circle arc and the local-to-global
C4d implication. The commutator/branched-cover counterexample itself and the
general classical isotopy theorems have not been formalized. There is no
ordinary-to-proper homotopy conversion. A punctured-disc path-class equivalence
cannot be used as a global ambient-isotopy classification without further work.

In the current real Cone proof, C4d is derived from `DiskArcStraightening`
and `TwoStrandBraidGeneration`; in a disk with exactly two marks the two
same-endpoint core arcs are isotopic without a homotopy assumption.

## Cover, coordinate and twist route

The main cover route now uses eleven cover/coordinate/twist inputs: HR is
derived from four standard disk/twist inputs, sharing the two disk inputs
already used in the sphere route. Their source bridges and review statuses
appear in the main ledger, along with the unchanged E and TC limitations.
EquivariantCollar, TwistComparison and the historical HalfTwistRigidity
specification were independently reviewed as **true as literally stated in
Lean, with no counterexample or hidden parameter found** ([independent twist review](REVIEWS.md#twist-inputs)).
HR, previously carrying the arc-recovery step of paper Lemma 4.10(ii), is now
derived from the four standard disk/twist inputs ([two-point disk/twist review](REVIEWS.md#two-point-disk-twist)).
E has no directly matching original theorem: its standard two-branch-point
quotient-disc/annulus construction is locally corroborated by Farb–Margalit.
TC covers nonorientable surfaces as well; the book's orientable version needs
a supplementary local annulus argument. Epstein Theorem 3.1 requires boundary
endpoints and cannot directly replace the two-interior-endpoint HR case.
The retained older twist sanity check proves only mark exchange and
nonidentity. The new concrete generator and square normal-form interfaces
are separately reviewed; their source conversions and Lean instances remain
pending as recorded in the ledger.

## Proved in this release

`Topo.OpenEdgeFlatness.openEdgeLocalFlatness :
Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem` is a **zero-premise Lean
proof** of C1e. The central open-edge chart, arc parameters, two-ray geometry
and sectors are constructed in the project. C1e is not a row of the main
parameter ledger. Its kernel dependencies are audited; the existing [open-edge review](REVIEWS.md#open-edge)
record supplies the historical mathematical review, not this proof.

## Derived in this release

The following are conditional Lean derivations, not extra main parameters.
Their complete types are machine printed in README. Mathematical review
statuses belong to the inputs and are taken from the archived records.

| Former input / paper content | Proved deriving theorem | Precise premises |
| --- | --- | --- |
| C4d `DiskInteriorEndpointIsotopy`; Lemma 10.4 local core | `Topo.TwoPointDiskTwist.diskInteriorEndpointIsotopy_of_schoenflies_braid` | `DiskArcStraightening`, `TwoStrandBraidGeneration` only. The stronger two-point arc uniqueness proof does not take a homotopy hypothesis; the adapter ignores C4d's old homotopy argument. |
| HR `HalfTwistRigidity`; Lemma 4.10(ii) arc recovery | `Topo.TwoPointDiskTwist.halfTwistRigidity_of_square_power_schoenflies_braid` | The same two disk inputs, `HalfTwistSquareNormalForm`, `NonzeroDehnTwistPowerRigidity`. Boundary class rigidity, two-point-side selection and actual core-arc recovery are proved internally. |
| L `GenusTwoInputs.IncompressibleIsotopy`; Lemma 6.6 class identification | `Topo.StandardSubsurfaceCurves.incompressibleIsotopy_of_bigon_annulus` | `PolygonRegularity`, `JordanSchoenflies`, `GenusTwoInputs.BigonCriterion`, `ClosedCurveBaer`, `IncompressibleEssential`, and all eight new standard subsurface inputs. The main assembly obtains regularity from the supplied `ConeCompatibleCoverExists` witness. |
| N `GenusTwoInputs.SubsurfaceIntersection`; Lemma 6.6 intersection preservation | `Topo.StandardSubsurfaceCurves.subsurfaceIntersection_of_bigon` | The same five existing inputs and `DiskSchoenflies`, `BoundaryPreservation`, `InteriorGeneralPosition`, `InteriorBigonCriterion`. Disk/bigon localization and ambient minimality are proved internally. |
| S `GenusTwoInputs.TorusSlopes`; one-holed-torus Farey classification and intersection | `Topo.CappedTorusBridge.torusSlopes_of_closedTorus` (data), `torusSlopes_nonempty_of_closedTorus` (existence) | `JordanSchoenflies` (`c2a`), `TorusDichotomy` (`curveT`), `InteriorCurveBaer` (`interiorE`), `BoundaryPreservation` (`boundary`), `ClosedTorusCurveBaer` (`closedBaer`), and `ClosedTorusClassification` chosen from `closedSlopes : ClosedTorusSlopes`. The first four are existing main inputs. The class equivalence, representatives avoiding the entire closed filling disk, and intersection equality are proved internally; S is no longer a main input. |
| C5s `BigonSurgeryWithSpectators` | `Topo.PLBigonSurgery.bigonSurgeryWithSpectators_of_classical` | `JordanSchoenflies`, `ProperDiskArcSchoenflies`, `DiskAlexander`. Surgery disks, target selection, spectator avoidance and physical crossing pairing are proved internally; no controlled surgery is assumed. |
| Hatcher instance `ContractibleSpace A.Realization` | `Topo.CurveComplexMain.hatcher_contractible` | `c1 : RelativeTameness`, `c2a : JordanSchoenflies`, `c2b : ArcNonseparation`, `c4i : InteriorEndpointIsotopy`, `c4ls : BasedLoopIsotopySplit`, `c5g : GraphGeneralPosition`, `c5c : ClassicalInputs.BigonCriterion`, `properArc : PLBigonSurgery.ProperDiskArcSchoenflies`, `hm : MarkedSphere.JointMinimalPosition.FiniteSimultaneousMinimalPosition`. All three geometric specifications are proved internally; no work specification or Hatcher premise is an input. |

### Closed-torus source conversion and strength

**CT-TopologicalDeterminantLowerBound** is the named mathematical source-conversion
sub-claim: for every finite topologically transverse representative pair on the
closed standard torus, `|c ∩ d| ≥ |det|`. Each normal crossing has local index
`+1` or `−1`; the sum is the homological determinant, so the absolute sum is
at most the number of points. This gives the lower inequality for the Lean
`ℕ∞` infimum. Straight linear representatives realize `|det|` and admit the
required `CrossesAt` charts, giving the upper inequality; a translated parallel
copy handles the diagonal. Baer–Epstein identifies homotopy and ambient isotopy
classes, so the textbook minimum agrees with the project's infimum.
The independent review judged this argument valid, but the lower-bound
sub-claim is not separately stated in either cited source and is **not proved
in Lean in this release**. It is a conversion obligation underlying the
`ClosedTorusSlopes` premise, not an extra main parameter or a kernel axiom.

The independent review checked, given `JordanSchoenflies`, `TorusDichotomy`,
`InteriorCurveBaer`, `BoundaryPreservation` and `ClosedTorusCurveBaer`, that
`ClosedTorusSlopes ↔ Nonempty GenusTwoInputs.TorusSlopes`. Thus the new
classification premise is **exactly as strong as S transported to the closed
torus**, where the textbook sources apply. Its one-holed/closed-torus capping,
class and intersection bridges are project proofs. The review also checked
`ClosedTorusSlopesH ↔ (ClosedTorusSlopes ∧ ClosedTorusCurveBaer)`;
the alternative interface changes packaging only. These equivalence checks
are review evidence, not new unconditional instances in the public library.

L and N share the proved minimal-image core; neither target is assumed as an
input to the other proof. The new inputs contain no cut inclusion, subsurface
intersection equality, link/join conclusion or arc-recovery conclusion.

## Mixed endpoints and based loops

For general `MixedEndpointIsotopy`, the one-mark case is insufficient. Cut
along a spoke and use the stabilizer/point-pushing kernel to compare its
relative homotopy class while avoiding every other interior mark. This is a
derived route using Farb–Margalit §§1.3, 9.1.3 and the pure-braid decomposition
in §9.3; retaining winding is essential in a two-mark disc. It is not a direct
quote of Epstein's boundary-to-boundary theorem, and the precise multi-mark
conversion is still outside Lean.

`BasedLoopIsotopySplit` separates nullhomotopy-to-empty-disc from nonzero
based-homotopy-to-isotopy. The former uses Epstein (1966) §1.7. The latter uses
§4.1, Appendix A1 for arbitrary topological parameterizations, and a common
compact support away from the other five punctures before filling them back.
Orientability excludes the Möbius-band exception. The local record independently
judged both fields true. This split is a proof route, not a repair of an old
specification independently judged false: the old unoriented-image C4l was
reviewed true, with its null/nonnull cases separated. The split structure does
not prove the old full null-class isotopy comparison in Lean.
It is the seventh main input. The completed Legal route uses its fields directly
and removes the loop-filling parameter.

<!-- MAIN THEOREM ROUTE NOTE: update only this paragraph when the main inputs change. -->
The main theorem has 40 retained classical parameters. Contractibility of the actual A is derived internally. Proposition 6.1, Budget, Cone, the uniform bound
and the retraction are proved in the project. No filling premise remains.

The previously published 43-parameter theorem
`Topo.CurveComplexContractibility.genus_two_contractible` remains a
**retained intermediate interface**, receiving `curveS : GenusTwoInputs.TorusSlopes`
explicitly. The retained 44-parameter closed-torus theorem derives this S input from two
closed-torus premises through `Topo.CappedTorusBridge.torusSlopes_of_closedTorus`.
The alternative 43-parameter interface
`Topo.CappedTorusBridge.genus_two_contractible_of_closed_torus_single`
packages them as `ClosedTorusSlopesH`. Independent review checked that
`ClosedTorusSlopesH` is equivalent to `ClosedTorusSlopes ∧ ClosedTorusCurveBaer`;
this is a single-premise packaging with no extra strength. Those retained 44/43/43 interfaces
have the same first 42 parameters and conclusion, checked by Lean. The configured
main theorem has its own separate telescope audit.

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

## Reviewed release additions

`properArc : PLBigonSurgery.ProperDiskArcSchoenflies` — Relative planar Schoenflies extension and gluing: split along each proper arc into two Jordan disks, extend the specified boundary maps and glue. Epstein (1966) Appendix A1 supplies the local extension mechanism; Theorem 3.1 gives the stronger relative ambient-isotopy form. Farb–Margalit §1.2.7 alone does not imply pointwise fixation of the entire disk boundary. Independent disk-surgery review: valid as stated; no P0 or blocking P1. Standard corollary, not a verbatim A1–A2 quotation; supplies neither controlled replacement selection nor crossing pairing. No unconditional Lean instance. C5s is derived conditionally from this input, DiskAlexander and JordanSchoenflies.

`hm : MarkedSphere.JointMinimalPosition.FiniteSimultaneousMinimalPosition` — Standard extension of Farb–Margalit Theorem 1.2, Propositions 1.3 and 1.6, Corollary 1.9 and the finite-family paragraph (pp. 21, 24, 27–28, 33), plus the unproved proper-arc remark §1.2.7 (pp. 35–36). Conversion: ideal-geodesic lift/linking gives simplicity and minimality; cusp tails plus compactness give finiteness; transport the labelled end compactification to the round sphere and provide closed-square crossing charts. The relative-boundary half-bigon caveat is irrelevant because endpoints are marked punctures and germs are not fixed. Independent simultaneous-position review: true as stated, no P0, no surgery or contractibility smuggling. P1 citation precision addressed here by adding Proposition 1.6 and explicitly labelling the ideal-end/arc case a standard extension; the conversion argument is mathematical evidence, not a Lean proof. No unconditional Lean instance. Joint minimal representatives and Hatcher surgery consequences are conditional Lean derivations in this release.

## Geometric work specifications proved internally

All three specifications of the Hatcher split are project theorems, with no new classical premise. They are not final main parameters.

| Specification | Actual deriving theorem | Existing classical premises |
| --- | --- | --- |
| A: NonloopDiskSide | `Topo.MarkedSphere.SurgerySpecifications.nonloopdiskside_proved` | RelativeTameness, JordanSchoenflies, ArcNonseparation, ProperDiskArcSchoenflies, DiskAlexander |
| B: LoopCrossingPush | `Topo.MarkedSphere.SurgerySpecifications.loopcrossingpush_proved` | JordanSchoenflies, ProperDiskArcSchoenflies, DiskAlexander |
| C: NonloopCrossingPush | `Topo.MarkedSphere.SurgerySpecifications.nonloopcrossingpush_proved` | JordanSchoenflies, ProperDiskArcSchoenflies, DiskAlexander |

Specification A is reduced to three further geometric sub-specifications, all proved internally:

- WholeIntervalMatching: `Topo.MarkedSphere.ArcSurgerySideTaskMatching.wholeIntervalMatching_proved`.
- InitialCrossingPrefix: `Topo.MarkedSphere.ArcSurgerySideSplit.initialCrossingPrefix_proved`.
- OldArcBoundary: `Topo.MarkedSphere.ArcSurgerySideSplit.oldArcBoundary_proved`.

## Five independent inputs discharged in this release

| Former input | Actual deriving theorem | Retained premises |
| --- | --- | --- |
| DiskAlexander | `Topo.DiskAlexanderScaling.diskAlexander` | None; unconditional Lean proof. |
| UnbranchedHomotopyLifting | `Topo.UnbranchedCoverHomotopyLifting.unbranchedHomotopyLifting` | None; unconditional Lean proof. |
| AnnulusIsotopy | `Topo.AnnulusIsotopyFromBaer.annulusIsotopy_of_closedCurveBaer` | Retained curveE : GenusTwoInputs.ClosedCurveBaer only. |
| DiskSchoenflies | `Topo.DiskSchoenfliesFromSphere.diskSchoenflies_of_jordan` | Retained c2a : JordanSchoenflies only. |
| BoundaryPreservation | `Topo.CappedBoundaryPreservation.boundaryPreservation_of_jordan` | Retained c2a : JordanSchoenflies only. |

The last three rows are conditional consequences of retained classical inputs, not unconditional proofs of those textbook statements. The first two rows are unconditional project theorems.
