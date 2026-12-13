# Dependency ledger

<!-- BEGIN MAIN THEOREM SUMMARY -->
The configured main theorem `Topo.CurveComplexMain.genus_two_contractible` has **40 explicit textbook-level classical inputs**, in the ledger order. It has no Hatcher premise or project work specification. C5s and contractibility of the actual A are derived internally. The sphere interface `Topo.CurveComplexMain.strongDeformationRetraction_X` has 14 explicit classical inputs. Proposition 6.1 is constructed in Lean.
<!-- END MAIN THEOREM SUMMARY -->

Complete public types are printed in [README](../README.md); precise input
definitions and the full main type appear in [PARAMETER-TYPES](PARAMETER-TYPES.md).
Verification records all exported project declarations in
`verification/results/declarations.json`.

<!-- BEGIN MAIN PARAMETER LEDGER -->
| # / argument | Category and precise use | Classical provenance and conversion limits | Review status | Proved in Lean? |
| --- | --- | --- | --- | --- |
| 1 `c1 : RelativeTameness` | Classical input. A common mark-fixing ambient motion makes an **already embedded finite arc graph** PL; constructs real face certificates and transports general position back to the original graph. It does not supply simultaneous representatives of a clique. | Moise, *Geometric Topology in Dimensions 2 and 3* (1977), relative two-dimensional tameness. Original independent input review: true. Book-level attribution; exact relative certificate conversion remains. | Independently reviewed as true ([original sphere review](REVIEWS.md#sphere-inputs)). | No; conditional `tame_system` and transports proved. |
| 2 `c1r : PLRegularNeighborhood` | Classical input. Disk-and-band regular neighborhood and graph-fixing deformation for the same PL graph; used in `faceData_exists` and ribbon certificates. | Moise; Rourke–Sanderson, *Introduction to Piecewise-Linear Topology* (1972), regular neighborhoods. Independently judged true, including loops and isolated vertices. | Independently reviewed as true ([original sphere review](REVIEWS.md#sphere-inputs)). | No; downstream certificate assembly proved. |
| 3 `c3 : PlanarComplementTheorem` | Classical input. Actual complement components, compact genus-zero pieces, band side choices, rotations, walks, connected-graph discs and Euler equality. Used for object geometry, dictionaries and homogeneous-family edge counts. | Mohar–Thomassen, *Graphs on Surfaces* (2001); surface classification (Massey); Euler additivity (Hatcher, *Algebraic Topology*, §2.2). **Old literal statement false; corrected statement independently judged true.** | Old specification false; corrected specification independently reviewed as true ([corrected-input review](REVIEWS.md#corrected-inputs)). | No; reflection compensation and downstream geometry proved. |
| 4 `c2a : JordanSchoenflies` | Classical input. Actual Jordan circles have two open sides with closed-disc closures and matching frontier. Used for object boundary shape, good-face `DiskPatch`, empty-region arguments and the bound. | Classical Jordan–Schoenflies, Moise. Independently judged true. A complement certificate alone does not make every graph-face closure a disc. | Independently reviewed as true ([original sphere review](REVIEWS.md#sphere-inputs)). | No; conversion from supplied Jordan witnesses proved. |
| 5 `c2b : ArcNonseparation` | Classical input. Sphere minus an embedded closed interval is connected and nonempty. Ensures nonloop segments/core representatives are essential. | Jordan arc nonseparation, Moise. Independently judged true. | Independently reviewed as true ([original sphere review](REVIEWS.md#sphere-inputs)). | No; conversion to the project's narrower sphere fact proved. |
| 6 `c4i : InteriorEndpointIsotopy` | Classical input. Proper segment homotopy, whose interior avoids **all marks at all times**, gives mark-fixing sphere isotopy. Excludes nonloop empty two-edge regions in real Legal. | Epstein (1966), Theorem 3.1, with puncture/fill and endpoint-direction conversions; Farb–Margalit (2012), §1.2.7. **Old ordinary-homotopy version false; corrected proper version independently judged true.** | Old specification false; corrected specification independently reviewed as true ([corrected-input review](REVIEWS.md#corrected-inputs)). | No; endpoint exclusion and legality consequence proved. |
| 7 `c4ls : BasedLoopIsotopySplit` | Classical input. Separates a null based loop bounding an empty disc from ambient isotopy of nonzero based-loop classes. Used by the completed Legal construction, real Budget, Cone and uniform bound; no loop-filling parameter is required. | Epstein (1966) §1.7, §4.1 and Appendix A1, plus a common compact-support extension away from the other punctures. The split is a proof route, not a repair of a previously rejected old C4l: the old unoriented-image interface was independently reviewed as true. | Both split fields independently reviewed as true ([split based-loop review](REVIEWS.md#based-loops)). | No; completed real Legal and downstream retraction proved from the split fields. |
| 8 `c4m : MixedEndpointIsotopy` | Classical input. Boundary-to-interior spoke path homotopy gives boundary- and mark-fixing local isotopy. Identifies actual located spokes with one-/two-marked Jordan model representatives. | Relative point-pushing/cutting-spoke argument; Farb–Margalit §§1.3, 9.1.3. Independently judged true, but multi-mark conversion is derived, not a direct quote of Epstein. A spoke in a two-point disc must avoid the other point and retain winding. For the general multi-mark case, use the cutting-spoke stabilizer and point-pushing kernel, Farb–Margalit §9.3; the one-mark case alone is not a proof. | Independently reviewed as true, with the general point-pushing derivation still to supply ([original sphere review](REVIEWS.md#sphere-inputs), [corrected-input review](REVIEWS.md#corrected-inputs)). | No; coordinate coverage and certificate soundness proved. |
| 9 `hS : TwoPointDiskTwist.DiskArcStraightening` | Classical input. Boundary-fixed coordinates for one embedded closed interval wholly inside the open disk. Used to derive C4d and to recover arc cores in HR. | Relative planar-arc Schoenflies and regular-neighborhood/outer-boundary extension; Epstein A1 is a local tool for based circles, not a direct single-interval theorem. Farb–Margalit §§1.3.2–1.3.3 support coordinates. P1: precise planar-arc citation and Moise theorem/page remain missing. P2: a TwoPointDisk is a two-mark disk certificate, without every general regular-neighborhood field. | Independently reviewed valid as stated; relative planar-arc source bridge and Lean instance pending ([two-point disk/twist review](REVIEWS.md#two-point-disk-twist)). | No unconditional instance of this retained classical statement; conditional consequences are proved in this release. |
| 10 `hB : TwoPointDiskTwist.TwoStrandBraidGeneration` | Classical input. Every boundary-fixed, standard-pair-set-preserving disk homeomorphism differs from an integer power of the concrete half twist by a relative ambient isotopy. Used for C4d and HR. | Farb–Margalit §9.1.3, Theorem 9.1: Mod(D₂)=B₂. The concrete endpoint trajectories exchange once; the squared difference vector winds once, so the generator is primitive up to sign. P2: identity means an ambient isotopy from identity fixing the boundary and both points, not mere pointwise fixation. Boundary fixation forces orientation preservation; the full marked-sphere mapping-class quotient separately includes reversing homeomorphisms. | Independently reviewed valid as stated; concrete generator primitive up to sign; no Lean instance ([two-point disk/twist review](REVIEWS.md#two-point-disk-twist)). | No unconditional instance of this retained classical statement; conditional consequences are proved in this release. |
| 11 `c5e : DiskPointTransport` | Classical input. Boundary-fixing homeomorphism transports finite labelled interior point configurations. Places standard one-/two-marked models in actual good Jordan discs. | Farb–Margalit §1.3, change of coordinates. Independently judged true; transported points need not remain fixed during transport. | Independently reviewed as true ([original sphere review](REVIEWS.md#sphere-inputs)). | No; coordinate assembly from the supplied map proved. |
| 12 `c5g : GraphGeneralPosition` | Classical input. Makes one PL arc finitely transverse to an existing finite disjoint PL arc graph. Initializes the crossing measures for simultaneous/relative realization and localization. | Finite PL perturbation, Moise/Rourke–Sanderson. Independently judged true. No minimum intersection or simultaneous realization is an input field. | Independently reviewed as true ([original sphere review](REVIEWS.md#sphere-inputs)). | No; transport to original graphs and finite-measure induction proved. |
| 13 `c5c : BigonCriterion` | Classical input. A currently intersecting pair that admits disjoint isotopic representatives has an empty bigon or marked-corner half-bigon. Selects a local cancellation site. | Farb–Margalit §1.2, bigon criterion; point-endpoint/loop conversions still need derivation. Independently judged true. | Independently reviewed as true, with point-endpoint conversions outstanding ([original sphere review](REVIEWS.md#sphere-inputs)). | No; selection/termination consequences proved. |
| 14 `properArc : PLBigonSurgery.ProperDiskArcSchoenflies` | Classical disk input deriving C5s; exact parametrized correspondence for any fully embedded proper disk intervals with matching ordered endpoints. | Relative planar Schoenflies extension and gluing: split along each proper arc into two Jordan disks, extend the specified boundary maps and glue. Epstein (1966) Appendix A1 supplies the local extension mechanism; Theorem 3.1 gives the stronger relative ambient-isotopy form. Farb–Margalit §1.2.7 alone does not imply pointwise fixation of the entire disk boundary. | Independent disk-surgery review: valid as stated; no P0 or blocking P1. Standard corollary, not a verbatim A1–A2 quotation; supplies neither controlled replacement selection nor crossing pairing. | No unconditional Lean instance. C5s is derived conditionally from this input, DiskAlexander and JordanSchoenflies. |
| 15 `hm : MarkedSphere.JointMinimalPosition.FiniteSimultaneousMinimalPosition` | Classical finite simultaneous pairwise minimal position of essential proper arc classes on the six-punctured sphere; triple points are allowed. The Hatcher chain conditionally obtains finite-family pairwise minima, then representatives minimal against the fixed base arc; positive crossing counts are used for strict surgery descent. Only the project's original simultaneous-realization route is restricted to zero intersection. The complete paper Theorem 3.13 is not verified. | Standard extension of Farb–Margalit Theorem 1.2, Propositions 1.3 and 1.6, Corollary 1.9 and the finite-family paragraph (pp. 21, 24, 27–28, 33), plus the unproved proper-arc remark §1.2.7 (pp. 35–36). Conversion: ideal-geodesic lift/linking gives simplicity and minimality; cusp tails plus compactness give finiteness; transport the labelled end compactification to the round sphere and provide closed-square crossing charts. The relative-boundary half-bigon caveat is irrelevant because endpoints are marked punctures and germs are not fixed. | Independent simultaneous-position review: true as stated, no P0, no surgery or contractibility smuggling. P1 citation precision addressed here by adding Proposition 1.6 and explicitly labelling the ideal-end/arc case a standard extension; the conversion argument is mathematical evidence, not a Lean proof. | No unconditional Lean instance. Joint minimal representatives and Hatcher surgery consequences are conditional Lean derivations in this release. |
| 16 `hHcone : ConeCompatibleCoverExists` | Classical existence input. Supplies one connected fully ramified double cover of the fixed polygon and six square charts compatible with the fixed lower cone coordinates. Used to assemble the actual arc/curve simplicial equivalence. | Cover classification and Riemann–Hurwitz; paired square-chart changes and punctured-disc lifting. Compatible charts contain no selected arcs or intersection minima. | Independently reviewed as true ([compatible-cover review](REVIEWS.md#compatible-cover)); exact witness remains unconstructed. | No; compatibility consequences and conditional dictionary assembly proved. |
| 17 `hMC : SymmetricMappingClasses` | Classical input. Gives a fiber-preserving representative for each possibly orientation-reversing genus-two mapping class. Used for vertex surjectivity and a common transport of curve pairs in reverse adjacency. | Birman–Hilden / Margalit–Winarski: genus-two SMod = Mod for preserving classes. A symmetric reflection and cover conjugacy extend this to the stated reversing/variable-cover interface. | Independently reviewed as true, with the reversing extension explicitly required ([closed-curve review](REVIEWS.md#curve-inputs)). | No; conditional dictionary and reverse-adjacency transports proved. |
| 18 `hCC : ChangeCoordinates` | Classical input. A common surface homeomorphism carries essential circles with the same separation type to one another. Used for dictionary surjectivity; does not identify their isotopy classes. | Compact-surface classification and Farb–Margalit §1.3; in genus two separation type determines the homeomorphism orbit. | Independently reviewed as true ([closed-curve review](REVIEWS.md#curve-inputs)). | No; conditional vertex surjectivity proved. |
| 19 `hBH : BirmanHilden` | Classical input. A fiber-preserving homeomorphism isotopic to the identity admits a fiber-preserving identity isotopy. Used to descend the comparison of upstairs twists to the marked sphere and prove dictionary injectivity. | Birman–Hilden property for a regular fully ramified double cover with negative Euler characteristic; Margalit–Winarski. Upstairs isotopy need not fix Weierstrass points. No curve descent is an input field. | Independently reviewed as true ([closed-curve review](REVIEWS.md#curve-inputs)). | No; conditional descent and dictionary injectivity proved. |
| 20 `hDCC : DisjointPairCoordinates` | Classical input. A single homeomorphism identifies ordered disjoint pairs of actual nonseparating circles with distinct isotopy classes. Supplies the zero-intersection case of reverse adjacency. | Compact-surface classification; Farb–Margalit §1.3.3, Example 3. The labelled cut surface is a connected four-holed sphere; distinct classes exclude parallel circles. Boundary matching/gluing conversions remain. | Independently reviewed as true ([pair-coordinate review](REVIEWS.md#pair-coordinates)). | No; arithmetic checks and conditional reverse adjacency proved. |
| 21 `hOCC : CrossingPairCoordinates` | Classical input. A single homeomorphism identifies ordered transverse nonseparating circle pairs with exactly one actual crossing. Supplies the one-intersection case of reverse adjacency. | Farb–Margalit §1.3.3, Example 1; the regular neighborhood and its compact complement are one-holed tori. Labelled skeleton/boundary extension remains. | Independently reviewed as true ([pair-coordinate review](REVIEWS.md#pair-coordinates)). | No; conditional reverse adjacency proved. |
| 22 `hE : EquivariantCollar` | Classical input. Constructs an equivariant two-sided closed annular collar of an already specified invariant circle, with exact core and frontier and local half-turn hypotheses. Used to construct upstairs twists and downstairs half-twist certificates. | Standard-model construction: a closed-disc neighborhood of the quotient core arc lifts to a two-branch-point annulus, giving exact equivariance and frontier. No original theorem directly matches this universal interface. Farb–Margalit §9.4.1 provides local corroboration only. | Independent review: true as literally stated in Lean; no counterexample or hidden parameter found ([independent twist review](REVIEWS.md#twist-inputs)). No Lean instance is supplied. | No; actual twist and descent constructions from a collar proved. |
| 23 `hTC : TwistComparison` | Classical input. Twists from isotopic essential circle cores and arbitrary collar orientations agree up to inverse in the mapping class group. Used to compare upstairs twists before Birman–Hilden descent. | Farb–Margalit §3.1, printed p. 65, supports the orientable version. The Lean statement also covers nonorientable surfaces: the supplied collar ensures a two-sided core, but a local annulus argument must supplement the book. Arbitrary collar coordinates require equality or inverse. | Independent review: true as literally stated in Lean; no counterexample or hidden parameter found ([independent twist review](REVIEWS.md#twist-inputs)). No Lean instance is supplied. | No; conditional twist comparison consequences proved. |
| 24 `hSquare : TwoPointDiskTwist.HalfTwistSquareNormalForm` | Classical input. For every complete half-twist certificate, its square is a boundary Dehn twist with exponent +1 or −1 on a two-mark disk. Supplies the square comparison in HR. | Farb–Margalit §9.1.3 Figure 9.5 and §9.3 p.249. P1: explicitly bridge the full annular quotient certificate to the ellipse disk using J(w)=(w+w⁻¹)/2, compute the square angle, compress the collar relative to branch points and support boundary, and extend outside by identity. Mark exchange or B₂≅ℤ alone does not establish the unit factor. P2: TwoPointDisk is a certificate, not a general regular-neighborhood package; the full marked mapping-class quotient includes reversing homeomorphisms. | Independently reviewed valid for every full certificate with unit exponent up to sign; quotient-to-collar conversion remains an explicit unproved Lean input ([two-point disk/twist review](REVIEWS.md#two-point-disk-twist)). | No unconditional instance of this retained classical statement; conditional consequences are proved in this release. |
| 25 `hPower : TwoPointDiskTwist.NonzeroDehnTwistPowerRigidity` | Classical input. Equality of nonzero signed powers of twists about essential punctured-sphere circles identifies the unoriented circle classes. Each side contains at least two marks. Used for HR before the proved two-point-side and arc recovery. | Farb–Margalit §3.3 p.75, supplemented by §3.1 and §1.2.6 Proposition 1.11. P1: align collar independence/sign and curve-class-to-relative-ambient-isotopy extension, including the topological and marked versions. P2: reversing homeomorphisms belong to the full quotient, but twist equality is still defined by relative identity isotopy. | Independently reviewed valid for essential circles and nonzero signed powers; collar and marked ambient-isotopy source bridges remain; no Lean instance ([two-point disk/twist review](REVIEWS.md#two-point-disk-twist)). | No unconditional instance of this retained classical statement; conditional consequences are proved in this release. |
| 26 `curveG : GenusTwoInputs.GeneralPosition` | Classical input. Finite transverse representative candidates for every pair of actual curve classes, including equal classes. Supports parity/minimum attainment in the separating geometry. | Surface tameness plus general position, Moise; Farb–Margalit §1.2. Curve-input independent review judged true. This accepted integration retains G even where a weaker premise could suffice. | Independently reviewed as true; precise formal interface remains unproved ([closed-curve review](REVIEWS.md#curve-inputs)). | No; conditional geometric argument proved. |
| 27 `curveP : GenusTwoInputs.SeparatingParity` | Classical input. Every finite transverse representative pair meets a separating circle an even number of times. Turns `i ≤ 1` into `i = 0`, for independence and link localization. | Crossing complementary sides / mod-two intersection, Farb–Margalit §1.2. Review judged true for the stronger actual-count interface. | Independently reviewed as true; precise formal interface remains unproved ([closed-curve review](REVIEWS.md#curve-inputs)). | No. |
| 28 `curveC : GenusTwoInputs.SeparatingCut` | Classical input. Each actual essential separating circle cuts the fixed surface into two actual one-holed-torus closures with exact side, boundary, intersection and coverage equations. | Classification of compact surfaces, Massey; collar/change-of-coordinates arguments, Farb–Margalit §1.3. Review judged true; actual-closure identification needs conversion. | Independently reviewed as true; precise formal interface remains unproved ([closed-curve review](REVIEWS.md#curve-inputs)). | No. |
| 29 `curveT : GenusTwoInputs.TorusDichotomy` | Classical input. An essential interior one-holed-torus curve is boundary-parallel or nonseparating. Supplies the classification used in Lemmas 6.4/6.6. | Compact surface classification and annular collars. Review judged true; disk-bounding case is excluded by the curve definition. | Independently reviewed as true; precise formal interface remains unproved ([closed-curve review](REVIEWS.md#curve-inputs)). | No. |
| 30 `curveI : GenusTwoInputs.IncompressibleEssential` | Classical input. Nonperipheral curves in a cut torus remain essential under its actual inclusion into the closed surface. Builds link vertices. | Incompressible subsurfaces with essential boundary, Farb–Margalit §1.2 and §3.3. Review judged true; precise `Cut.include` derivation remains. | Independently reviewed as true; precise formal interface remains unproved ([closed-curve review](REVIEWS.md#curve-inputs)). | No. |
| 31 `curveB : GenusTwoInputs.BigonCriterion` | Classical input. Finite transverse closed curves attain geometric minimum exactly when there is no empty bigon; used to derive L and N. | Farb–Margalit Proposition 1.7 and Lemma 1.8. Innermost empty-bigon extraction and conversion to the topological EmptyBigon interface remain. | Independently reviewed true for the precise finite transverse interface; innermost extraction/topological bridge pending ([closed-curve review](REVIEWS.md#curve-inputs), B). | No unconditional instance of this retained classical statement; conditional consequences are proved in this release. |
| 32 `curveE : GenusTwoInputs.ClosedCurveBaer` | Classical input. Free-homotopic essential closed curves are ambiently isotopic as unoriented images; used to transport included representatives in L and N. | Baer–Epstein on the closed surface. Existential parameterizations permit either direction; topological tameness and extension to Motion remain source-conversion work. | Independently reviewed true; topological tameness and ambient-extension bridge pending ([closed-curve review](REVIEWS.md#curve-inputs), E). | No unconditional instance of this retained classical statement; conditional consequences are proved in this release. |
| 33 `interiorG : StandardSubsurfaceCurves.InteriorGeneralPosition` | Classical input. Interior curves have a nonempty finite transverse representative spectrum, including equal and peripheral classes. Used to choose intrinsic minima for L and N. | Epstein A1 plus PL general position; a standard consequence, not a direct specialization of all of Epstein 2.1. Equal classes admit parallel collar representatives. P1: the fixed quotient now has topological, analytic/orientation and finite-CW certification; the general surface-classification bridge remains external. Source citations alone do not construct remaining classical instances. | Independently reviewed mathematically true including equal/peripheral classes; no Lean instance ([standard subsurface review](REVIEWS.md#standard-subsurfaces)). | No unconditional instance of this retained classical statement; conditional consequences are proved in this release. |
| 34 `interiorB : StandardSubsurfaceCurves.InteriorBigonCriterion` | Classical input. Finite transverse interior circles are minimal iff no EmptyBigon exists. Used by the proved disk/bigon localization and minimal-image core shared by L and N. | Farb–Margalit Proposition 1.7 and Lemma 1.8. P1: simultaneously tame the entire finite transverse pair, identify free-homotopy classes with Lean ambient-isotopy classes using Baer–Epstein, and extract an innermost EmptyBigon. Single-circle A1 alone does not supply simultaneous tameness. P1: the fixed quotient now has topological, analytic/orientation and finite-CW certification; the general surface-classification bridge remains external. Source citations alone do not construct remaining classical instances. | Independently reviewed mathematically true; simultaneous tameness, ambient-class identification and innermost empty-bigon extraction require explicit source bridges ([standard subsurface review](REVIEWS.md#standard-subsurfaces)). | No unconditional instance of this retained classical statement; conditional consequences are proved in this release. |
| 35 `annulusC : StandardSubsurfaceCurves.AnnulusCircleClassification` | Classical input. An essential interior circle in the actual cylinder cobounds an annulus with its zero end. Used in the internal annulus localization for L. | Tameness and compact-surface classification, Farb–Margalit §1.3.1. P2: FM 1.10 alone excludes annular peripheral circles and is not the primary justification. P1: the fixed quotient now has topological, analytic/orientation and finite-CW certification; the general surface-classification bridge remains external. Source citations alone do not construct remaining classical instances. | Independently reviewed mathematically true by tameness and compact-surface classification; FM 1.10 alone is insufficient; no Lean instance ([standard subsurface review](REVIEWS.md#standard-subsurfaces)). | No unconditional instance of this retained classical statement; conditional consequences are proved in this release. |
| 36 `disjointA : StandardSubsurfaceCurves.DisjointIsotopicAnnulus` | Classical input. Disjoint isotopic essential closed-surface circles cobound an embedded annulus. This supplies no subsurface localization; localization for L is proved in the project. | Epstein Lemma 2.4 last assertion; tame the two circles in disjoint neighborhoods to preserve disjointness. Two-sidedness and non-disk-bounding follow from the fixed closed orientable model. P1: the fixed quotient now has topological, analytic/orientation and finite-CW certification; the general surface-classification bridge remains external. Source citations alone do not construct remaining classical instances. | Independently reviewed mathematically true after disjointness-preserving tameness; no localization premise or Lean instance ([standard subsurface review](REVIEWS.md#standard-subsurfaces)). | No unconditional instance of this retained classical statement; conditional consequences are proved in this release. |
| 37 `interiorE : StandardSubsurfaceCurves.InteriorCurveBaer` | Classical input. Free-homotopic interior non-disk-bounding one-holed-torus circles, including peripheral circles, are ambiently isotopic. Used in the internal L proof. | Epstein Theorem 2.1 with A1 covers peripheral circles; an interior collar moves any boundary-contacting homotopy inward. FM 1.10 excludes peripheral circles and cannot cover the full interface alone. P1: the fixed quotient now has topological, analytic/orientation and finite-CW certification; the general surface-classification bridge remains external. Source citations alone do not construct remaining classical instances. | Independently reviewed mathematically true for all specified interior circles including peripheral classes; no Lean instance ([standard subsurface review](REVIEWS.md#standard-subsurfaces)). | No unconditional instance of this retained classical statement; conditional consequences are proved in this release. |
| 38 `parallel : StandardSubsurfaceCurves.ParallelCopy` | Classical input. Every essential closed-surface circle has a disjoint ambiently isotopic parallel copy; its substantive use in the subsurface proof is zero diagonal intersection for L. | Two-sided collar, ambient displacement and Epstein A1. P2: use Farb–Margalit §3.1.1 annular neighborhoods, rather than the inaccurate §1.2.6 collar attribution. P1: the fixed quotient now has topological, analytic/orientation and finite-CW certification; the general surface-classification bridge remains external. Source citations alone do not construct remaining classical instances. | Independently reviewed mathematically true by a two-sided collar and ambient displacement; no Lean instance ([standard subsurface review](REVIEWS.md#standard-subsurfaces)). | No unconditional instance of this retained classical statement; conditional consequences are proved in this release. |
| 39 `closedBaer : CappedTorusBridge.ClosedTorusCurveBaer` | Classical closed-torus input. Free-homotopic essential unparametrized topological circle images in `(ℝ/ℤ)²` are ambiently isotopic under Motion. Used for well-definedness of `toClosed`, and then the proved class and intersection bridge deriving S. | Epstein (1966), Theorem 2.1, with Appendix A1 for topological embeddings; two-sidedness is automatic on the torus. Farb–Margalit Propositions 1.10–1.11 are secondary smooth-model references; the χ=0 proof there is only called similar. Epstein 1.7 supplies essentiality in the classification, rather than the Baer implication itself. | Independent closed-torus review: literally true for the actual Lean model, no P0 or hidden one-holed-torus premise; used once in the class-map direction. Source priority corrected ([closed-torus review](REVIEWS.md#closed-torus)). | No unconditional Lean instance; conditional capping, class and intersection bridges are proved. |
| 40 `closedSlopes : CappedTorusBridge.ClosedTorusSlopes` | Classical closed-torus existence of a slope equivalence on unoriented essential isotopy classes with the absolute-determinant formula for the project’s ℕ∞ infimum over finite topologically transverse representatives. Supplies the classification data used to derive S. | Farb–Margalit Propositions 1.4–1.5 (primitive oriented homotopy classes), §1.2.3 (smooth intersection formula); Epstein 1.7 (non-disk-bounding essentiality), 2.1 and Appendix A1 (topological ambient classes). Named source-conversion sub-claim CT-TopologicalDeterminantLowerBound: every finite topologically transverse pair has \|c∩d\| ≥ \|det\|, because each normal crossing has local index ±1 and their sum is the homological determinant. Linear representatives give ≤ and valid CrossesAt charts; together these identify the attained topological infimum. This sub-claim is neither a separately stated theorem in the cited sources nor proved in Lean here; see below. | Independent closed-torus review: literally true and purely closed-torus, no P0. Given Jordan–Schoenflies, TorusDichotomy, InteriorCurveBaer, BoundaryPreservation and ClosedTorusCurveBaer, the proved bridge makes this premise exactly as strong as Nonempty TorusSlopes (S); the change transports S to the closed surface where the textbook statements apply ([closed-torus review](REVIEWS.md#closed-torus)). | No unconditional Lean instance; `torusSlopes_of_closedTorus` and the contractibility assembly are proved. Topological determinant lower-bound conversion remains unformalized. |
<!-- END MAIN PARAMETER LEDGER -->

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

## What has been discharged

The main declarations do **not** accept Budget, ObjectPlanarity, Legal, good-face
discs, global charts, simultaneous realization, flagness, Cone, a uniform bound,
Lemmas 6.4/6.6 or Theorem 6.8 as extra parameters. Their conditional constructions
are proved from the rows above: real face/ribbon dictionaries and object
planarity; Legal from the completed split-based-loop construction; good Jordan patches; fixed-system
localization; weak Jordan charts with genuine global class values; good-link
cones; `|σ| ≤ 1920` and `|bv σ| ≤ 1920`; stratified relative contraction;
`Y₀ = X`; and the separating-link/Farey deletion bridge for K.

The retained coarse bound is 1920; this release additionally proves the sharp 12 bound and dimension 11. Each nonempty homogeneous
endpoint family has at most 30 edges by Euler and the real empty-low-degree-face
exclusions; there are at most `2^6 = 64` endpoint subsets. The proof covers loops,
parallel edges and unused marks in all actual A faces. This coarse argument alone establishes neither
dimension 11 nor sharpness. The bound is proved, not assumed.

The fixed octagon quotient now has proved compactness, connectedness,
Hausdorffness and two-dimensional local charts. `polygonRegularity` is proved
and no longer a final parameter. A `ChartedSpace ℂ` instance alone is not a
formal orientability or genus computation. The modeled surface is explicitly
the quotient with edge word `a b a⁻¹ b⁻¹ c d c⁻¹ d⁻¹`.

## Review history and supplemental interfaces

The historical input review found **literal falsehoods** in old C3, C4i and C4d.
C3's fixed reading of arbitrarily parametrized bands failed under transverse
reflection; the current certificate chooses `sideChoice : E → Bool`, with a
proved reflection/side-switch compensation. Old C4i/C4d forgot the braid
information when arc homotopies crossed their own marked endpoints. Current
C4i requires proper avoidance of all marks, and current C4d restricts the disc
interior to exactly its two endpoints. Corrected C3/C4 review judged the new
specifications true. There are no compatibility aliases preserving the rejected
statements. See [CLASSICAL-INPUTS](CLASSICAL-INPUTS.md) for the counterexamples.

The [public review summaries](REVIEWS.md) identify each review's object,
conclusion and reservations. They distinguish independent model review,
self-review, historical false specifications and the corrected versions,
and transmitted prior-ledger evidence. They are not human expert certification
or unconditional Lean instances. The standard-input source/model bridges
remain recorded in the corresponding rows. The [adversarial packaging review](REVIEWS.md#packaging-audit) explains the current verification hardening.

`BasedLoopIsotopySplit` is now the seventh main input. Its two fields were
independently reviewed true ([split based-loop review](REVIEWS.md#based-loops)), with Epstein (1966) §1.7, §4.1,
Appendix A1 and common compact-support extension as sources. Splitting is a
proof route, not a repair of an old C4l judged false: the old unoriented-image
interface was reviewed true. The split does not prove the old full null-class
isotopy interface; completed Legal uses the split and removes loop filling.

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

## Other result families and route limits

The five [independent statements](STATEMENTS.md) are checked using definitions
that import only Mathlib: independent deletion, contractible joins, Farey
contractibility, the actual standard punctured-disc path quotient, and the
finite ribbon Budget model. Their hypotheses remain exactly visible in the
statement file; ribbon ObjectPlanarity/Legal are model hypotheses, not the
entire classical package. The punctured-disc ℤ classification is a **path
homotopy** classification, not automatically an ambient-isotopy classification
on the sphere. Older injective `DiskArc.Chart` adapters still require their
stated chart/certificate witnesses. The real main proof instead constructs
weak Jordan charts and does not assume injectivity of a global local-class map.

This is a **replacement strong-deformation-retraction route**. The project does
not verify the paper's §8 relative-chain decomposition, spectral sequence,
convergence or homology argument; nor its full §§3–5 correspondence, §7
all-genus simple connectivity, or the complete paper. Kernel axiom audits
cannot prove the full parameter bundle satisfiable or discharge these omissions.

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

## Octagon model certification and transport

The actual fixed quotient carries a constructed analytic complex atlas:
`Topo.GenusTwo.AnalyticTransitions.spaceAnalyticManifold` states
IsManifold 𝓘(ℂ) ω Space under conformalChartedSpace.
`Topo.GenusTwo.AnalyticTransitions.conformalAtlas_transition_real_det_pos`
proves positivity of real transition derivatives on overlaps, certifying the
orientation of this atlas. The finite Mathlib CW structure is
`Topo.GenusTwo.CWCertification.spaceCWComplex`, with 1/4/1 cells;
`Topo.GenusTwo.OctagonCells.finiteCellDecomposition` supplies the
finite cell certificate and `eulerCharacteristic_eq` gives -2.
These results supplement the constructed compact/Hausdorff quotient topology.

`Topo.CurveComplexMain.genus_two_contractible_of_homeomorph`
transports contractibility to SurfaceCurves.C1 X for any supplied
X ≃ₜ GenusTwo.Space, using the same 40 classical inputs. Space/type/topology
and the homeomorphism are structural data in addition to these 40 inputs.
Classification of all closed orientable genus-two surfaces is still an
external fact; no such general classification theorem is proved here.

## Sharp dimension and X facet classification

`Topo.ArcFaceSharpBound.face_card_le_twelve` bounds every A face by 12.
`Topo.OctahedralTwelveArcFace.arcComplex_maximum_face_size` also
exhibits a 12-vertex A face. `Topo.ArcComplexDimension.X_maximum_face_size`
proves the analogous sharp result for X, hence dimension 11 in the maximum
face-cardinality-minus-one sense. `maximal_iff_triangulation` identifies
X's facets with simple sphere triangulations on the six marks;
`maximal_face_card_eq_twelve` proves all those facets have 12 vertices.
These are conditional geometric results with their precise retained inputs
machine printed in README. They do not classify all A facets.

The retained older retraction proof still uses the coarse 1920 bound; this
does not invalidate the separately proved sharp 12 bound. The sharp stage
identity is `Topo.ArcFaceSharpBound.stage_twelve_eq_arcComplex`.
