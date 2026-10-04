import Topo.ArcSurgeryHalfWindowRetained

/-! Actual retained windows are supplied simultaneously in disjoint neighborhoods. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery.HalfWindow
open ClassicalInputs Topo.PLBigonSurgery JointMinimalPosition

structure DisjointFiberWindows {E : Set Space} (P : DiskPatch E) (β : Arc)
    (points O : Set Space) where
  finite : points.Finite
  neighborhood : Space → Set Space
  neighborhood_open : ∀ x, IsOpen (neighborhood x)
  neighborhood_contains : ∀ x ∈ points, x ∈ neighborhood x
  neighborhood_subset : ∀ x, neighborhood x ⊆ O
  window : (x : points) → FiberWindow P β x.1 (neighborhood x.1)
  disjoint : Pairwise (fun x y : points ↦ Disjoint (window x).disk (window y).disk)

theorem exists_disjoint_retained_windows (hJ : JordanSchoenflies) {β : Arc}
    {w : SegmentWitness β.1} {a : ProperArc} (D : HatcherSurgery.CutData w a)
    (hf : FiniteCrossings a.toArc β) {E : Set Space} (P : DiskPatch E)
    (hE : frontier E = D.raw.carrier) {O : Set Space} (hO : IsOpen O)
    (hcover : D.retained ⊆ O) : Nonempty (DisjointFiberWindows P β D.retained O) := by
  have hfin := D.retained_finite (β := β) hf
  obtain ⟨V, hV, hsep⟩ := hfin.t2_separation
  let U := fun x ↦ V x ∩ O
  have hW : ∀ x : D.retained, Nonempty (FiberWindow P β x.1 (U x.1)) := by
    intro x
    exact exists_retained_fiberWindow hJ D hf P hE x.2 ((hV x.1).2.inter hO)
      ⟨(hV x.1).1, hcover x.2⟩
  let W := fun x : D.retained ↦ Classical.choice (hW x)
  refine ⟨{
    finite := hfin
    neighborhood := U
    neighborhood_open := fun x ↦ (hV x).2.inter hO
    neighborhood_contains := fun x hx ↦ ⟨(hV x).1, hcover hx⟩
    neighborhood_subset := fun _ _ hx ↦ hx.2
    window := W
    disjoint := ?_ }⟩
  intro x y hxy
  exact (hsep x.2 y.2 (fun he ↦ hxy (Subtype.ext he))).mono
    (fun z hz ↦ ((W x).in_open hz).1) (fun z hz ↦ ((W y).in_open hz).1)

theorem exists_cut_avoiding_retained_windows (hJ : JordanSchoenflies) {β : Arc}
    {w : SegmentWitness β.1} {a : ProperArc} (D : HatcherSurgery.CutData w a)
    (hf : FiniteCrossings a.toArc β) {E : Set Space} (P : DiskPatch E)
    (hE : frontier E = D.raw.carrier) :
    Nonempty (DisjointFiberWindows P β D.retained ({w.param D.time}ᶜ)) := by
  apply exists_disjoint_retained_windows hJ D hf P hE isClosed_singleton.isOpen_compl
  intro x hx
  exact hx.2

end Topo.MarkedSphere.HatcherSurgery.HalfWindow
