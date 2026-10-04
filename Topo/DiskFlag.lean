import Topo.Cone
import Topo.EndpointBadFaces
import Topo.DiskArcCertificates

/-! # Flag assembly and the endpoint-filtration version of Lemma 10.1 -/

noncomputable section
open Classical

namespace Topo.Complex
universe u
variable {V : Type u} (K : Complex V)

/-- A face is determined by its vertices and its edges. -/
def IsFlagDisk : Prop := ∀ s : Finset V,
  (∀ v ∈ s, {v} ∈ K.faces) →
  (∀ v ∈ s, ∀ w ∈ s, v ≠ w → {v, w} ∈ K.faces) → s ∈ K.faces

theorem singleton_of_mem {s : Finset V} {v : V} (hv : v ∈ s) (hs : s ∈ K.faces) :
    {v} ∈ K.faces := K.downward (by simpa using hv) hs

theorem pair_of_mem {s : Finset V} {v w : V} (hv : v ∈ s) (hw : w ∈ s)
    (hs : s ∈ K.faces) : {v, w} ∈ K.faces := by
  apply K.downward _ hs
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> assumption

/-- This is the purely combinatorial last step of Lemma 10.8. -/
theorem coneVertex_of_flag (hf : K.IsFlagDisk) {a : V} (ha : {a} ∈ K.faces)
    (he : ∀ w, {w} ∈ K.faces → w ≠ a → {a, w} ∈ K.faces) : K.IsConeVertex a := by
  intro s hs
  apply hf (insert a s)
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hvs
    · exact ha
    · exact K.singleton_of_mem hvs hs
  · intro v hv w hw hne
    rcases Finset.mem_insert.mp hv with hve | hvs
    · subst v
      exact he w (by
        rcases Finset.mem_insert.mp hw with hwe | hws
        · simpa [hwe] using ha
        · exact K.singleton_of_mem hws hs) hne.symm
    · rcases Finset.mem_insert.mp hw with hwe | hws
      · subst w
        simpa [Finset.pair_comm] using he v (K.singleton_of_mem hvs hs) hne
      · exact K.pair_of_mem hvs hws hs

end Topo.Complex

namespace Topo.BadFiltration
universe u v
variable {V : Type u} {E : Type v} {A : Complex V}

/-- Lemma 10.1's flag part is proved for the existing StratifiedContraction endpoint filtration,
assuming the ambient arc complex is flag. No cone or local apex is assumed. -/
theorem endpoint_goodLink_flag (hflag : A.IsFlagDisk) (loop : V → Prop) (ends : V → E)
    (S : (ofEndpoints A loop ends).GoodFace) :
    ((ofEndpoints A loop ends).goodLink S).IsFlagDisk := by
  let F := ofEndpoints A loop ends
  intro t hvertex hedge
  have hv (v : V) (hvt : v ∈ t) := (F.mem_goodLink S {v}).mp (hvertex v hvt)
  have hp (v : V) (hvt : v ∈ t) (w : V) (hwt : w ∈ t) (hne : v ≠ w) :=
    (F.mem_goodLink S {v, w}).mp (hedge v hvt w hwt hne)
  apply (F.mem_goodLink S t).mpr
  refine ⟨?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro v hvt hvs
    exact (Finset.disjoint_left.mp (hv v hvt).1 (by simp) hvs)
  · apply hflag (S.1 ∪ t)
    · intro v hvm
      rcases Finset.mem_union.mp hvm with hvs | hvt
      · exact A.singleton_of_mem hvs S.2.1
      · exact A.singleton_of_mem (by simp) (hv v hvt).2.1
    · intro v hvm w hwm hne
      rcases Finset.mem_union.mp hvm with hvs | hvt
      · rcases Finset.mem_union.mp hwm with hws | hwt
        · exact A.pair_of_mem hvs hws S.2.1
        · exact A.pair_of_mem (by simp [hvs]) (by simp) (hv w hwt).2.1
      · rcases Finset.mem_union.mp hwm with hws | hwt
        · exact A.pair_of_mem (by simp) (by simp [hws]) (hv v hvt).2.1
        · exact A.pair_of_mem (by simp) (by simp) (hp v hvt w hwt hne).2.1
  · apply Finset.Subset.antisymm
    · intro v hvb
      by_cases hvs : v ∈ S.1
      · exact hvs
      have hnb (r : Finset V) (hr : r ∈ (F.goodLink S).faces)
          (hvbr : v ∈ F.bv (S.1 ∪ r)) : False := by
        rw [(F.mem_goodLink S r).mp hr |>.2.2] at hvbr
        exact hvs hvbr
      obtain ⟨hvm, hloop | ⟨hnloop, w, hwm, hwv, hnw, he⟩⟩ :=
        (mem_bv_ofEndpoints A loop ends (S.1 ∪ t) v).mp hvb
      · have hvt := (Finset.mem_union.mp hvm).resolve_left hvs
        exact False.elim (hnb {v} (hvertex v hvt)
          ((mem_bv_ofEndpoints A loop ends _ v).mpr ⟨by simp, Or.inl hloop⟩))
      · have hvt := (Finset.mem_union.mp hvm).resolve_left hvs
        rcases Finset.mem_union.mp hwm with hws | hwt
        · exact False.elim (hnb {v} (hvertex v hvt)
            ((mem_bv_ofEndpoints A loop ends _ v).mpr
              ⟨by simp, Or.inr ⟨hnloop, w, by simp [hws], hwv, hnw, he⟩⟩))
        · exact False.elim (hnb {v, w} (hedge v hvt w hwt hwv.symm)
            ((mem_bv_ofEndpoints A loop ends _ v).mpr
              ⟨by simp, Or.inr ⟨hnloop, w, by simp, hwv, hnw, he⟩⟩))
    · have hbs := F.bv_mono (Finset.subset_union_left : S.1 ⊆ S.1 ∪ t)
      have hbS : F.bv S.1 = S.1 := S.2.2
      rw [hbS] at hbs
      exact hbs

end Topo.BadFiltration

namespace Topo.DiskArc
universe u
variable {B : Type u}

/-- The certified graph is a lower bound on the actual disjointness graph.
Every extension of its edges has the same constructed cone vertex. -/
def graphComplex (k : Kind) (edge : Arc B k → Arc B k → Prop) : Complex (Arc B k) where
  faces := {s | ∀ a ∈ s, ∀ b ∈ s, a ≠ b → edge a b}
  empty_mem := by simp
  downward hst ht := fun a ha b hb hne ↦ ht a (hst ha) b (hst hb) hne

theorem graphComplex_flag (k : Kind) (edge : Arc B k → Arc B k → Prop) :
    (graphComplex k edge).IsFlagDisk := by
  intro s _ he a ha b hb hab
  exact he a ha b hb hab a (by simp) b (by simp) hab

theorem compatible_symm (k : Kind) {a b : Arc B k} (h : Compatible k a b) :
    Compatible k b a := by
  cases k with
  | one => exact Ne.symm h
  | two => exact twoCompatible_symm h

theorem graphComplex_vertex (k : Kind) (edge : Arc B k → Arc B k → Prop)
    (a : Arc B k) : {a} ∈ (graphComplex k edge).faces := by
  intro v hv w hw hn
  exact False.elim (hn ((Finset.mem_singleton.mp hv).trans
    (Finset.mem_singleton.mp hw).symm))

theorem certified_pair (k : Kind) {a b : Arc B k} (h : Compatible k a b) :
    {a, b} ∈ (graphComplex k (Compatible k)).faces := by
  intro v hv w hw hn
  rcases Finset.mem_insert.mp hv with rfl | hv
  · rcases Finset.mem_insert.mp hw with rfl | hw
    · exact False.elim (hn rfl)
    · have he : w = b := Finset.mem_singleton.mp hw
      simpa [he] using h
  · have he : v = b := Finset.mem_singleton.mp hv
    subst v
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact compatible_symm k h
    · exact False.elim (hn (Finset.mem_singleton.mp hw).symm)

/-- The local cone theorem is stable under every completion of spoke--spoke
adjacency. Thus no completeness claim for the certificate graph is needed. -/
theorem local_cone [Nonempty B] (k : Kind) (edge : Arc B k → Arc B k → Prop)
    (hsound : ∀ a b, Compatible k a b → edge a b) :
    (graphComplex k edge).IsConeVertex (apex k) := by
  apply (graphComplex k edge).coneVertex_of_flag (graphComplex_flag k edge)
  · intro a ha b hb hab
    have ha' : a = apex k := by simpa using ha
    have hb' : b = apex k := by simpa using hb
    exact False.elim (hab (ha'.trans hb'.symm))
  · intro w _ hw a ha b hb hab
    rcases Finset.mem_insert.mp ha with ha | ha
    · subst a
      have hb' : b = w := Finset.mem_singleton.mp (by
        rcases Finset.mem_insert.mp hb with hb | hb
        · exact False.elim (hab hb.symm)
        · exact hb)
      subst b
      exact hsound _ _ (apex_compatible k w hw)
    · have ha' : a = w := Finset.mem_singleton.mp ha
      subst a
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact hsound _ _ (compatible_symm k (apex_compatible k w hw))
      · exact False.elim (hab (Finset.mem_singleton.mp hb).symm)

theorem certified_local_cone [Nonempty B] (k : Kind) :
    (graphComplex k (Compatible (B := B) k)).IsConeVertex (apex k) :=
  local_cone k (Compatible (B := B) k) (fun _ _ h ↦ h)

end Topo.DiskArc
