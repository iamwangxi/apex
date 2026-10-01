import Topo.BranchRadialNormalizationPLGerm

/-! Six fixed octahedral cone coordinates, and radial germs at either end.
The signed coordinate permutations preserve the frozen octahedral PL structure. -/
noncomputable section
open Set Topology
namespace Topo.LiftForwardAdjacency
open MarkedSphere ClassicalInputs BranchRadialNormalization BranchRadialNormalizationPLRoute

def axis (k : Mark) : Fin 3 := ![0, 1, 2, 0, 1, 2] k

def linearSymmetry (k : Mark) : Three ≃ₗᵢ[ℝ] Three :=
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 (axis k))
  if k.val < 3 then e else e.trans (LinearIsometryEquiv.neg ℝ)

def sign (k : Mark) : ℝ := if k.val < 3 then 1 else -1

@[simp] theorem linearSymmetry_apply (k : Mark) (v : Three) (i : Fin 3) :
    linearSymmetry k v i = sign k * v (Equiv.swap 0 (axis k) i) := by
  simp [linearSymmetry, sign]
  split_ifs <;> simp

theorem sign_square (k : Mark) : sign k * sign k = 1 := by
  unfold sign; split_ifs <;> norm_num

theorem linearSymmetry_involutive (k : Mark) : Function.Involutive (linearSymmetry k) := by
  intro v
  ext i
  simp only [linearSymmetry_apply, ← mul_assoc, sign_square, one_mul,
    Equiv.swap_apply_self]

@[simp] theorem linearSymmetry_twice (k : Mark) (v : Three) :
    linearSymmetry k (linearSymmetry k v) = v := linearSymmetry_involutive k v

def sphereSymmetry (k : Mark) : Space ≃ₜ Space where
  toFun x := ⟨linearSymmetry k x.1, by
    simpa only [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map] using x.2⟩
  invFun x := ⟨linearSymmetry k x.1, by
    simpa only [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map] using x.2⟩
  left_inv x := Subtype.ext (linearSymmetry_involutive k x.1)
  right_inv x := Subtype.ext (linearSymmetry_involutive k x.1)
  continuous_toFun := ((linearSymmetry k).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((linearSymmetry k).continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem sphereSymmetry_involutive (k : Mark) (x : Space) :
    sphereSymmetry k (sphereSymmetry k x) = x :=
  Subtype.ext (linearSymmetry_involutive k x.1)

def label (k j : Mark) : Mark :=
  ![![0,1,2,3,4,5], ![1,0,2,4,3,5], ![2,1,0,5,4,3],
    ![3,4,5,0,1,2], ![4,3,5,1,0,2], ![5,4,3,2,1,0]] k j

@[simp] theorem sphereSymmetry_mark (k j : Mark) :
    sphereSymmetry k (mark j) = mark (label k j) := by
  apply Subtype.ext
  ext i
  change linearSymmetry k (markVector j) i = markVector (label k j) i
  rw [linearSymmetry_apply]
  fin_cases k <;> fin_cases j <;> fin_cases i <;>
    norm_num [axis, sign, label, markVector, PiLp.single_apply, Equiv.swap_apply_def]

@[simp] theorem label_center (k : Mark) : label k 0 = k := by
  fin_cases k <;> rfl

@[simp] theorem label_involutive (k j : Mark) : label k (label k j) = j := by
  fin_cases k <;> fin_cases j <;> rfl

theorem label_injective (k : Mark) : Function.Injective (label k) :=
  (show Function.Involutive (label k) from label_involutive k).injective

@[simp] theorem symmetry_mem_marks (k : Mark) (x : Space) :
    sphereSymmetry k x ∈ marks ↔ x ∈ marks := by
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨label k j, ?_⟩
    rw [← sphereSymmetry_mark, hj]
    exact sphereSymmetry_involutive k x
  · rintro ⟨j, rfl⟩
    exact ⟨label k j, (sphereSymmetry_mark k j).symm⟩

def coneAt (k : Mark) (z : ℂ) : Space := sphereSymmetry k (conePoint z)

theorem coneAt_openEmbedding (k : Mark) : IsOpenEmbedding (coneAt k) :=
  (sphereSymmetry k).isOpenEmbedding.comp conePoint_openEmbedding

@[simp] theorem coneAt_center (k : Mark) : coneAt k 0 = mark k := by
  simp [coneAt, conePoint_center]

theorem coneAt_marks (k : Mark) (z : ℂ) (hz : coneAt k z ∈ marks) : z = 0 :=
  conePoint_marks z ((symmetry_mem_marks k _).mp hz)

theorem face_symmetry (k : Mark) {p q : Three} (h : OctahedralFacePair p q) :
    OctahedralFacePair (linearSymmetry k p) (linearSymmetry k q) := by
  obtain ⟨hp, hq, s, hs, hsp, hsq⟩ := h
  have habs (v : Three) : (∑ i : Fin 3, |linearSymmetry k v i|) = ∑ i : Fin 3, |v i| := by
    simp only [linearSymmetry_apply, abs_mul]
    have hh : |sign k| = 1 := by unfold sign; split_ifs <;> norm_num
    simp only [hh, one_mul]
    exact Equiv.sum_comp (Equiv.swap 0 (axis k)) (fun i : Fin 3 ↦ |v i|)
  refine ⟨(habs p).trans hp, (habs q).trans hq,
    fun i ↦ sign k * s (Equiv.swap 0 (axis k) i), ?_, ?_, ?_⟩
  · intro i
    have hsign : sign k = 1 ∨ sign k = -1 := by
      unfold sign; split_ifs <;> simp
    rcases hs (Equiv.swap 0 (axis k) i) with hi | hi <;>
      rcases hsign with hj | hj <;> simp [hi, hj]
  · intro i
    simpa only [linearSymmetry_apply, mul_mul_mul_comm, sign_square, one_mul] using
      hsp (Equiv.swap 0 (axis k) i)
  · intro i
    simpa only [linearSymmetry_apply, mul_mul_mul_comm, sign_square, one_mul] using
      hsq (Equiv.swap 0 (axis k) i)

theorem radialSegment_symmetry (k : Mark) (p q : Three) :
    sphereSymmetry k '' radialSegment p q =
      radialSegment (linearSymmetry k p) (linearSymmetry k q) := by
  have hmix (t : unitInterval) :
      linearSymmetry k ((1 - (t : ℝ)) • p + (t : ℝ) • q) =
        (1 - (t : ℝ)) • linearSymmetry k p + (t : ℝ) • linearSymmetry k q := by
    simp only [map_add, map_smul]
  ext x
  constructor
  · rintro ⟨y, ⟨t, ht⟩, rfl⟩
    refine ⟨t, ?_⟩
    change ‖(1 - (t : ℝ)) • linearSymmetry k p + (t : ℝ) • linearSymmetry k q‖ •
      linearSymmetry k y.1 = _
    rw [← hmix, LinearIsometryEquiv.norm_map]
    exact (map_smul (linearSymmetry k) _ _).symm.trans (congrArg (linearSymmetry k) ht)
  · rintro ⟨t, ht⟩
    refine ⟨(sphereSymmetry k).symm x, ⟨t, ?_⟩, by simp⟩
    have he := congrArg (linearSymmetry k) ht
    rw [← hmix, LinearIsometryEquiv.norm_map] at he
    change ‖(1 - (t : ℝ)) • p + (t : ℝ) • q‖ • linearSymmetry k x.1 = _
    simpa only [map_smul, linearSymmetry_twice] using he

theorem PL_symmetry (k : Mark) {Z : Set Space} (h : OctahedralPL Z) :
    OctahedralPL (sphereSymmetry k '' Z) := by
  obtain ⟨n, p, q, hpq, rfl⟩ := h
  refine ⟨n, fun i ↦ linearSymmetry k (p i), fun i ↦ linearSymmetry k (q i),
    fun i ↦ face_symmetry k (hpq i), ?_⟩
  simp only [Set.image_iUnion, radialSegment_symmetry]

def reverseSegment {Z : Set Space} (w : SegmentWitness Z) : SegmentWitness Z where
  first := w.last
  last := w.first
  distinct := w.distinct.symm
  param := w.param ∘ unitInterval.symm
  continuous := w.continuous.comp unitInterval.continuous_symm
  injective := w.injective.comp unitInterval.symm_bijective.injective
  image := by
    rw [Set.range_comp, unitInterval.symm_bijective.surjective.range_eq,
      Set.image_univ, w.image]
  start := by simp [w.finish]
  finish := by simp [w.start]
  avoids t h0 h1 := w.avoids _ (by simpa using h1) (by simpa using h0)

theorem orient_segment {Z : Set Space} (w : SegmentWitness Z) {k : Mark}
    (hk : mark k ∈ Z) : ∃ v : SegmentWitness Z, v.first = k := by
  have hm : k ∈ endpoints Z := (mem_endpoints Z k).mpr hk
  rw [w.endpoints, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with he | he
  · exact ⟨w, he.symm⟩
  · exact ⟨reverseSegment w, he.symm⟩

def symmetrySegment (k : Mark) {Z : Set Space} (w : SegmentWitness Z) :
    SegmentWitness (sphereSymmetry k '' Z) where
  first := label k w.first
  last := label k w.last
  distinct := fun h ↦ w.distinct (label_injective k h)
  param := sphereSymmetry k ∘ w.param
  continuous := (sphereSymmetry k).continuous.comp w.continuous
  injective := (sphereSymmetry k).injective.comp w.injective
  image := by rw [Set.range_comp, w.image]
  start := by simp [w.start]
  finish := by simp [w.finish]
  avoids t h0 h1 hm := w.avoids t h0 h1 ((symmetry_mem_marks k _).mp hm)

/-- The exact whole-set germ in each of the six PRESELECTED cone charts.
The shared endpoint may be either parameter endpoint. -/
theorem PL_radial_graph {Z : Set Space} (w : SegmentWitness Z) {k : Mark}
    (hk : mark k ∈ Z) (hPL : OctahedralPL Z) :
    ∃ R : ℝ, 0 < R ∧ ∃ a : ℝ,
      Z ∩ carrier (coneAt k) R = coneAt k '' graph (fun _ ↦ a) R := by
  obtain ⟨v, hv⟩ := orient_segment w hk
  have hv0 : (symmetrySegment k v).first = 0 := by
    change label k v.first = 0
    rw [hv]
    simpa only [label_center] using label_involutive k 0
  obtain ⟨R, hR, a, he⟩ := PL_radial_graph_at_zero (symmetrySegment k v) hv0 (PL_symmetry k hPL)
  refine ⟨R, hR, a, ?_⟩
  have hh := congrArg (Set.image (sphereSymmetry k)) he
  simp only [Set.image_inter (sphereSymmetry k).injective, carrier_eq,
    Set.image_image, sphereSymmetry_involutive, Set.image_id'] at hh
  rw [carrier_eq]
  exact hh

end Topo.LiftForwardAdjacency
