import Topo.PLBigonSurgeryBigonCorners

/-!
# Corner charts inside prescribed neighbourhoods

Round corner charts at the two corners of an interior empty bigon, inside any prescribed open
neighbourhoods and with disjoint ranges.
-/

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

theorem exists_corner_charts {a b : Arc} (hab : FiniteCrossings a b) (W : EmptyBigon a b)
    (hW : InteriorBigon W) {O : Set Space} (hO : IsOpen O) (hpO : W.left 0 ∈ O)
    (hqO : W.left 1 ∈ O) :
    ∃ Fp Fq : C(GenusTwo.Disk, Space),
      Function.Injective Fp ∧ Fp ⟨0, by simp⟩ = W.left 0 ∧ Set.range Fp ⊆ O ∧
      Disjoint (Set.range Fp) marks ∧ (∀ z, Fp z ∈ a.1 ↔ z.1.im = 0) ∧
      (∀ z, Fp z ∈ b.1 ↔ z.1.re = 0) ∧
      Function.Injective Fq ∧ Fq ⟨0, by simp⟩ = W.left 1 ∧ Set.range Fq ⊆ O ∧
      Disjoint (Set.range Fq) marks ∧ (∀ z, Fq z ∈ a.1 ↔ z.1.im = 0) ∧
      (∀ z, Fq z ∈ b.1 ↔ z.1.re = 0) ∧ Disjoint (Set.range Fp) (Set.range Fq) := by
  have hne : W.left 0 ≠ W.left 1 := fun he ↦ zero_ne_one (W.left_embedding he)
  obtain ⟨Up, Uq, hUp, hUq, hpUp, hqUq, hUdisj⟩ := t2_separation hne
  have hp : CrossesAt a b (W.left 0) := hab.2 _ W.crossing_corner
  have hq : CrossesAt a b (W.left 1) := hab.2 _ (interiorBigon_second_corner W hW)
  obtain ⟨Fp, hFpi, hFp0, hFpO, hFpm, hFpa, hFpb⟩ :=
    exists_corner_disc hp (hUp.inter hO) ⟨hpUp, hpO⟩
  obtain ⟨Fq, hFqi, hFq0, hFqO, hFqm, hFqa, hFqb⟩ :=
    exists_corner_disc hq (hUq.inter hO) ⟨hqUq, hqO⟩
  refine ⟨Fp, Fq, hFpi, hFp0, fun x hx ↦ (hFpO hx).2, hFpm, hFpa, hFpb, hFqi, hFq0,
    fun x hx ↦ (hFqO hx).2, hFqm, hFqa, hFqb, ?_⟩
  rw [Set.disjoint_left]
  rintro x hxp hxq
  exact Set.disjoint_left.mp hUdisj (hFpO hxp).1 (hFqO hxq).1

end Topo.PLBigonSurgery
