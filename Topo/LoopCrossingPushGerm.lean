import Topo.LoopCrossingPushGraph

/-! Exact initial germs of two embedded intervals sharing a prefix. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.LoopCrossingPush
open ClassicalInputs Topo.PLBigonSurgery JointMinimalPosition HatcherSurgery

theorem initial_germ_of_prefix {X : Type*} [TopologicalSpace X] [T2Space X]
    (f g : C(unitInterval, X)) (hfi : Function.Injective f) (hgi : Function.Injective g)
    (hstart : f 0 = g 0) (τ : unitInterval) (hτ : 0 < τ)
    (hprefix : f '' Set.Icc (0 : unitInterval) τ ⊆ Set.range g) :
    ∃ U : Set X, IsOpen U ∧ f 0 ∈ U ∧ Set.range f ∩ U = Set.range g ∩ U := by
  let p : C(unitInterval, X) :=
    ⟨fun s ↦ f (affI 0 τ s), f.continuous.comp (affI_continuous 0 τ)⟩
  have hp : Set.range p ⊆ Set.range g := by
    rintro x ⟨s, rfl⟩
    exact hprefix ⟨affI 0 τ s, affI_mem_Icc hτ.le s, rfl⟩
  have hgemb := g.continuous.isClosedEmbedding hgi
  let ρ := hgemb.isEmbedding.toHomeomorph.symm
  let φ : C(unitInterval, unitInterval) :=
    ⟨fun t ↦ ρ ⟨p t, hp (Set.mem_range_self t)⟩,
      ρ.continuous.comp (p.continuous.subtype_mk _)⟩
  have hφ : ∀ t, g (φ t) = p t := by
    intro t
    exact congrArg Subtype.val
      (hgemb.isEmbedding.toHomeomorph.apply_symm_apply ⟨p t, hp (Set.mem_range_self t)⟩)
  have hφ0 : φ 0 = 0 := by
    apply hgi
    rw [hφ]
    simpa only [p, ContinuousMap.coe_mk, affI_zero] using hstart
  have hφi : Function.Injective φ := by
    intro s t he
    apply affI_injective hτ
    apply hfi
    exact (hφ s).symm.trans ((congrArg g he).trans (hφ t))
  have hφ1 : 0 < φ 1 := by
    have hn : φ 1 ≠ 0 := fun he ↦ by
      have ht := hφi (he.trans hφ0.symm)
      have hv := congrArg (fun s : unitInterval ↦ (s : ℝ)) ht
      norm_num at hv
    exact lt_of_le_of_ne (φ 1).2.1 (Ne.symm hn)
  let Kf := f '' Set.Ici τ
  let Kg := g '' Set.Ici (φ 1)
  have hKf : IsClosed Kf := (isClosed_Ici.isCompact.image f.continuous).isClosed
  have hKg : IsClosed Kg := (isClosed_Ici.isCompact.image g.continuous).isClosed
  let U := (Kf ∪ Kg)ᶜ
  have h0U : f 0 ∈ U := by
    rintro (⟨s, hs, he⟩ | ⟨s, hs, he⟩)
    · have hs0 := hfi he
      exact (not_le.mpr hτ) (hs0 ▸ hs)
    · have hs0 := hgi (he.trans hstart)
      exact (not_le.mpr hφ1) (hs0 ▸ hs)
  refine ⟨U, (hKf.union hKg).isOpen_compl, h0U, ?_⟩
  apply Set.Subset.antisymm
  · rintro x ⟨⟨s, rfl⟩, hsU⟩
    have hsτ : s < τ := lt_of_not_ge (fun hs ↦ hsU (Or.inl ⟨s, hs, rfl⟩))
    exact ⟨hprefix ⟨s, ⟨s.2.1, hsτ.le⟩, rfl⟩, hsU⟩
  · rintro x ⟨⟨s, rfl⟩, hsU⟩
    have hsφ : s < φ 1 := lt_of_not_ge (fun hs ↦ hsU (Or.inr ⟨s, hs, rfl⟩))
    obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 φ.continuous
      (show s ∈ Set.Icc (φ 0) (φ 1) from ⟨by rw [hφ0]; exact s.2.1, hsφ.le⟩)
    exact ⟨⟨affI 0 τ t, (hφ t).symm.trans (congrArg g ht)⟩, hsU⟩

end Topo.MarkedSphere.LoopCrossingPush
