module

public import Foundations.LinearAlgebra.Base

/-! # Circle-valued characters of nonarchimedean groups -/

@[expose] public section

namespace UnitaryGroups

open Circle Subgroup

/-- A continuous character χ : G → S¹ of a nonarchimedean topological group G is trivial on a
neighbourhood of 1. -/
lemma char_eventually_eq_one {G : Type*} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    (χ : G →* Circle) (hχ : Continuous χ) : ∀ᶠ k : G in nhds 1, χ k = 1 := by
  -- The preimage of the open arc of radius `π / 2` around `1` contains an open subgroup `K`, and
  -- only `1` has all its positive powers in that arc.
  obtain ⟨K, hK⟩ := NonarchimedeanGroup.is_nonarchimedean _
    (((isOpen_centeredArc (.pi / 2)).preimage hχ).mem_nhds ⟨0, by simp [Real.pi_pos]⟩)
  filter_upwards [K.mem_nhds_one] with k hk
  exact eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun m _ ↦ by simpa using hK (pow_mem hk m)

end UnitaryGroups
