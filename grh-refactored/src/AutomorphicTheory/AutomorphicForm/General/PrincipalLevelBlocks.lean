module

public import AutomorphicTheory.AutomorphicForm.General.StandardLevelBlocks

/-!
# Block sums in principal congruence levels

Taking a block sum preserves integrality and entrywise congruence to the identity.

## Relation to the literature
Source: known.
-/

open Matrix MatrixAlgebra NumberField NumberFields

@[expose] public section


namespace UnitaryGroups

/-- The block sum of matrices at the same principal level lies at that level in the
larger group. The former `AdmissibleData.formRep_block_one_eq_self` uses a unit matrix in the
second block. -/
lemma block_mem_principalLevel
    {E n N m : Type} [Field E] [NumberField E] [IsCMField E]
    [Fintype n] [DecidableEq n] [Fintype N] [DecidableEq N]
    [Fintype m] [DecidableEq m]
    (ε : N ⊕ m ≃ n) {a : 𝓞 E} {u : Gf E N} {v : Gf E m}
    (hu : u ∈ principalLevel N a) (hv : v ∈ principalLevel m a) :
    U.block ε (u, v) ∈ principalLevel n a := by
  obtain ⟨hu_int, hu_entry⟩ := hu
  obtain ⟨hv_int, hv_entry⟩ := hv
  refine ⟨AutomorphicForm.Rows.block_mem_stdLevel ε ⟨u, hu_int⟩ ⟨v, hv_int⟩,
    ε.surjective.forall₂.2 ?_⟩
  rintro (i | i) (j | j) <;> simp_all [one_apply]
  all_goals exact ⟨0, by simp⟩

end UnitaryGroups

end
