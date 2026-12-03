module

public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.RationalPoints
public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.ComponentsAndBlockSums

/-!
# Block embeddings of adelic unitary groups

Characterize rational points in a block embedding and show that the embedding has closed image
and induces the topology on its domain.
-/

open Analysis ClassField Existence MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

namespace UnitaryGroups

open Function G Matrix

variable {E : Type*} [Field E] [CMType E]
  {n : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {n₂ : Type*} [Fintype n₂] [DecidableEq n₂] {s₂ : n₂ → ℤˣ}
  {n₁ : Type*} [Fintype n₁] [DecidableEq n₁] {s₁ : n₁ → ℤˣ}
  {e : n₁ ⊕ n₂ ≃ n} (hs : s ∘ e = s₁ ⊕ᵥ s₂)

/-- For the definite spaces `stdSpace` (all signs `1`; `hs` records that `e` keeps these signs), the
block diagonal element `blockEmb hs g` of a pair `g` lies in the rational points `Γ` of
`stdSpace E n` exactly when `g.fst` and `g.snd` lie in those of `stdSpace E n₁` and
`stdSpace E n₂`. -/
@[simp]
lemma SiegelWeil.blockEmb_mem_Gamma_iff (hs : (1 : n → ℤˣ) ∘ e = (1 : n₁ → ℤˣ) ⊕ᵥ (1 : n₂ → ℤˣ))
    {g : G E 1 × G E 1} :
    blockEmb (e := e) hs g ∈ (stdSpace E n).Γ ↔
      g.fst ∈ (stdSpace E n₁).Γ ∧ g.snd ∈ (stdSpace E n₂).Γ := by
  simp [Space.mem_Gamma_iff_range, blockEmb, reindex_equiv e]

/-- The block diagonal embedding `blockEmb hs` of `G E s₁ × G E s₂` into `G E s` is a closed
embedding. -/
@[fun_prop]
lemma G.isClosedEmbedding_blockEmb : Topology.IsClosedEmbedding (blockEmb (E := E) hs) := by
  -- Reindexing along `e` has the continuous left inverse `reindex e.symm hs`, so it is a closed
  -- embedding; so is the block sum.
  have h_signs : (s₁ ⊕ᵥ s₂) ∘ e.symm = s := by simp [← hs, comp_assoc]
  have h_reindex : Topology.IsClosedEmbedding (reindex (E := E) e.symm hs).symm :=
    (reindex e.symm hs).toEquiv.right_inv.isClosedEmbedding (continuous_reindex e.symm hs)
      (continuous_reindex e h_signs)
  have h_sum : Topology.IsClosedEmbedding (sum : G E s₁ × G E s₂ →* G E (s₁ ⊕ᵥ s₂)) := by
    fun_prop
  exact h_reindex.comp h_sum

end UnitaryGroups

end
