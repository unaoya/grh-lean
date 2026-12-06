module

public import Representations.UnitaryGroups.Adelic.Unitary.FiniteRationalEmbedding
public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.ComponentsAndBlockSums

/-!
# Block sums at local levels

The adelic product of a rational and a finite point preserves its local-level membership
under block summation.

## Main definitions and results

* `UnitaryGroups.blockSumOne_mul_mem_localLevel` gives membership of
  `stdEmbFin (U.blockSumOne (γ, γ')) * U.blockSumOne (g, g')`
  in `localLevel (L ⊕ N) S` from membership of the two block products at the same set `S`.

Notions from other files:

* `UnitaryGroups.localLevel n S` is the subgroup of points with integral invertible components
  at each finite place in `S`.

## Relation to the literature

Source: undetermined.
-/

open MatrixAlgebra NumberFields

@[expose] public section

namespace UnitaryGroups

variable {E L N : Type} [Field E] [CMType E] [Fintype L] [DecidableEq L] [Fintype N]
  [DecidableEq N]

/-- `U.blockSumOne (g, g') ∈ localLevel (L ⊕ N) S` when both blocks belong to the local
level at `S`. -/
private lemma blockSumOne_mem_localLevel {S : Set (FinPlace E)} {g : Gf E L} {g' : Gf E N}
    (hg : g ∈ localLevel L S) (hg' : g' ∈ localLevel N S) :
    U.blockSumOne (g, g') ∈ localLevel (L ⊕ N) S := by
  rw [mem_localLevel] at hg hg' ⊢
  simpa [mem_intGL, Gf.atPlace, U.sum, ← map_inv, and_and_and_comm] using
    fun w hw ↦ And.intro (hg w hw) (hg' w hw)

/-- The embedding `stdEmbFin` of rational points into finite adelic points commutes with
`U.blockSumOne`. -/
private lemma stdEmbFin_blockSumOne (γ : U (stdSpace E L).J) (γ' : U (stdSpace E N).J) :
    stdEmbFin (U.blockSumOne (γ, γ')) = U.blockSumOne (stdEmbFin γ, stdEmbFin γ') := by
  refine Subtype.ext ((stdSpace_embFin _).trans ?_)
  ext (i | i) (j | j) <;> simp [U.sum]

/-- If `stdEmbFin γ * g` and `stdEmbFin γ' * g'` belong to the local levels at `S`,
their block sum belongs to `localLevel (L ⊕ N) S`. -/
lemma blockSumOne_mul_mem_localLevel {S : Set (FinPlace E)}
    {γ : U (stdSpace E L).J} {γ' : U (stdSpace E N).J} {g : Gf E L} {g' : Gf E N}
    (hg : stdEmbFin γ * g ∈ localLevel L S) (hg' : stdEmbFin γ' * g' ∈ localLevel N S) :
    stdEmbFin (U.blockSumOne (γ, γ')) * U.blockSumOne (g, g') ∈ localLevel (L ⊕ N) S := by
  simpa [stdEmbFin_blockSumOne, ← map_mul] using blockSumOne_mem_localLevel hg hg'

end UnitaryGroups
