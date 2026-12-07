module

public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.Weil.DualPair.LevelModulus

/-!
# Trivial reduction levels

A level of trivial reduction at a modulus also reduces trivially at its places.
-/

open NumberFields UnitaryGroups

@[expose] public section

open NumberField Matrix in
/-- A modulus level with trivial reduction lies in every level requiring trivial
reduction at a family of places of that modulus. -/
lemma NumberFields.Modulus.levelOfSubgroup_bot_le_levelOf_bot
    {E n I : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    (𝔪 : Modulus E) (w : I → FinPlace E) (h_mem : ∀ i, w i ∈ 𝔪.places) :
    𝔪.levelOfSubgroup (n := n) ⊥ ≤ levelOf w ⊥ := by
  refine Subgroup.map_mono fun k hk ↦ funext fun i ↦ Units.ext ?_
  have h_reduction : 𝔪.reductionGL k = 1 := hk
  simpa using! congrArg (fun u ↦ u.1.map (Weil.Rows.modulusResidue 𝔪 (h_mem i))) h_reduction
