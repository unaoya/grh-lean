module

public import AutomorphicTheory.AutomorphicForm.General.GluedLevel
public import AutomorphicTheory.AutomorphicForm.General.LastRowCongruence
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ResidueTranslations

/-!
# Stages and congruence levels of a graded lift

For a chain of length `m = 2 * ϱ + 2`, each stage `j ≤ 2 * ϱ + 1` satisfies `j < m`.
At the initial stage, the last-row congruence at the split prime gives
`Y.inclXFin g ∈ levelOf w ⊥` for the glued lattice.

## Relation to the literature

Source: new. The level assertion applies the glued-lattice criterion in
`AutomorphicTheory.AutomorphicForm.General.GluedLevel` at the split prime.
-/

open AutomorphicForm NumberFields UnitaryGroups Weil

@[expose] public section


open Exchange

namespace ThetaLift

/-- If `m = 2 * ϱ + 2`, then `j ≤ 2 * ϱ + 1` implies `j < m`. -/
lemma lt_liftCount_of_le_lastStage {m ϱ j : ℕ} (hm : m = 2 * ϱ + 2)
    (hj : j ≤ 2 * ϱ + 1) : j < m := by
  rw [hm]
  exact Nat.lt_succ_of_le hj

end ThetaLift

namespace UnitaryGroups.Grading

open AutomorphicForm.Seesaw NumberField
open scoped NumberField

/-- The definite block inclusion has `Y.inclXFin g ∈ levelOf w ⊥` for a last-row
congruence at a split prime `N`, provided none of the places `w i` lies above `N`. -/
theorem inclXFin_mem_levelOf_of_lastRowCongruenceLevel
    {E X ι I : Type} [Field E] [CMType E] [Fintype X] [DecidableEq X]
    [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} {V : Space E ι ε} {s N : ℕ}
    [Fact N.Prime] (Y : Grading V (N : E) (X ⊕ Unit) s)
    {a π : (𝔸f E)ˣ} {u : unitary (𝔸f E)} {π₀ : 𝓞 E}
    {S : Finset (FinPlace E)} {w : I → FinPlace E}
    (hL : Y.SpansLattice a π u) (hS : IsSplitLevel S N) (hπ : IsSplitSquarefree S (N : E) π)
    (hπ_val : π.val = algebraMap (𝓞 E) (𝔸f E) π₀)
    (hw : ∀ i, (N : 𝓞 E) ∉ (w i).asIdeal)
    {g : Gf E (X ⊕ Unit)} (hg : g ∈ lastRowCongruenceLevel (levelOf w ⊥) π₀) :
    Y.inclXFin g ∈ levelOf w ⊥ := by
  obtain ⟨h_level, h_row⟩ := mem_lastRowCongruenceLevel.1 hg
  refine Y.inclXFin_mem_levelOf hL hπ ?_
    (fun i hi ↦ hw i ((hS.natCast_mem_iff (w i)).2 (.inl hi)))
    (fun i hi ↦ hw i ((hS.natCast_mem_iff (w i)).2 (.inr hi))) h_level
  rwa [hπ_val]

end UnitaryGroups.Grading
