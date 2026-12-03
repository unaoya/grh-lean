module

public import New.NumberTheory.Twists.LiftCharacters
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import NumberTheory.CyclotomicTower.NumberTheory.Field.WeilData
public import New.YoungDiagram.Indices.LiftRanks

/-!
# Characters of definite lifts of even rank

In the ranks of the upper lift, the rank twist followed by the space character gives base change.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open Exchange

namespace New.Data

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar) (j : ℕ)

/-- Let ν = `D.chainChar ϑ i` be the character of U(1)(𝔸) used, for i ≥ 1, by the lift from X_{i-1}
to X_i with the twist ϑ. Applying `Weil.rankTwist` for X_j and then `ClassField.AutChar.spaceChar` in rank
|X_j| to ν gives the Hecke character x ↦ ν(x/x̄), as |X_j| is even. -/
lemma spaceChar_rankTwist (i : ℕ) :
    (rankTwist (D.chainChar ϑ i) (D.X j)).spaceChar (Fintype.card (D.X j)) =
      (D.chainChar ϑ i).baseChange := by
  have h_even : Even (Fintype.card (D.X j)) := by grind [card_X, n]
  exact Exchange.spaceChar_rankTwist h_even.two_dvd

end New.Data
