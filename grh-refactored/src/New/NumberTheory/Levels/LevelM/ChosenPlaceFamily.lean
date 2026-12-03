module

public import New.NumberTheory.Levels.LevelM.ChosenPlaces

/-!
# The finite family of chosen places

The family forgets the index (i) and records the underlying place in (E).
-/

open New Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

variable {P : Parameters} (D : Data P) (i : Fin 2)

/-- The map sending a pair (i, w), with w a chosen place above the prime p_i = `D.levelPrime i`, to
the underlying finite place w of E. The chosen places above p_i (`New.Data.ChosenPlace`) are the
finite places of E that divide both p_i and `D.piM`, the complex conjugate of the integer
`D.piMBar` of K of norm p₀p₁. -/
def chosenPlace (x : Σ i : Fin 2, D.ChosenPlace i) : NumberFields.FinPlace D.E := x.2.val

/-- There are only finitely many chosen places above the prime p_i = `D.levelPrime i`. -/
instance : Fintype (D.ChosenPlace i) := (D.finite_isChosen.sep _).fintype

end New.Data
