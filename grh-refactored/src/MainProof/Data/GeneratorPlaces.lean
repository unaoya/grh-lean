module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.LevelGenerator
public import MainProof.Data.Size

/-! # Places dividing the standard level generator -/

open CyclotomicTower NumberField NumberFields

@[expose] public section

noncomputable section

namespace New.Data

open AutomorphicForm

variable {P : Parameters} (D : Data P) (j : ℕ) {w : FinPlace D.E}

/-- The finite set of primes w of E dividing π = `D.piN`, the integer of E with π π̄ = N. -/
abbrev piNPlaces : Finset (FinPlace D.E) :=
  placesDividingLevelGenerator D.piN (left_ne_zero_of_mul (D.piN_mul_star.trans_ne (NeZero.natCast_ne _ _)))

end New.Data

end
