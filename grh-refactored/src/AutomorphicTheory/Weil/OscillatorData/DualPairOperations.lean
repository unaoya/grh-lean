module

public import AutomorphicTheory.Weil.Fock.Basic

/-!
# Operations on the Fock dual pair

This module gives the standard dual pair, exchanges the rows and columns, and records the variable
signs, vacuum weight and termwise harmonicity condition.
-/

open Analysis MatrixAlgebra NumberFields Weil

@[expose] public section


noncomputable section

namespace Weil

open Finset MvPolynomial

variable {R C ι : Type}

/-- The dual pair data with sign `σ = 1`, integers `γ` and `γ' + card R`, and variables indexed by
`R × C` itself. Then `E a b` acts on the rows by `∑ c, raiseOp (a, c) * lowerOp (b, c) + γ δ_ab` and
on the columns by `-∑ r, raiseOp (r, b) * lowerOp (r, a) + γ' δ_ab`. -/
abbrev FockDualPair.std [Fintype R]
    (ε : R → ℤˣ) (ε' : C → ℤˣ) (γ γ' : ℤ) : FockDualPair ε ε' (R × C) where
  globalSign := 1
  rowShift := γ
  columnShift := γ' + Fintype.card R
  varEquiv := Equiv.refl (R × C)

namespace FockDualPair

variable {ε : R → ℤˣ} {ε' : C → ℤˣ} (T : FockDualPair ε ε' ι)

/-- The data with rows and columns exchanged: the sign `-σ`, the integers `γ'` and `γ` in this
order, and the variable of `(c, r)` named as that of `(r, c)`. -/
abbrev swap : FockDualPair ε' ε ι where
  globalSign := -T.globalSign
  rowShift := T.columnShift
  columnShift := T.rowShift
  varEquiv := (Equiv.prodComm C R).trans T.varEquiv

/-- The sign `σ * ε r * ε' c` of the variable in row `r` and column `c`. -/
abbrev varSign : R × C → ℤˣ := pairSign T.globalSign ε ε'

variable [Fintype C]

/-- The weight of the vacuum (the constant polynomial `1`) at a row of sign `s` for the action
`Weil.FockDualPair.oscRows`: `γ` minus the number of columns `c` with `σ * s * ε' c ≠ 1`. Each such
column contributes `-∂ (X * 1) = -1` to `E r r 1`. -/
def vacuumWeight (s : ℤˣ) : ℤ := T.rowShift - #{c : C | T.globalSign * s * ε' c ≠ 1}

/-- `∂_{a c} ∂_{b c} Φ = 0` whenever `ε a ≠ ε b`. This says that no monomial of `Φ` contains two
variables of one column `c` from rows of opposite signs. -/
def IsTermwiseHarmonic (Φ : MvPolynomial ι ℂ) : Prop :=
  ∀ (a b : R) (c : C), ε a ≠ ε b → pderiv (T.varEquiv (a, c)) (pderiv (T.varEquiv (b, c)) Φ) = 0

end FockDualPair

end Weil
