module

public import NumberTheory.NumberFields.ClassField.GaloisActions.GaloisDefs
public import NumberTheory.NumberFields.General.NumberTheory.PadicAlgebraicClosure
public import NumberTheory.NumberFields.General.Algebra.AdicCompletion

/-! # Weil pairs for the absolute Galois group of a p-adic field -/

open Existence MatrixAlgebra NumberFields

@[expose] public section

namespace NumberFields.Period

variable {p : ℕ} [ThePrime p]

/-- `(s, m)` is a Weil pair: `s` in `Gp p` acts on the residue field of the valuation ring of Q̄_p
as `x ↦ x ^ (1 / p ^ m)`, that is, `s⁻¹` is a Frobenius element for `p ^ m`; `m = 0` means
inertia. -/
def IsWeilPair (s : Gp p) (m : ℕ) : Prop := IsFrob (intQpBar p) (p ^ m) s⁻¹

end NumberFields.Period
