module

public import GaloisRepresentations.Existence.General.Algebra.ValuationSubringCoercion
public import NumberTheory.NumberFields.General.NumberTheory.PadicAlgebraicClosure

/-!
# Valuations and Galois isometries on the p-adic algebraic closure

Relate the integral valuation to the norm and show that the p-adic Galois group acts by
isometries.
-/

open Existence MatrixAlgebra NumberFields

@[expose] public section

namespace NumberFields

variable {p : ℕ} [Fact p.Prime]

open Valued

/-- The valuation of the valuation ring `intQpBar p` of `ℚ̄_p` orders elements as the norm does. -/
lemma Selmer.valuation_intQpBar_le_iff (x y : PadicAlgCl p) :
    (intQpBar p).valuation x ≤ (intQpBar p).valuation y ↔ ‖x‖ ≤ ‖y‖ :=
  v.isEquiv_valuation_valuationSubring.symm x y

@[simp]
lemma Selmer.valuation_intQpBar_lt_one_iff {z : PadicAlgCl p} : intQpBar p z < 1 ↔ ‖z‖ < 1 := by
  simpa using (valuation_intQpBar_le_iff 1 z).not

instance : IsIsometricSMul (Gp p) (PadicAlgCl p) where
  isometry_smul g :=
    AddMonoidHomClass.isometry_of_norm g fun x ↦ (spectralNorm_eq_of_equiv g x).symm

end NumberFields
