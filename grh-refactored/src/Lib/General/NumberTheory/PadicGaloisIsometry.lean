module

public import Lib.General.NumberTheory.PadicAlgebraicClosure

/-! # The p-adic valuation and the isometric Galois action on the algebraic closure -/

@[expose] public section

namespace New

variable {p : ℕ} [Fact p.Prime]

open Valued

/-- The valuation of the valuation ring `intQpBar p` of `ℚ̄_p` orders elements as the norm does. -/
lemma Selmer.valuation_intQpBar_le_iff (x y : PadicAlgCl p) :
    (intQpBar p).valuation x ≤ (intQpBar p).valuation y ↔ ‖x‖ ≤ ‖y‖ :=
  v.isEquiv_valuation_valuationSubring.symm x y

instance : IsIsometricSMul (Gp p) (PadicAlgCl p) where
  isometry_smul g :=
    AddMonoidHomClass.isometry_of_norm g fun x ↦ (spectralNorm_eq_of_equiv g x).symm

end New
