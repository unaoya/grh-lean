module

public import NumberTheory.NumberFields.General.NumberTheory.PadicComplexIntegerResidue
public import NumberTheory.NumberFields.General.Algebra.AdicCompletion

/-! # The ring of integers of the completed algebraic closure of the p-adic field -/

open MatrixAlgebra NumberFields

@[expose] public section

namespace PadicHodge

/-- The ring of integers `PadicComplexInt p` of `ℂ_p` (its elements of norm at most `1`) as a type, for
the prime `p` fixed by the class `ThePrime p`. -/
abbrev OC {p : ℕ} [ThePrime p] : Type := ↥(PadicComplexInt p)

variable {p : ℕ} [ThePrime p]

/-- `p` is not a unit in `O_C`, as `‖p‖ < 1`. -/
instance : Fact ¬IsUnit (p : OC) :=
  ⟨by simp [isUnit_iff_dvd_one, PadicComplexInt.dvd_iff_norm_le, norm_p_lt_one]⟩

end PadicHodge
