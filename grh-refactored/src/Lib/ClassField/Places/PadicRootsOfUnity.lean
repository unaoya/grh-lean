module

public import Lib.ClassField.Places.DecompositionCyclotomic
public import Lib.General.Algebra.FittingIdealsAndLengths
public import Lib.General.Algebra.AdicCompletion

/-! # Powers of p in modules and p-power roots of unity -/

@[expose] public section

noncomputable section

namespace New.Period

open Module Nat PadicInt LinearMap Function AddSubgroup

variable {p : ℕ} [ThePrime p] {T : Type} [AddCommGroup T] [Module ℤ_[p] T]

variable (T) in
/-- For a natural number m, the additive subgroup p^m T of T, the image of multiplication by p^m. -/
abbrev pPowMultiples (m : ℕ) : AddSubgroup T := (lsmul ℤ_[p] T (p ^ m)).range.toAddSubgroup

/-- The additive homomorphism from ℤ_p/p^m to the multiplicative group of Q̄_p, written additively,
that sends the class of a to ζ^a, where ζ is the primitive p^m-th root of unity chosen in
`New.rootPowHom`. -/
def zmodPowToUnits (m : ℕ) : QuotSpan (p ^ m : ℤ_[p]) →+ DiscreteUnits (PadicAlgCl p) :=
  (rootPowHom (PadicAlgCl p) (p ^ m)).val.comp
    (Ideal.Quotient.lift (Ideal.span {(p : ℤ_[p]) ^ m}) (toZModPow m)
      (by simp [← ker_toZModPow])).toAddMonoidHom

end New.Period

end
