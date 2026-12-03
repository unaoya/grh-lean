module

public import NumberTheory.NumberFields.ClassField.Places.DecompositionCyclotomic
public import NumberTheory.NumberFields.General.Algebra.FittingIdealsAndLengths
public import NumberTheory.NumberFields.General.Algebra.AdicCompletion
public import NumberTheory.NumberFields.General.NumberTheory.PadicAlgebraicClosure

/-! # Powers of p in modules and p-power roots of unity -/

open ClassField Existence MatrixAlgebra NumberFields

@[expose] public section

noncomputable section

namespace NumberFields

variable {p : ℕ} [ThePrime p]

/-- The p-adic cyclotomic character of the absolute Galois group of Q_p, obtained from its
action on the algebraic closure of Q_p. -/
abbrev cyclotomicGp : Gp p →* ℤ_[p]ˣ := cyclotomicChar (Γ := Gp p) (PadicAlgCl p) p

end NumberFields

namespace NumberFields.Period

open Module Nat PadicInt LinearMap Function AddSubgroup

variable {p : ℕ} [ThePrime p] {T : Type} [AddCommGroup T] [Module ℤ_[p] T]

variable (T) in
/-- For a natural number m, the additive subgroup p^m T of T, the image of multiplication by p^m. -/
abbrev pPowMultiples (m : ℕ) : AddSubgroup T := (lsmul ℤ_[p] T (p ^ m)).range.toAddSubgroup

/-- The additive homomorphism from ℤ_p/p^m to the multiplicative group of Q̄_p, written additively,
that sends the class of a to ζ^a, where ζ is the primitive p^m-th root of unity chosen in
`NumberFields.rootPowHom`. -/
def zmodPowToUnits (m : ℕ) : QuotSpan (p ^ m : ℤ_[p]) →+ DiscreteUnits (PadicAlgCl p) :=
  (rootPowHom (PadicAlgCl p) (p ^ m)).val.comp
    (Ideal.Quotient.lift (Ideal.span {(p : ℤ_[p]) ^ m}) (toZModPow m)
      (by simp [← ker_toZModPow])).toAddMonoidHom

section

variable [Free ℤ_[p] T] [Module.Finite ℤ_[p] T]

/-- If T is free of rank d over ℤ_p, the subgroup p^m T has index p^(md). -/
@[simp]
lemma index_pPowMultiples (m : ℕ) : (pPowMultiples T m).index = (p ^ m) ^ finrank ℤ_[p] T := by
  -- `T / p ^ m T` is the base change of `T` to `ℤ_[p] / p ^ m`, a ring with `p ^ m` elements.
  have h_card_quot : Nat.card (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ m}) = p ^ m := by
    rw [← ker_toZModPow,
      card_congr (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective _)).toEquiv]
    simp
  rw [index_eq_card]
  -- `erw` is needed because the quotient by `pPowMultiples T m` is `QuotSMulTop` only after
  -- unfolding.
  erw [pPowMultiples, range_eq_map, card_congr (QuotSMulTop.equivQuotTensor ..).toEquiv,
    card_congr ((finBasis ..).baseChange _).equivFun.toEquiv, card_pi]
  simp [h_card_quot]

end

variable {m : ℕ}

lemma nsmul_zmodPowToUnits (x : QuotSpan ((p : ℤ_[p]) ^ m)) : p ^ m • zmodPowToUnits m x = 0 := by
  rw [← map_nsmul, Selmer.nsmul_quot_eq_zero, map_zero]
  exact dvd_rfl

end NumberFields.Period

end
