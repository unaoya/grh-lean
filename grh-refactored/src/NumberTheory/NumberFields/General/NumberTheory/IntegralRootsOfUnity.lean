module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import NumberTheory.NumberFields.General.NumberTheory.PadicAlgebraicClosure

import Mathlib.Analysis.Normed.Ring.Finite

/-!
# Roots of unity in the integral p-adic algebraic closure

## Relation to the literature

Source: known. A finite-order element has norm one, and an injective monoid homomorphism
preserves primitive roots. The proofs use `IsOfFinOrder.norm_eq_one` and
`IsPrimitiveRoot.coe_submonoidClass_iff` in Mathlib.
-/

@[expose] public section

namespace NumberFields

variable {p : ℕ} [Fact p.Prime]

/-- An element of finite order in `ℚ̄_p` is integral since its norm is one. -/
lemma mem_intQpBar_of_isOfFinOrder {ζ : PadicAlgCl p} (hζ : IsOfFinOrder ζ) :
    ζ ∈ intQpBar p :=
  hζ.norm_eq_one.le

/-- A specified primitive root of nonzero order, read in the valuation ring. The former
`GoodTwists.Selmer.integralPrimitiveRoot` used this construction for orders `p ^ h`. -/
def integralPrimitiveRoot {n : ℕ} [NeZero n] (ζ : PadicAlgCl p) (hζ : IsPrimitiveRoot ζ n) :
    intQpBar p :=
  ⟨ζ, mem_intQpBar_of_isOfFinOrder (hζ.isOfFinOrder NeZero.out)⟩

/-- Reading the root in the valuation ring preserves its order. -/
lemma integralPrimitiveRoot_spec {n : ℕ} [NeZero n] {ζ : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ n) :
    IsPrimitiveRoot (integralPrimitiveRoot ζ hζ) n :=
  IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ

end NumberFields

end
