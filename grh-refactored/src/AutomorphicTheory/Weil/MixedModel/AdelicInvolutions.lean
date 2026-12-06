module

public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.ComponentsAndBlockSums
public import NumberTheory.CyclotomicTower.Weil.Construction.WeilData

/-! # Conjugation on semilocal adelic components -/

open Analysis ClassField CyclotomicTower Existence MatrixAlgebra NumberFields UnitaryGroups Weil

namespace Weil.Exchange
end Weil.Exchange

@[expose] public section


noncomputable section

namespace Weil.Exchange
open NumberFields.Exchange UnitaryGroups.Exchange

open NumberField

variable {E : Type} [Field E] [CMType E]

/-- The idele with archimedean component `a` and finite component `1`. -/
abbrev realIdele (a : (InfinitePlace E → ℂ)ˣ) : (𝔸 E)ˣ :=
  a.map (MonoidHom.inl (InfinitePlace E → ℂ) (𝔸f E))

end Weil.Exchange

end

namespace Weil

variable {ι : Type*}

@[simp]
lemma piUnits_val_apply_ne_zero (a : (ι → ℂ)ˣ) (x : ι) : a.val x ≠ 0 := (a.isUnit.apply x).ne_zero

end Weil

noncomputable section

namespace Weil.Exchange
open NumberFields.Exchange UnitaryGroups.Exchange

open AddSubgroup Matrix Circle RingHom NumberField WeilData G Gf Prod

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {S : Set (FinPlace E)}

/-- The endomorphism of the adelic unitary group that keeps the components on S ∪ S̄ and
replaces all others by 1. -/
def closurePart {E : Type} [Field E] [NumberField E] [IsCMField E] (S : Set (FinPlace E)) :
    G E s →* G E s :=
  MonoidHom.prodMap 1 (componentOn n S)

/-- The matrix of `closurePart S g` is that of `g` on S ∪ S̄ and the identity elsewhere. -/
@[simp]
lemma adeleMatrix_closurePart (g : G E s) :
    (closurePart (s := s) S g).adeleMatrix =
      idemAdele S.conjClosure • g.adeleMatrix + (1 - idemAdele S.conjClosure) • 1 := by
  -- compare entries at the infinite and at the finite places
  ext i k <;> by_cases h : i = k <;>
    simp [closurePart, componentOn, U.cutAt, cutGL, h]

@[simp]
lemma star_idemAdele_conjClosure : star (idemAdele S.conjClosure) = idemAdele S.conjClosure := by
  aesop

/-- The idele ȷκκ̄, with κ = `Weil.WeilData.scaleIdele`; its finite part is ȷαᾱ. -/
def invDifferentIdele (E : Type) [Field E] [CMType E] [WeilData E] : (𝔸 E)ˣ :=
  Units.map (toAdele (E := E)) (Units.mk0 (j : E) j_ne_zero) * scaleIdele E * star (scaleIdele E)

end Weil.Exchange

end
