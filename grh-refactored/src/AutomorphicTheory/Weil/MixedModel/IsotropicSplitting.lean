module

public import Representations.UnitaryGroups.Adelic.HermitianIsometries.IsotropicSplitting
public import AutomorphicTheory.Weil.Construction.AdelicRepresentation
public import AutomorphicTheory.Weil.Construction.AdelicWeilAction

/-! # The mixed Schrödinger model for an isotropic splitting -/

open Analysis ClassField CyclotomicTower Existence MatrixAlgebra NumberFields UnitaryGroups Weil

@[expose] public section


open Exchange

noncomputable section

namespace Weil

open NumberField Matrix WeilData Exchange Fintype G Function

variable {E : Type*} [Field E] [CMType E] {n n₁ : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  [Fintype n₁] [DecidableEq n₁] {s₁ : n₁ → ℤˣ} {g : G E s} {V₁ : Space E n₁ s₁} {V : Space E n s}
  [WeilData E] {n₀ p q : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s₀ : n₀ → ℤˣ} {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ p) {a : Matrix p p (𝔸 E)}
  (c : Matrix n₀ p (𝔸 E)) (b : Matrix p p (𝔸 E))

end Weil
namespace UnitaryGroups.Space
open Weil
open NumberField Matrix WeilData Exchange Fintype G Function
variable {E : Type*} [Field E] [CMType E] {n n₁ : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  [Fintype n₁] [DecidableEq n₁] {s₁ : n₁ → ℤˣ} {g : G E s} {V₁ : Space E n₁ s₁} {V : Space E n s}
  [WeilData E] {n₀ p q : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s₀ : n₀ → ℤˣ} {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ p) {a : Matrix p p (𝔸 E)}
  (c : Matrix n₀ p (𝔸 E)) (b : Matrix p p (𝔸 E))
namespace Splitting

/-! ### The law of the mixed model -/

/-- The law of a mixed Schrödinger model, for maps `T x : 𝒮 V → 𝒮 V₀` with `x` in `𝔸^p`. Write
`y = l a + ι w + k b`, so `a = lCoord y`, `w = iCoord y`, `b = kCoord y`. Then
`T x (ϱ y f) = β (2 x + a) b • ϱ w (T (x + a) f)`, with `β` the bicharacter of
`adelicHeisenberg E 1`: the `l`-part translates `x`, the `k`-part multiplies by a character, and the
`V₀`-part acts on the values. Here `𝒮 V` is the space of the Schrödinger model of `V`, and `V.ϱ y`
is the operator on it of the adelic vector `y`. In the code `2 x + a` is written `x + (x + a)`. -/
abbrev IsMixedLaw (T : (p → 𝔸 E) → 𝒮 V →L[ℂ] 𝒮 V₀) : Prop :=
  ∀ (x : p → 𝔸 E) (y : n → 𝔸 E) (f : 𝒮 V),
    T x (V.ϱ y f) =
      -- `x + (x + a)` is the sum of the old and the new argument of `T`, where `a = D.lCoord *ᵥ y`
      (adelicHeisenberg E 1).β (x + (x + D.lCoord *ᵥ y)) (D.kCoord *ᵥ y) •
        V₀.ϱ (D.iCoord *ᵥ y) (T (x + D.lCoord *ᵥ y) f)

variable {D} in
/-- If the family `T` obeys the law of a mixed model, then translating by a vector `l c` along the
isotropic frame `l` of the splitting shifts the argument of `T` by `c`. -/
lemma IsMixedLaw.apply_rho_lAdelic_mulVec {T : (p → 𝔸 E) → 𝒮 V →L[ℂ] 𝒮 V₀} (hT : D.IsMixedLaw T)
    (x c : p → 𝔸 E) (f : 𝒮 V) : T x (V.ϱ (D.lAdelic *ᵥ c) f) = T (x + c) f := by
  -- The `k`- and `V₀`-coordinates of `l c` vanish and its `l`-coordinate is `c`.
  simp [hT x, mulVec_mulVec]

end Splitting
end UnitaryGroups.Space
namespace Weil
open NumberField Matrix WeilData Exchange Fintype G Function
variable {E : Type*} [Field E] [CMType E] {n n₁ : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  [Fintype n₁] [DecidableEq n₁] {s₁ : n₁ → ℤˣ} {g : G E s} {V₁ : Space E n₁ s₁} {V : Space E n s}
  [WeilData E] {n₀ p q : Type*} [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s₀ : n₀ → ℤˣ} {V₀ : Space E n₀ s₀} (D : V.Splitting V₀ p) {a : Matrix p p (𝔸 E)}
  (c : Matrix n₀ p (𝔸 E)) (b : Matrix p p (𝔸 E))

end Weil

end
