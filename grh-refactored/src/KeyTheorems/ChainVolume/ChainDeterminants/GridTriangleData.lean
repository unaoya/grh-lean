module

public import KeyTheorems.ChainVolume.ChainDeterminants.FirstTriangleLift
public import KeyTheorems.ChainVolume.ChainDeterminants.TriangleLifts
public import AutomorphicTheory.Weil.DualPair.LevelModulus

/-!
# Forms, maps and weights of a grid triangle

A row is an interval with a fixed left endpoint. The horizontal point-datum lift adds
one block on the right. The first column carries the successive opposite-space isometries.

## Relation to the literature

Source: undetermined.
-/

@[expose] public section


open ThetaLift.Exchange


noncomputable section

namespace ThetaLift.Exchange

open AutomorphicForm ClassField DiscreteSeries Fintype Matrix MatrixAlgebra NumberField
  NumberFields SchurModule UnitaryGroups Weil WeilData

/-- The lower triangle uses the twist, and the upper triangle uses the trivial twist. -/
abbrev gridTriangleTwist {E : Type} [Field E] [CMType E] {level m : ℕ}
    (z : Bool) (ϑ : MFoldTwist E level m) : MFoldTwist E level m :=
  z.rec ϑ 1

/-- The chosen places and the effective twist places of the grid triangle. -/
abbrev gridTriangleLevelPlaces {E J : Type} [Field E] [CMType E] [Fintype J] {level m : ℕ}
    (z : Bool) (ϑ : MFoldTwist E level m) (v : J → FinPlace E)
    (h_apart : IsConjApart (Sum.elim v (Subtype.val : ↥((gridTriangleTwist z ϑ).Q) → FinPlace E))) :
    LevelPlaces E :=
  LevelPlaces.ofFamilyAndFinset v (gridTriangleTwist z ϑ).Q h_apart

/-- The grid modulus with the given depth at the chosen places. -/
abbrev gridTriangleModulus {E J : Type} [Field E] [CMType E] [Fintype J] {level m : ℕ}
    (z : Bool) (ϑ : MFoldTwist E level m) (v : J → FinPlace E)
    (h_apart : IsConjApart (Sum.elim v (Subtype.val : ↥((gridTriangleTwist z ϑ).Q) → FinPlace E)))
    (depth : ℕ) : Modulus E :=
  (gridTriangleLevelPlaces z ϑ v h_apart).levelModulus depth true

variable {E A : Type} [Field E] [CMType E] [WeilData E]
  [Fintype A] [DecidableEq A]
  {r k t halfGap : ℕ} (number : A ≃ Fin r) (z : Bool)
  (weight : InfinitePlace E → ℕ)

local notation "Index" => GridNodeIndex A t z 0
local notation "signs" => (fun i n ↦ gridSignsAt number k t i z 0 n)

/-- The doubled Harish-Chandra parameter at position `(i, n)` of the triangle. -/
abbrev gridTriangleParameter (i n : ℕ) (τ : InfinitePlace E) : Index n → ℤ :=
  gridParamAt number t i z 0 n (targetParameterAt k (weight τ) halfGap)
    (liftWeightAt (weight τ) halfGap)

local notation "param" => gridTriangleParameter (k := k) (t := t) (halfGap := halfGap) number z weight

/-- The automorphic forms with the prescribed type at infinity at a node. -/
abbrev GridTriangleForm (number : A ≃ Fin r) (z : Bool) (weight : InfinitePlace E → ℕ)
    (G : ∀ i n, Space E (GridNodeIndex A t z 0 n) (gridSignsAt number k t i z 0 n))
    (i n : ℕ) : Type :=
  (G i n).Form (FormKernel.ofHC
    (gridTriangleParameter (k := k) (t := t) (halfGap := halfGap) number z weight i n)
    (gridSignsAt number k t i z 0 n))

/-- The joint harmonic for adding the last block. -/
abbrev gridTriangleRightPolynomial (i n : ℕ) :
    MvPolynomial (InfinitePlace E × Index (n + 1) × Index n) ℂ :=
  jointHarmonic
    (fun τ ↦ gridWeightAt (!z) (card (Index n)) (liftWeightAt (weight τ) halfGap (n + i + 1)))
    (fun τ ↦ gridWeightAt (!z) (card (Index (n + 1))) (liftWeightAt (weight τ) halfGap (n + i + 1)))
    (param i n) (param i (n + 1)) (signs i n) (signs i (n + 1))

/-- The horizontal lift with point datum over the triangle modulus. -/
def gridTriangleLift {level : ℕ} (number : A ≃ Fin r) (z : Bool) (weight : InfinitePlace E → ℕ)
    (G : ∀ i n, Space E (GridNodeIndex A t z 0 n) (gridSignsAt number k t i z 0 n))
    (base levelChar : AutChar E) (ξ : TameChar E level)
    (M : Modulus E) (i n : ℕ) :
    GridTriangleForm (halfGap := halfGap) number z weight G i n →ₗ[ℂ] GridTriangleForm (halfGap := halfGap) number z weight G i (n + 1) :=
  modLift (G i n) (G i (n + 1))
    (fun (J : Type) [Fintype J] ↦ gridLiftChar base levelChar (2 * halfGap) ξ (!z) (n + i) (card J))
    (gridTriangleRightPolynomial (k := k) (t := t) (halfGap := halfGap) number z weight i n)
    (_root_.Exchange.pointDatum M.ResidueRing)
    (typeKernel (gridTriangleParameter (k := k) (t := t) (halfGap := halfGap) number z weight i n)
      (gridSignsAt number k t i z 0 n))
    (typeKernel (gridTriangleParameter (k := k) (t := t) (halfGap := halfGap) number z weight i (n + 1))
      (gridSignsAt number k t i z 0 (n + 1)))

/-- The triangle weight uses the order of the general linear group over the residue ring. -/
abbrev gridTriangleGLCard (M : Modulus E) (n : ℕ) : ℕ :=
  card (GL (Index n) M.ResidueRing)

/-- The finite general linear group contains its identity. -/
instance gridTriangleGLCard_neZero (M : Modulus E) (n : ℕ) :
    NeZero (gridTriangleGLCard (A := A) (t := t) (z := z) M n) :=
  ⟨Fintype.card_ne_zero⟩

/-- The forms at the initial node invariant under the corner level. -/
def gridTriangleBase (number : A ≃ Fin r) (z : Bool) (weight : InfinitePlace E → ℕ)
    (G : ∀ i n, Space E (GridNodeIndex A t z 0 n) (gridSignsAt number k t i z 0 n))
    (corner : Subgroup (Gf E (GridNodeIndex A t z 0 0))) :
    Submodule ℂ (GridTriangleForm (halfGap := halfGap) number z weight G 0 0) :=
  NumberFields.levelSpace (Space.formRep (G 0 0) (typeKernel (gridTriangleParameter (k := k) (t := t) (halfGap := halfGap) number z weight 0 0)
    (gridSignsAt number k t 0 z 0 0))) corner

/-- The opposite-space isometry between consecutive first-column nodes. -/
def gridTriangleRowStep (number : A ≃ Fin r) (z : Bool) (weight : InfinitePlace E → ℕ)
    (G : ∀ i n, Space E (GridNodeIndex A t z 0 n) (gridSignsAt number k t i z 0 n))
    (h_opposite : ∀ i, G (i + 1) 0 = (G i 0).neg) (i : ℕ) :
    GridTriangleForm (halfGap := halfGap) number z weight G i 0 ≃ₗᵢ[ℂ] GridTriangleForm (halfGap := halfGap) number z weight G (i + 1) 0 :=
  Eq.ndrec (motive := fun S : Space E (GridNodeIndex A t z 0 0)
    (gridSignsAt number k t (i + 1) z 0 0) ↦
      GridTriangleForm (halfGap := halfGap) number z weight G i 0 ≃ₗᵢ[ℂ]
        S.Form (FormKernel.ofHC
          (gridTriangleParameter (k := k) (t := t) (halfGap := halfGap) number z weight (i + 1) 0)
          (gridSignsAt number k t (i + 1) z 0 0)))
    (ThetaLift.formNegEquiv (G i 0) (gridTriangleParameter (k := k) (t := t) (halfGap := halfGap) number z weight i 0))
    (h_opposite i).symm

/-- Transport from the initial node to the first column of row `i`. -/
abbrev gridTriangleRowIsometry (number : A ≃ Fin r) (z : Bool) (weight : InfinitePlace E → ℕ)
    (G : ∀ i n, Space E (GridNodeIndex A t z 0 n) (gridSignsAt number k t i z 0 n))
    (h_opposite : ∀ i, G (i + 1) 0 = (G i 0).neg) (i : ℕ) :
    GridTriangleForm (halfGap := halfGap) number z weight G 0 0 ≃ₗᵢ[ℂ] GridTriangleForm (halfGap := halfGap) number z weight G i 0 :=
  LinearIsometryEquiv.alongNat (gridTriangleRowStep (k := k) (t := t) (halfGap := halfGap) number z weight G h_opposite) i

/-- Embed the initial level space in the first column of row `i`. -/
abbrev gridTriangleEmbed (number : A ≃ Fin r) (z : Bool) (weight : InfinitePlace E → ℕ)
    (G : ∀ i n, Space E (GridNodeIndex A t z 0 n) (gridSignsAt number k t i z 0 n))
    (h_opposite : ∀ i, G (i + 1) 0 = (G i 0).neg)
    (corner : Subgroup (Gf E (GridNodeIndex A t z 0 0))) (i : ℕ) :
    gridTriangleBase (k := k) (t := t) (halfGap := halfGap) number z weight G corner →ₗᵢ[ℂ] GridTriangleForm (halfGap := halfGap) number z weight G i 0 :=
  (gridTriangleRowIsometry (k := k) (t := t) (halfGap := halfGap) number z weight G h_opposite i).toLinearIsometry.comp
    (gridTriangleBase (k := k) (t := t) (halfGap := halfGap) number z weight G corner).subtypeₗᵢ

end ThetaLift.Exchange
