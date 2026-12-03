module

public import Foundations.LinearAlgebra.General.MatrixMinors.CompressionDeterminant
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.HeckeValueNormRatios
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Normalized reciprocal of a lift volume

The determinant of the comparison operator compressed to the image of a lift is
multiplied by a power of the reciprocal of the Hecke value ratio. Multiplying
back by the Gram determinant of the lift cancels the Hecke factor.

## Relation to the literature

Source: undetermined. The normalization uses the determinant identity for an
orthogonal compression and the reciprocal of the factor comparing the pairings.
-/

open ClassField NumberFields

@[expose] public section

namespace ThetaLift

open Finset LinearMap Module MatrixAlgebra

/-- The Hecke inputs for one lift. The main factors come from the test
values, and each remaining factor has a character, point, and twist sign. -/
structure LiftHeckeFactors (E A B : Type) [Field E] [CMType E] where
  /-- The power of the norm of the twist modulus. -/
  exponent : ℕ
  /-- The supplied normalized reciprocals at the main evaluation points. -/
  main : A → ℂ
  /-- The indices of the remaining evaluation points. -/
  lower : Finset B
  /-- The critical character and evaluation point for each remaining factor. -/
  pair : B → AutChar E × ℕ
  /-- The sign of the twist in each remaining factor. -/
  sign : B → ℤˣ

section SingleLift

variable {U V : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]

/-- Normalize the determinant of the comparison operator compressed to the
lift by the Hecke reciprocal. The main-pair reciprocals are supplied by the
test values, and the other ratios use their critical characters, evaluation
points, and twist signs. -/
noncomputable def normalizedLiftVolumeReciprocal {E A B : Type} [Field E] [CMType E]
    [Fintype A] (u : U →ₗ[ℂ] V) (T : End ℂ V) (ϑ : AutChar E)
    (M : Set (FinPlace E)) (Q : Finset (FinPlace E)) (H : LiftHeckeFactors E A B) : ℂ :=
  let heckeReciprocal :=
    (((∏ w ∈ Q, w.q : ℕ) : ℂ) ^ H.exponent)⁻¹ *
      ((∏ a, H.main a) * ∏ b ∈ H.lower,
        (((H.pair b).1.lValueNormRatio (ϑ ^ (H.sign b : ℤ)) M Q (H.pair b).2 : ℝ) : ℂ)⁻¹) ^ 2
  (compressToRange u T).det * heckeReciprocal ^ finrank ℂ U

end SingleLift

/-- The modulus power and the Hecke norm ratios between every pair of lift
characters in the chain. The ratio for stages `i < j` uses the twist to
the power `j - i`. -/
noncomputable def chainNormQRatioFactor {E : Type} [Field E] [CMType E]
    (m t : ℕ) (e : ℤ) (ϑ : AutChar E) (M : Set (FinPlace E)) (Q : Finset (FinPlace E))
    (χ : ℕ → AutChar E) : ℝ :=
  ((∏ w ∈ Q, w.q : ℕ) : ℝ) ^ (e / 2 : ℝ) *
    ∏ i ∈ Ioc 0 m, ∏ j ∈ Ioc i m,
      (χ j / χ i).lValueNormRatioProd (ϑ ^ (j - i)) M Q t

/-- The normalized reciprocal volume of the chain. Multiply the normalized
volumes of each stage at its twist and divide by the modulus and inter-stage
Hecke ratio factor to the dimension of the chain's source. -/
noncomputable def normalizedChainVolumeReciprocal {E A B : Type} [Field E] [CMType E]
    [Fintype A] (U : Type) [AddCommGroup U] [Module ℂ U]
    {m : ℕ} {X Y : ↥(Icc 1 m) → Type}
    [∀ j, NormedAddCommGroup (X j)] [∀ j, InnerProductSpace ℂ (X j)] [∀ j, Module.Finite ℂ (X j)]
    [∀ j, NormedAddCommGroup (Y j)] [∀ j, InnerProductSpace ℂ (Y j)] [∀ j, Module.Finite ℂ (Y j)]
    (ϑ : AutChar E) (M : Set (FinPlace E)) (Q : Finset (FinPlace E))
    (χ : ℕ → AutChar E) (t : ℕ) (e : ℤ) (lift : ∀ j, X j →ₗ[ℂ] Y j)
    (T : ∀ j, End ℂ (Y j)) (H : ↥(Icc 1 m) → LiftHeckeFactors E A B) : ℂ :=
  ((chainNormQRatioFactor m t e ϑ M Q χ : ℝ) : ℂ)⁻¹ ^ finrank ℂ U *
    ∏ j ∈ (Icc 1 m).attach, normalizedLiftVolumeReciprocal (lift j) (T j) (ϑ ^ j.1) M Q (H j)

end ThetaLift
