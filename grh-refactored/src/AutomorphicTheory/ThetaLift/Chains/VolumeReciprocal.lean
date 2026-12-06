module

public import Foundations.LinearAlgebra.General.MatrixMinors.CompressionDeterminant
public import Foundations.LinearAlgebra.General.Groups.FiniteProductCancellation
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.HeckeValueNormRatios
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.HeckeReciprocals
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


open Exchange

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

/-- Form the Hecke factors from signed critical pairs and supplied main-pair reciprocals.
A lower index selects a pair and its evaluation point; the missing sign is read as `1`. -/
def LiftHeckeFactors.ofSignedCriticalPairs
    {E A : Type} [Field E] [CMType E] {S : Set (FinPlace E)}
    {pointUpper : ℕ} {weightUpper : ℝ}
    (pairs : Option ℤˣ → CriticalPair E S pointUpper weightUpper)
    (main : A → ℂ) (lower : Finset (Σ _ : Option ℤˣ, ℕ)) :
    LiftHeckeFactors E A (Σ _ : Option ℤˣ, ℕ) where
  exponent := ClassField.twistModulusNormExponent pairs
  main := main
  lower := lower
  pair b :=
    let p := (pairs b.1).lowerPoint b.2
    (p.character, p.z)
  sign b := b.1.getD 1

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

/-- For the trivial twist, an empty twist modulus and unit Hecke ratios give a unit chain factor. -/
lemma chainNormQRatioFactor_one_of_ratioProd_eq_one {E : Type} [Field E] [CMType E]
    (m t : ℕ) (e : ℤ) (M : Set (FinPlace E)) (χ : ℕ → AutChar E)
    (h_ratio : ∀ i ∈ Ioc 0 m, ∀ j ∈ Ioc i m,
      (χ j / χ i).lValueNormRatioProd 1 M ∅ t = 1) :
    chainNormQRatioFactor m t e 1 M ∅ χ = 1 := by
  have h_prod : ∏ i ∈ Ioc 0 m, ∏ j ∈ Ioc i m, (χ j / χ i).lValueNormRatioProd 1 M ∅ t = 1 :=
    prod_eq_one fun i hi ↦ prod_eq_one (h_ratio i hi)
  simpa [chainNormQRatioFactor] using h_prod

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

/-- When the modulus and inter-stage Hecke factor is one, the normalized chain reciprocal
is the product of the normalized reciprocals of its stages. -/
lemma normalizedChainVolumeReciprocal_eq_prod_of_factor_eq_one
    {E A B : Type} [Field E] [CMType E] [Fintype A] {m t : ℕ} {e : ℤ}
    {ϑ : AutChar E} {M : Set (FinPlace E)} {Q : Finset (FinPlace E)} {χ : ℕ → AutChar E}
    (h_factor : chainNormQRatioFactor m t e ϑ M Q χ = 1)
    (U : Type) [AddCommGroup U] [Module ℂ U] {X Y : ↥(Icc 1 m) → Type}
    [∀ j, NormedAddCommGroup (X j)] [∀ j, InnerProductSpace ℂ (X j)] [∀ j, Module.Finite ℂ (X j)]
    [∀ j, NormedAddCommGroup (Y j)] [∀ j, InnerProductSpace ℂ (Y j)] [∀ j, Module.Finite ℂ (Y j)]
    (lift : ∀ j, X j →ₗ[ℂ] Y j) (T : ∀ j, End ℂ (Y j)) (H : ↥(Icc 1 m) → LiftHeckeFactors E A B) :
    normalizedChainVolumeReciprocal U ϑ M Q χ t e lift T H =
      ∏ j ∈ (Icc 1 m).attach, normalizedLiftVolumeReciprocal (lift j) (T j) (ϑ ^ j.1) M Q (H j) := by
  simp only [normalizedChainVolumeReciprocal, h_factor, Complex.ofReal_one, inv_one, one_pow, one_mul]

/-- The logarithmic bound for an embedded chain reciprocal adds the stage bounds and the
inverse chain-factor bound multiplied by the source dimension. -/
lemma norm_map_normalizedChainVolumeReciprocal_le
    {E A B K F : Type} [Field E] [CMType E] [Fintype A] [NormedField K]
    [FunLike F ℂ K] [RingHomClass F ℂ K] (σ : F)
    (U : Type) [AddCommGroup U] [Module ℂ U] {m : ℕ} {X Y : ↥(Icc 1 m) → Type}
    [∀ j, NormedAddCommGroup (X j)] [∀ j, InnerProductSpace ℂ (X j)] [∀ j, Module.Finite ℂ (X j)]
    [∀ j, NormedAddCommGroup (Y j)] [∀ j, InnerProductSpace ℂ (Y j)] [∀ j, Module.Finite ℂ (Y j)]
    (ϑ : AutChar E) (M : Set (FinPlace E)) (Q : Finset (FinPlace E))
    (χ : ℕ → AutChar E) (t : ℕ) (e : ℤ)
    (lift : ∀ j, X j →ₗ[ℂ] Y j) (T : ∀ j, End ℂ (Y j)) (H : ↥(Icc 1 m) → LiftHeckeFactors E A B)
    {b : ℝ} {a : ↥(Icc 1 m) → ℝ}
    (h_factor : ‖σ ((chainNormQRatioFactor m t e ϑ M Q χ : ℝ) : ℂ)⁻¹‖ ≤ Real.exp b)
    (h_stage : ∀ j, ‖σ (normalizedLiftVolumeReciprocal (lift j) (T j) (ϑ ^ j.1) M Q (H j))‖ ≤ Real.exp (a j)) :
    ‖σ (normalizedChainVolumeReciprocal U ϑ M Q χ t e lift T H)‖ ≤
      Real.exp (finrank ℂ U * b + ∑ j, a j) := by
  simpa only [normalizedChainVolumeReciprocal, attach_eq_univ] using
    Finset.norm_map_inv_pow_mul_prod_le σ (Icc 1 m).attach
      (chainNormQRatioFactor m t e ϑ M Q χ : ℂ) (finrank ℂ U)
      (fun j ↦ normalizedLiftVolumeReciprocal (lift j) (T j) (ϑ ^ j.1) M Q (H j))
      h_factor (fun j _ ↦ h_stage j)

/-- The total logarithmic bound for the scalar in the chain determinant ratio, before raising
it to the target dimension. Each pair of stages has at most `t` ratio factors. -/
noncomputable def chainRatioScalarLogBound
    (lifts t : ℕ) (ratio : ℝ) : ℝ :=
  (lifts.choose 2 : ℝ) * (t * ratio)

/-- The archimedean logarithmic bound of a chain reciprocal from the per-dimension comparison
determinant bound and the bound for the Hecke reciprocal, both uniform over the stages. -/
noncomputable def chainReciprocalArchLogBound
    (lifts dim : ℕ) (comparisonLog heckeLog : ℝ) : ℝ :=
  lifts * (dim * (comparisonLog + heckeLog))

/-- The local logarithmic bound for the normalized reciprocal of a single lift.
The projection, the main-pair pairing, the inverse ratio and the weighted prime sum are given
as separate logarithmic bounds. -/
noncomputable def liftReciprocalLocalLogBound
    (dim rank degree lifts : ℕ) (projection pairing ratio primeSumLog : ℝ) : ℝ :=
  dim * (rank * projection +
    degree * (pairing + 2 * ratio + 2 * primeSumLog) + 10 * lifts * ratio)

/-- The local logarithmic bound of a chain reciprocal is the contribution of the pairwise ratio
factor plus the sum of a common bound over the stages. -/
noncomputable def chainReciprocalLocalLogBound
    (dim lifts t : ℕ) (ratio liftBound : ℝ) : ℝ :=
  dim * (lifts.choose 2 * (t * ratio)) + lifts * liftBound

/-- Sum the local reciprocal bounds using separate estimates for the sums of the four components.
The factor of two in the weighted prime sum is included in its bound. -/
lemma sum_chainReciprocalLocalLogBound_le
    {I : Type*} (s : Finset I) (dim rank degree lifts t : ℕ)
    (projection pairing ratio primeSumLog : I → ℝ) {P B R S : ℝ}
    (h_projection : ∑ i ∈ s, projection i ≤ P)
    (h_pairing : ∑ i ∈ s, pairing i ≤ B)
    (h_ratio : ∑ i ∈ s, ratio i ≤ R)
    (h_primeSum : 2 * ∑ i ∈ s, primeSumLog i ≤ S) :
    ∑ i ∈ s, chainReciprocalLocalLogBound dim lifts t (ratio i)
        (liftReciprocalLocalLogBound dim rank degree lifts (projection i) (pairing i) (ratio i) (primeSumLog i)) ≤
      dim * (lifts.choose 2 * (t * R)) + lifts * (dim * (rank * P + degree * (B + 2 * R + S) + 10 * lifts * R)) := by
  simp only [chainReciprocalLocalLogBound, liftReciprocalLocalLogBound, sum_add_distrib, ← mul_sum]
  gcongr

end ThetaLift
