module

public import AutomorphicTheory.AutomorphicForm.Levels.FirstFactorModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.ThetaLift.PairLifts.CharacterLiftNorm
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaLift.Chains.TameCharacterMeasures
public import AutomorphicTheory.ThetaLift.PairLifts.NormalizedPairLiftExpansion
public import AutomorphicTheory.AutomorphicForm.General.ClassCount
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ArchimedeanGeneratorNorm
public import AutomorphicTheory.Weil.DualPair.KernelLaws
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.PadicGeneratorNorm
public import AutomorphicTheory.ThetaLift.Kernels.SchurJetGauge

/-!
# The lift of a character: denominators, and one group ring element for all twists

Let `pair = (ν, z)` be a critical pair with `z ≥ 2`, let `ϑ` be a tame character with set of places
(modulus) `Q`, and let `ClassField.CriticalPair.normalizedPairLiftAtLevel` be the lift of `ν ϑ`, a normalised theta
lift from `U(1)` to `U(2 z)`. The number `AdmissibleData.CriticalPair.integralAlgebraicPart` is an integer
multiple of its normalised squared norm `ClassField.CriticalPair.algPartAtLevel`.

The block kernel `(lValueData H ϑ).kernelForm g` evaluates `LValueData.kernelValue` with scale
`1` and the descent pair's block datum. The point kernel `LValueData.scaledPointKernel` evaluates it
with the scaled point datum and scale `star (D.piMBar : ℂ) * P.jetScale D.towerExp`.
By `LValueData.smul_kernelForm_apply_scaled`, rescaling the block kernel by
`P.vacuumScale D.towerExp ^ card n` and the derivative scale to the power `pair.rowLengthSum`
gives the sum of the point kernels at `(g * twistResidueLift A, h)`, over the twist residues `A`.

* `LValueData.smul_pairLift_apply`: the lift as a finite sum of values of the kernel
  `LValueData.scaledPointKernel`.
* `ThetaLift.LValueData.weylGauge_smul_normalizedPointKernel_le_one`:
  `ClassField.CriticalPair.liftDenominator` times each kernel value is integral at primes prime to the norm
  of `Q`, in terms of the gauge `AutomorphicForm.weylGauge`.
* `ClassField.CriticalPair.liftDenominator_smul_normalizedPairLiftAtLevel_mem_integralForm`:
  multiplying the lift by its denominator gives an integral form away from `Q`.
* `ClassField.CriticalPair.norm_map_integralAlgebraicPartAtLevel_le_one`:
  the integral algebraic part has norm at most one at primes away from `Q`.
* `ClassField.CriticalPair.norm_sq_normalizedPairLiftAtLevel_eq_sum`: the squared norm of the lift
  as a sum of values of the tame character times pairings `LValueData.kernelPairing` that depend
  on `Q` only.
* `ClassField.TameChar.IsIntegralMeasure`: functions of `ϑ` given, on the tame characters with set
  `Q`, by one element of the group ring of `U(1)(𝔸)` that is integral away from `Q`.
* `LValueData.isIntegralMeasure_of_norm_sq_eq_kernelPairing_sum`: the kernel pairing sum
  defines an integral measure when the normalized point kernels satisfy the local gauge bounds.

Notions from other files:
* `AdmissibleData.TameChar`: a character of `U(1)(𝔸)` of weight 0 with tame part supported on a finite set
  `Q` of places of norm prime to `D.M * D.N`, `Q` disjoint from its conjugate.
* `AdmissibleData.CriticalPair`: a critical pair, that is, an integer `1 ≤ z ≤ t` and a character `ν` of
  `U(1)(𝔸)` of weight `-c`, with `z ≤ c(v) ≤ 4b` and tame part supported on the chosen places.
* `AdmissibleData.CriticalPair.HasLiftRank`: the index set `n` has `2 z` elements and `z ≥ 2`, for the
  pair `pair = (ν, z)`.

## Relation to the literature

This file proves, for this data, versions of known results: integral group-ring elements that
interpolate twisted values of Hecke L-functions (see `GoodTwists.Selmer.ClassSums`), which are
squared norms of theta lifts from U(1) (see `AutomorphicTheory.ThetaLift.SiegelWeil.RallisInner.SharpData`). Here only the
side of the squared norms is treated.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ThetaLift

open Exchange

open Exchange

noncomputable section

namespace ThetaLift.LValueData

open Fintype NumberField

variable {E n : Type} [Field E] [CMType E] [Fintype n]

/-- Each row of the lift contributes its length to the number of boxes. -/
private lemma boxes_columnCount (X : LValueData E n) :
    boxes X.descentPair.columnCount (card n) = ∑ τ, X.rowLength τ := by
  simp [boxes, DescentPair.columnCount, mixedWeight, X.one_lt_card, Pi.single_apply]

end ThetaLift.LValueData

namespace ClassField.CriticalPair

open Fintype NumberField

variable {E n : Type} [Field E] [CMType E] [Fintype n]
  {allowed : Set (FinPlace E)} {pointUpper : ℕ} {weightUpper : ℝ}

/-- The denominator calculated from the point kernel agrees with the critical pair's lift
denominator when the lift has the pair's rank and row lengths. -/
lemma pointKernelDenominator_eq_liftDenominator
    {p : CriticalPair E allowed pointUpper weightUpper} (H : p.HasLiftRank n)
    (X : LValueData E n) (h_row : ∀ τ, X.rowLength τ = p.negWeight τ - p.z) (M d : ℕ) :
    M ^ (2 * Core.numInfPlaces E * card (n × Unit)) *
      (M * d) ^ boxes X.descentPair.columnCount (card n) =
      p.liftDenominator M (Core.numInfPlaces E) d := by
  rw [X.boxes_columnCount]
  simp only [h_row, card_prod, card_unit, mul_one, H.1,
    CriticalPair.liftDenominator, CriticalPair.rowLengthSum]

end ClassField.CriticalPair

namespace ThetaLift.LValueData

open Fintype LevelPlaces NumberField

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-- Scaling the two point kernels to gauge at most one makes their Gram pairing integral
after clearing the orders of the target stabilizers. -/
private lemma mul_kernelPairing_mem_embValRing_of_weylGauge_le_one
    (X : LValueData E n)
    (K : Gf E Unit → Gf E n → WeylIndex n X.descentPair.columnCount → ℂ)
    (A denom : ℕ) (u v : X.toLevelPlaces.PairLiftIndex) {p : ℕ} [Fact p.Prime] (j : PadicPlace p)
    (h_stab : ∀ k : Gf E n, Nat.card (classAut stdRatPoints X.descentPair.levelGroup k) ∣ A)
    (h_gauge : ∀ g k,
      weylGauge (ι := ⟨j.ιₚ.comp (starRingEnd ℂ)⟩) X.descentPair.columnCount 0 k
          ((denom : ℂ) • K g k) ≤ 1 ∧
        weylGauge (ι := j) X.descentPair.columnCount 0 k ((denom : ℂ) • K g k) ≤ 1) :
    (A * denom ^ 2 : ℕ) * X.kernelPairing K u v ∈ embValRing (ι := j) := by
  have h_scaled : (A * denom ^ 2 : ℕ) * X.kernelPairing K u v =
      A • classSum stdRatPoints X.descentPair.levelGroup fun k : Gf E n ↦
        gramForm ((denom : ℂ) • K (X.toLevelPlaces.pairLiftPoint v) k)
          ((denom : ℂ) • K (X.toLevelPlaces.pairLiftPoint u) k) := by
    simp [kernelPairing, ← mul_classSum, sq, mul_assoc]
  rw [h_scaled]
  exact smul_classSum_mem _ h_stab fun k ↦ gramForm_mem_embValRing j
    (h_gauge (X.toLevelPlaces.pairLiftPoint v) k).1
    (h_gauge (X.toLevelPlaces.pairLiftPoint u) k).2

/-- The coefficient in the character sum, with the scalar denominator from the twist
norm and the kernel Gram pairing at the actual level. -/
def integralAlgebraicPartCoefficientAtLevel (X : LValueData E n)
    (K : Gf E Unit → Gf E n → WeylIndex n X.descentPair.columnCount → ℂ)
    (A denom : ℕ) (a b : X.toLevelPlaces.PairLiftIndex) : ℂ :=
  let q := ∏ i : X.TwistIndex, (X.twistPlace i).q
  (A * denom ^ 2 : ℕ) * X.kernelPairing K a b * (q ^ (card n - 1) : ℂ)⁻¹

/-- The character-sum coefficient is integral at primes away from the twist norm
if the scaled point kernels have gauge at most one and the target stabilizers are cleared. -/
private lemma integralAlgebraicPartCoefficientAtLevel_mem_integralAway (X : LValueData E n)
    (K : Gf E Unit → Gf E n → WeylIndex n X.descentPair.columnCount → ℂ)
    (A denom : ℕ) (a b : X.toLevelPlaces.PairLiftIndex)
    (h_stab : ∀ k : Gf E n, Nat.card (classAut stdRatPoints X.descentPair.levelGroup k) ∣ A)
    (h_gauge : ∀ (p : ℕ) [Fact p.Prime], p.Coprime (∏ i : X.TwistIndex, (X.twistPlace i).q) →
      ∀ (j : PadicPlace p) g k,
        weylGauge (ι := j) X.descentPair.columnCount 0 k ((denom : ℂ) • K g k) ≤ 1) :
    X.integralAlgebraicPartCoefficientAtLevel K A denom a b ∈
      Seesaw.integralAway (∏ i : X.TwistIndex, (X.twistPlace i).q) := by
  intro p _ hp j
  let q : ℕ := ∏ i : X.TwistIndex, (X.twistPlace i).q
  have hpq : p.Coprime q := hp
  have h_norm : ‖j ((q ^ (card n - 1) : ℂ)⁻¹)‖ ≤ 1 := by
    rw [map_inv₀, map_pow, map_natCast, norm_inv, norm_pow,
      hpq.norm_natCast_eq_one, one_pow, inv_one]
  have h_pairing := X.mul_kernelPairing_mem_embValRing_of_weylGauge_le_one K A denom a b
    ⟨j⟩ h_stab (fun g k ↦ ⟨h_gauge p hp _ g k, h_gauge p hp _ g k⟩)
  exact mul_mem h_pairing h_norm

/-- A squared norm expanded in point-kernel pairings gives an integral measure on tame characters
of fixed modulus after clearing the denominators of the point kernels and the stabilizer orders. -/
lemma isIntegralMeasure_of_norm_sq_eq_kernelPairing_sum
    (X : LValueData E n)
    (K : Gf E Unit → Gf E n → WeylIndex n X.descentPair.columnCount → ℂ)
    {M : ℕ} (ϑ : ClassField.TameChar E M) (A denom : ℕ)
    (normSq : ClassField.TameChar E M → ℂ)
    (h_q : (∏ i : X.TwistIndex, (X.twistPlace i).q) = ϑ.normQ)
    (h_stab : ∀ k : Gf E n, Nat.card (classAut stdRatPoints X.descentPair.levelGroup k) ∣ A)
    (h_gauge : ∀ (p : ℕ) [Fact p.Prime], p.Coprime ϑ.normQ →
      ∀ (j : PadicPlace p) g k,
        weylGauge (ι := j) X.descentPair.columnCount 0 k ((denom : ℂ) • K g k) ≤ 1)
    (h_expand : ∀ ϑ' : ClassField.TameChar E M, ϑ'.Q = ϑ.Q →
      normSq ϑ' = ∑ a : X.toLevelPlaces.PairLiftIndex, ∑ b : X.toLevelPlaces.PairLiftIndex,
        ϑ'.toAutChar.1 (G.det (s := 1)
          ((1, X.toLevelPlaces.pairLiftPoint b) / (1, X.toLevelPlaces.pairLiftPoint a))) *
          X.kernelPairing K a b) :
    ϑ.IsIntegralMeasure
      (fun ϑ' ↦ (A * denom ^ 2 : ℕ) * (normSq ϑ' / (ϑ'.normQ ^ (card n - 1) : ℂ))) := by
  let u (x : X.toLevelPlaces.PairLiftIndex × X.toLevelPlaces.PairLiftIndex) : unitary (𝔸 E) :=
    G.det (s := 1) ((1, X.toLevelPlaces.pairLiftPoint x.2) / (1, X.toLevelPlaces.pairLiftPoint x.1))
  have h_coeff (a b : X.toLevelPlaces.PairLiftIndex) :
      X.integralAlgebraicPartCoefficientAtLevel K A denom a b ∈ Seesaw.integralAway ϑ.normQ := by
    have h := X.integralAlgebraicPartCoefficientAtLevel_mem_integralAway K A denom a b h_stab
      (fun p _ hp ↦ h_gauge p (h_q ▸ hp))
    rwa [h_q] at h
  refine ⟨_, inferInstance, u, fun x ↦ X.integralAlgebraicPartCoefficientAtLevel K A denom x.1 x.2,
    fun x ↦ h_coeff x.1 x.2, ?_⟩
  intro ϑ' hQ
  have h_normQ : ϑ'.normQ = ϑ.normQ := by simp only [ClassField.TameChar.normQ, hQ]
  dsimp only
  rw [h_expand ϑ' hQ, h_normQ, ← Fintype.sum_prod_type', Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  dsimp only [u]
  rw [LValueData.integralAlgebraicPartCoefficientAtLevel, h_q]
  ring

end ThetaLift.LValueData

namespace ThetaLift

open Matrix Fintype ThetaLift.LValueData LevelPlaces Parameters Complex Circle Finset Exchange Rows NumberField

variable {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]

/-- `weylGauge (b • X.scaledPointKernel (P.vacuumScale s) (t * P.jetScale s) g h) ≤ 1`
when `b` clears the vacuum and jet denominators at a prime away from `q`. -/
lemma _root_.ThetaLift.LValueData.weylGauge_smul_normalizedPointKernel_le_one
    (X : LValueData (P.E s) n) {δ q b : ℕ} (hδ : δ ≠ 0)
    (hmod : ((q * δ : ℕ) : 𝓞 (P.E s)) ∈ (X.descentPair.levelModulus 1).ideal)
    (hden : δ ^ (2 * Core.numInfPlaces (P.E s) * card (n × Unit)) *
      (δ * P.d) ^ boxes X.descentPair.columnCount (card n) ∣ b)
    {p : ℕ} [Fact p.Prime] [j : PadicPlace p] (hp : p.Coprime q)
    {t : ℂ} (ht : ‖j.ιₚ t‖ ≤ 1) (g : Gf (P.E s) Unit) (h : Gf (P.E s) n) :
    weylGauge (ι := j) X.descentPair.columnCount 0 h
      ((b : ℂ) • X.scaledPointKernel (P.vacuumScale s) (t * P.jetScale s) g h) ≤ 1 := by
  let _ : NeZero δ := ⟨hδ⟩
  have h_std : (↑(δ ^ (2 * Core.numInfPlaces (P.E s) * card (n × Unit))) : ℂ) •
      (X.scaledPointDatum (P.vacuumScale s)).val ∈ standardData _ (δ : ℕ) := by
    simpa [LValueData.scaledPointDatum] using
      (smul_vacuumDatum_mem_standardData (Ψ := X.descentPair.identityBlockIndicator) hmod
        (by grind [DescentPair.identityBlockIndicator, one_mem, zero_mem]) hp)
  have h_raises : (b : ℂ) • X.scaledPointDatum (P.vacuumScale s) ∈
      (thetaKernel X.isLiftWeight (t * P.jetScale s) X.charW_hasWeight X.charV_hasWeight ⊤).raises 1 1 1 :=
    smul_mem_raises_of_dvd _ h_std ht hden
  simpa +contextual [weylGauge, weylRep, schur_eq_one, kernelValue] using!
    h_raises g h 1

/-- The integral point kernels sum to an integral lift when the source level has trivial
stabilizers. -/
private lemma denom_smul_pairLift_mem_integralForm
    (X : LValueData (P.E s) n) {δ q b : ℕ} (hδ : δ ≠ 0)
    (hmod : ((q * δ : ℕ) : 𝓞 (P.E s)) ∈ (X.descentPair.levelModulus 1).ideal)
    (hden : δ ^ (2 * Core.numInfPlaces (P.E s) * card (n × Unit)) *
      (δ * P.d) ^ boxes X.descentPair.columnCount (card n) ∣ b)
    (hsource : ∀ g : Gf (P.E s) Unit, classAut stdRatPoints X.chosenLevel g = ⊥)
    {p : ℕ} [Fact p.Prime] (j : PadicPlace p) (hp : p.Coprime q) {t : ℂ} (ht : ‖j.ιₚ t‖ ≤ 1) :
    let φ := (P.vacuumScale s ^ card n * (t * P.jetScale s) ^ boxes X.descentPair.columnCount (card n)) • X.pairLift
    (b : ℂ) • φ ∈ LevelForm.IntegralForm j := by
  let _ : PadicPlace p := j
  intro φ h
  have h_det : X.descentPair.detExp = 0 := funext fun τ ↦ by simp
  change weylGauge (ι := j) X.descentPair.columnCount X.descentPair.detExp h ((b : ℂ) • φ h) ≤ 1
  have h_sum : φ h = ∑ c : X.toLevelPlaces.PairLiftIndex,
      X.scaledPointKernel (P.vacuumScale s) (t * P.jetScale s) (X.toLevelPlaces.pairLiftPoint c) h :=
    X.smul_pairLift_apply (P.vacuumScale s) (t * P.jetScale s) hsource h
  rw [h_sum, smul_sum, h_det]
  exact weylGauge_sum_le h zero_le_one fun c _ ↦
    X.weylGauge_smul_normalizedPointKernel_le_one hδ hmod hden hp ht _ h

/-- Clearing kernel denominators and target stabilizers controls the algebraic part away from
the twist modulus, at a source level whose stabilizers are trivial. -/
private lemma _root_.ThetaLift.LValueData.integralAlgebraicPart_mem_integralAway_of_pairLift
    (X : LValueData (P.E s) n) (δ q A b : ℕ) (hδ : δ ≠ 0)
    (hmod : ((q * δ : ℕ) : 𝓞 (P.E s)) ∈ (X.descentPair.levelModulus 1).ideal)
    (hden : δ ^ (2 * Core.numInfPlaces (P.E s) * Fintype.card (n × Unit)) *
      (δ * P.d) ^ boxes X.descentPair.columnCount (Fintype.card n) ∣ b)
    (hsource : ∀ g : Gf (P.E s) Unit, classAut stdRatPoints X.chosenLevel g = ⊥)
    (hstab : ∀ g : Gf (P.E s) n,
      Nat.card (classAut stdRatPoints X.descentPair.levelGroup g) ∣ A)
    (t : ℂ) (ht : ∀ (p : ℕ) [Fact p.Prime], p.Coprime q →
      ∀ j : PadicPlace p, ‖j.ιₚ t‖ ≤ 1) :
    let φ := (P.vacuumScale s ^ Fintype.card n *
      (t * P.jetScale s) ^ boxes X.descentPair.columnCount (Fintype.card n)) • X.pairLift
    ((A * b ^ 2 : ℕ) : ℂ) * ((‖φ‖ ^ 2 : ℝ) : ℂ) / (q : ℂ) ^ (Fintype.card n - 1) ∈
      Seesaw.integralAway q := by
  intro φ p _ hp j
  have h_int (place : PadicPlace p) : (b : ℂ) • φ ∈ LevelForm.IntegralForm place :=
    denom_smul_pairLift_mem_integralForm X hδ hmod hden hsource place hp (ht p hp place)
  have h_inner : ‖j (A • inner ℂ ((b : ℂ) • φ) ((b : ℂ) • φ))‖ ≤ 1 :=
    LevelForm.norm_nsmul_inner_le_one ((b : ℂ) • φ) ((b : ℂ) • φ) ⟨j⟩ hstab
      (h_int ⟨j.comp (starRingEnd ℂ)⟩) (h_int ⟨j⟩)
  have h_value : ((A * b ^ 2 : ℕ) : ℂ) * ((‖φ‖ ^ 2 : ℝ) : ℂ) =
      A • inner ℂ ((b : ℂ) • φ) ((b : ℂ) • φ) := by
    simp [inner_self_eq_norm_sq_to_K, norm_smul, mul_pow, mul_assoc]
  rwa [h_value, map_div₀, map_pow, map_natCast, norm_div, norm_pow, hp.norm_natCast_eq_one, one_pow, div_one]

end ThetaLift


namespace ClassField.CriticalPair

open Fintype ThetaLift.LValueData Complex NumberField LevelPlaces

/-- The denominator-cleared algebraic part of a critical lift has norm at most one at a prime
coprime to the twist modulus when the source stabilizers are trivial and the target stabilizers
are cleared. -/
lemma norm_map_integralAlgebraicPartAtLevel_le_one
    {P : Parameters} {s levelModulus pointUpper : ℕ} {weightUpper : ℝ}
    {n : Type} [Fintype n] [DecidableEq n]
    {allowed : Set (FinPlace (P.E s))} {pair : CriticalPair (P.E s) allowed pointUpper weightUpper}
    (H : pair.HasLiftRank n) (ϑ : ClassField.TameChar (P.E s) levelModulus)
    (places : LevelPlaces (P.E s))
    (h_unram : ∀ w ∉ places.places, pair.tamePart w * ϑ.tamePart w = 1) (π : ℂ) (M A : ℕ)
    (hM : M ≠ 0) (h_mod : ((ϑ.normQ * M : ℕ) : 𝓞 (P.E s)) ∈ (places.levelModulus 1).ideal)
    (h_π : ∀ (p : ℕ) [Fact p.Prime], p.Coprime ϑ.normQ → ∀ j : PadicPlace p, ‖j.ιₚ (star π)‖ ≤ 1)
    {p : ℕ} [Fact p.Prime] (hp : p.Coprime ϑ.normQ) (ι : ℂ ≃+* PadicAlgCl p)
    (h_source : ∀ g : Gf (P.E s) Unit,
      classAut stdRatPoints (ClassField.CriticalPair.lValueData H ϑ places h_unram).chosenLevel g = ⊥)
    (h_stab : ∀ g : Gf (P.E s) n,
      Nat.card (classAut stdRatPoints
        (ClassField.CriticalPair.lValueData H ϑ places h_unram).descentPair.levelGroup g) ∣ A) :
    ‖ι (pair.integralAlgebraicPartAtLevel H ϑ places h_unram π M (Core.numInfPlaces (P.E s)) A)‖ ≤ 1 := by
  let X := ClassField.CriticalPair.lValueData H ϑ places h_unram
  have h_den := pointKernelDenominator_eq_liftDenominator H X (fun _ ↦ rfl) M P.d
  have h_boxes : boxes X.descentPair.columnCount (card n) = pair.rowLengthSum := by
    rw [X.boxes_columnCount]
  have h_integral := X.integralAlgebraicPart_mem_integralAway_of_pairLift M ϑ.normQ A
    (pair.liftDenominator M (Core.numInfPlaces (P.E s)) P.d) hM h_mod (dvd_of_eq h_den)
    h_source h_stab (star π) h_π
  have h_alg : pair.integralAlgebraicPartAtLevel H ϑ places h_unram π M (Core.numInfPlaces (P.E s)) A ∈
      Seesaw.integralAway ϑ.normQ := by
    simpa [ClassField.CriticalPair.integralAlgebraicPartAtLevel,
      ClassField.CriticalPair.algPartAtLevel_eq_norm_sq_div,
      ClassField.CriticalPair.normalizedPairLiftAtLevel_eq_scale_smul, h_boxes, mul_div_assoc] using h_integral
  calc
    _ = ‖complexToCp ι (pair.integralAlgebraicPartAtLevel H ϑ places h_unram π
      M (Core.numInfPlaces (P.E s)) A)‖ := (PadicComplex.norm_extends p _).symm
    _ ≤ 1 := h_alg p hp (complexToCp ι)

/-- Clearing the point-kernel denominator makes the normalized lift integral at a prime
coprime to the twist modulus when the source stabilizers are trivial. -/
lemma liftDenominator_smul_normalizedPairLiftAtLevel_mem_integralForm
    {P : Parameters} {s levelModulus pointUpper : ℕ} {weightUpper : ℝ}
    {n : Type} [Fintype n] [DecidableEq n]
    {allowed : Set (FinPlace (P.E s))} {pair : CriticalPair (P.E s) allowed pointUpper weightUpper}
    (H : pair.HasLiftRank n) (ϑ : ClassField.TameChar (P.E s) levelModulus)
    (places : LevelPlaces (P.E s))
    (h_unram : ∀ w ∉ places.places, pair.tamePart w * ϑ.tamePart w = 1) (π : ℂ) (M : ℕ)
    (hM : M ≠ 0) (h_mod : ((ϑ.normQ * M : ℕ) : 𝓞 (P.E s)) ∈ (places.levelModulus 1).ideal)
    {p : ℕ} [Fact p.Prime] (j : PadicPlace p) (hp : p.Coprime ϑ.normQ) (h_π : ‖j.ιₚ (star π)‖ ≤ 1)
    (h_source : ∀ g : Gf (P.E s) Unit,
      classAut stdRatPoints (ClassField.CriticalPair.lValueData H ϑ places h_unram).chosenLevel g = ⊥) :
    (pair.liftDenominator M (Core.numInfPlaces (P.E s)) P.d : ℂ) •
      pair.normalizedPairLiftAtLevel H ϑ places h_unram π ∈ LevelForm.IntegralForm j := by
  let X := ClassField.CriticalPair.lValueData H ϑ places h_unram
  have h_den := pointKernelDenominator_eq_liftDenominator H X (fun _ ↦ rfl) M P.d
  have h_boxes : boxes X.descentPair.columnCount (card n) = pair.rowLengthSum := by
    rw [X.boxes_columnCount]
  have h_int := ThetaLift.denom_smul_pairLift_mem_integralForm X hM h_mod (dvd_of_eq h_den) h_source j hp h_π
  simpa only [ClassField.CriticalPair.normalizedPairLiftAtLevel_eq_scale_smul, h_boxes] using h_int

end ClassField.CriticalPair

end
