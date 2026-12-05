module

public import New.AutomorphicForm.Levels.FirstFactorModulus
public import New.NumberTheory.Twists.TrivialTwist
public import New.ThetaLift.PairLifts.CharacterLiftNorm
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaLift.Chains.TameCharacterMeasures
public import New.ThetaLift.PairLifts.NormalizedPairLiftExpansion
public import New.NumberTheory.Levels.LevelM.PadicGeneratorNorm
public import AutomorphicTheory.ThetaLift.Kernels.SchurJetGauge

/-!
# The lift of a character: denominators, and one group ring element for all twists

Let `pair = (ν, z)` be a critical pair with `z ≥ 2`, let `ϑ` be a tame character with set of places
(modulus) `Q`, and let `New.Data.CriticalPair.normalizedPairLift` be the lift of `ν ϑ`, a normalised theta
lift from `U(1)` to `U(2 z)`. The number `New.Data.CriticalPair.integralAlgebraicPart` is an integer
multiple of its normalised squared norm `New.Data.CriticalPair.algPart`.

The block kernel `(lValueData H ϑ).kernelForm g` evaluates `LValueData.kernelValue` with scale
`1` and the descent pair's block datum. The point kernel `LValueData.scaledPointKernel` evaluates it
with the scaled point datum and scale `star (D.piMBar : ℂ) * P.jetScale D.towerExp`.
By `LValueData.smul_kernelForm_apply_scaled`, rescaling the block kernel by
`P.vacuumScale D.towerExp ^ card n` and the derivative scale to the power `pair.rowLengthSum`
gives the sum of the point kernels at `(g * twistResidueLift A, h)`, over the twist residues `A`.

* `LValueData.smul_pairLift_apply`: the lift as a finite sum of values of the kernel
  `LValueData.scaledPointKernel`.
* `ThetaLift.LValueData.weylGauge_smul_normalizedPointKernel_le_one`:
  `New.Data.CriticalPair.denomBound` times each kernel value is integral at primes prime to the norm
  of `Q`, in terms of the gauge `AutomorphicForm.weylGauge`.
* `New.Data.CriticalPair.denomBound_smul_normalizedPairLift_mem_integralForm`,
  `ThetaLift.LValueData.integralAlgebraicPart_mem_integralAway_of_pairLift`: so
  `New.Data.CriticalPair.denomBound` times the lift is an integral form away from `Q`, and
  `New.Data.CriticalPair.integralAlgebraicPart` is an integral number away from `Q`.
* `ClassField.CriticalPair.norm_sq_normalizedPairLiftAtLevel_eq_sum`: the squared norm of the lift
  as a sum of values of the tame character times pairings `LValueData.kernelPairing` that depend
  on `Q` only.
* `ClassField.TameChar.IsIntegralMeasure`: functions of `ϑ` given, on the tame characters with set
  `Q`, by one element of the group ring of `U(1)(𝔸)` that is integral away from `Q`.
* `New.Data.CriticalPair.isIntegralMeasure_integralAlgebraicPart`: the multiple
  `New.Data.CriticalPair.integralAlgebraicPart` is such a function.

Notions from other files:
* `New.Data.TameChar`: a character of `U(1)(𝔸)` of weight 0 with tame part supported on a finite set
  `Q` of places of norm prime to `D.M * D.N`, `Q` disjoint from its conjugate.
* `New.Data.CriticalPair`: a critical pair, that is, an integer `1 ≤ z ≤ t` and a character `ν` of
  `U(1)(𝔸)` of weight `-c`, with `z ≤ c(v) ≤ 4b` and tame part supported on the chosen places.
* `New.Data.CriticalPair.HasLiftRank`: the index set `n` has `2 z` elements and `z ≥ 2`, for the
  pair `pair = (ν, z)`.

## Relation to the literature

This file proves, for this data, versions of known results: integral group-ring elements that
interpolate twisted values of Hecke L-functions (see `New.GoodTwists.Selmer.ClassSums`), which are
squared norms of theta lifts from U(1) (see `AutomorphicTheory.ThetaLift.SiegelWeil.RallisInner.SharpData`). Here only the
side of the squared norms is treated.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

noncomputable section

namespace ThetaLift.LValueData

open Fintype NumberField

variable {E n : Type} [Field E] [CMType E] [Fintype n]

/-- Each row of the lift contributes its length to the number of boxes. The former name
`boxes_lValueData` wrote the count as the row-length sum of the standard critical pair. -/
lemma boxes_columnCount (X : LValueData E n) :
    boxes X.descentPair.columnCount (card n) = ∑ τ, X.rowLength τ := by
  simp [boxes, DescentPair.columnCount, mixedWeight, X.one_lt_card, Pi.single_apply]

end ThetaLift.LValueData

namespace ClassField.CriticalPair

open Fintype NumberField

variable {E n : Type} [Field E] [CMType E] [Fintype n]
  {allowed : Set (FinPlace E)} {pointUpper : ℕ} {weightUpper : ℝ}

/-- The denominator calculated from the point kernel agrees with the critical pair's lift
denominator when the lift has the pair's rank and row lengths. The former name
`pointKernelDenominator_dvd` used the resulting divisibility for the standard level. -/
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
after clearing the orders of the target stabilizers. The former name
`mul_kernelPairing_mem_embValRing` referred to the standard lift. -/
lemma mul_kernelPairing_mem_embValRing_of_weylGauge_le_one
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
norm and the kernel Gram pairing at the actual level. The former name
`integralAlgebraicPartCoefficient` specified the standard descent pair. -/
def integralAlgebraicPartCoefficientAtLevel (X : LValueData E n)
    (K : Gf E Unit → Gf E n → WeylIndex n X.descentPair.columnCount → ℂ)
    (A denom : ℕ) (a b : X.toLevelPlaces.PairLiftIndex) : ℂ :=
  let q := ∏ i : X.TwistIndex, (X.twistPlace i).q
  (A * denom ^ 2 : ℕ) * X.kernelPairing K a b * (q ^ (card n - 1) : ℂ)⁻¹

/-- The character-sum coefficient is integral at primes away from the twist norm
if the scaled point kernels have gauge at most one and the target stabilizers are cleared. -/
lemma integralAlgebraicPartCoefficientAtLevel_mem_integralAway (X : LValueData E n)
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

namespace New

open Matrix Fintype ThetaLift.LValueData LevelPlaces Parameters Complex Circle Finset Exchange Rows NumberField

variable {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]

/-- The normalized vacuum with the identity block condition at the level of the lift. -/
noncomputable def _root_.ThetaLift.LValueData.normalizedPointDatum (X : LValueData (P.E s) n) :
    ((stdSpace (P.E s) Unit).hom (stdSpace (P.E s) n)).finitePart :=
  X.scaledPointDatum (P.vacuumScale s)

/-- Rescaling derivatives and the vacuum in the block kernel gives the sum over twist residues. -/
lemma _root_.ThetaLift.LValueData.smul_kernelForm_apply (X : LValueData (P.E s) n) (c : ℂ)
    (g : Gf (P.E s) Unit) (h : Gf (P.E s) n) :
    (P.vacuumScale s ^ card n * c ^ boxes X.descentPair.columnCount (card n)) • X.kernelForm g h =
      ∑ A : TwistGL X.toLevelPlaces Unit,
        X.kernelValue c X.normalizedPointDatum (g * X.toLevelPlaces.twistResidueLift A) h := by
  exact X.smul_kernelForm_apply_scaled (P.vacuumScale s) c g h

/-- The specified denominator clears the gauge of the normalized point kernel. -/
lemma _root_.ThetaLift.LValueData.weylGauge_smul_normalizedPointKernel_le_one
    (X : LValueData (P.E s) n) {δ q b : ℕ} (hδ : δ ≠ 0)
    (hmod : ((q * δ : ℕ) : 𝓞 (P.E s)) ∈ (X.descentPair.levelModulus 1).ideal)
    (hden : δ ^ (2 * Core.numInfPlaces (P.E s) * card (n × Unit)) *
      (δ * P.d) ^ boxes X.descentPair.columnCount (card n) ∣ b)
    {p : ℕ} [Fact p.Prime] [j : PadicPlace p] (hp : p.Coprime q)
    {t : ℂ} (ht : ‖j.ιₚ t‖ ≤ 1) (g : Gf (P.E s) Unit) (h : Gf (P.E s) n) :
    weylGauge (ι := j) X.descentPair.columnCount 0 h
      ((b : ℂ) • X.kernelValue (t * P.jetScale s) X.normalizedPointDatum g h) ≤ 1 := by
  let _ : NeZero δ := ⟨hδ⟩
  have h_std : (↑(δ ^ (2 * Core.numInfPlaces (P.E s) * card (n × Unit))) : ℂ) •
      (X.normalizedPointDatum).val ∈ standardData _ (δ : ℕ) := by
    simpa [LValueData.normalizedPointDatum, LValueData.scaledPointDatum] using
      (smul_vacuumDatum_mem_standardData (Ψ := X.descentPair.identityBlockIndicator) hmod
        (by grind [DescentPair.identityBlockIndicator, one_mem, zero_mem]) hp)
  have h_raises : (b : ℂ) • X.normalizedPointDatum ∈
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
  have lift_eq : X.pairLift = ∑ c : StdClasses X.chosenLevel, X.kernelForm c.out := by
    change classSum stdRatPoints X.chosenLevel X.kernelForm = _
    rw [classSum, ← finsum_eq_sum_of_fintype]
    exact finsum_congr fun c ↦ by simp [hsource]
  have h_det : X.descentPair.detExp = 0 := funext fun τ ↦ by simp
  change weylGauge (ι := j) X.descentPair.columnCount X.descentPair.detExp h ((b : ℂ) • φ h) ≤ 1
  have h_sum : φ h = ∑ c : StdClasses X.chosenLevel × TwistGL X.toLevelPlaces Unit,
      X.kernelValue (t * P.jetScale s) X.normalizedPointDatum
        (c.1.out * X.toLevelPlaces.twistResidueLift c.2) h := by
    rw [sum_prod_type]
    simp only [φ, lift_eq, smul_sum, apply_eq_evalForm, map_smul, map_sum, ← X.smul_kernelForm_apply]
  rw [h_sum, smul_sum, h_det]
  exact weylGauge_sum_le h zero_le_one fun c _ ↦
    X.weylGauge_smul_normalizedPointKernel_le_one hδ hmod hden hp ht _ h

/-- Clearing kernel denominators and target stabilizers controls the algebraic part away from
the twist modulus, at a source level whose stabilizers are trivial. The former name
`New.Data.CriticalPair.integralAlgebraicPart_mem_integralAway` applied this to the standard lift. -/
lemma _root_.ThetaLift.LValueData.integralAlgebraicPart_mem_integralAway_of_pairLift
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

end New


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
  have h_int := New.denom_smul_pairLift_mem_integralForm X hM h_mod (dvd_of_eq h_den) h_source j hp h_π
  simpa only [ClassField.CriticalPair.normalizedPairLiftAtLevel_eq_scale_smul, h_boxes] using h_int

end ClassField.CriticalPair


/-! ## Standard data -/

namespace New.Data

open Matrix Fintype ThetaLift.LValueData LevelPlaces Parameters Complex Circle Finset Exchange Rows

variable {P : Parameters} {D : Data P}
  {pair : ClassField.CriticalPair D.E {w | D.IsChosen w} D.t (4 * D.b)}
  {n : Type} [Fintype n] [DecidableEq n] (H : ClassField.CriticalPair.HasLiftRank pair n)
  (ϑ : ClassField.TameChar D.E (D.M * D.N))

namespace CriticalPair

/-- Let `pair = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
let `ϑ` be a tame character, `p` a prime that does not divide the norm of the modulus of `ϑ`, and
`j` an embedding of `ℂ` into `ℂ_[p]`. Then the theta lift `normalizedPairLift H ϑ` of `ν ϑ` to `U(n)`,
times the natural number `pair.denomBound`, is a form integral at `j`. -/
lemma denomBound_smul_normalizedPairLift_mem_integralForm
    (H : ClassField.CriticalPair.HasLiftRank pair n) (ϑ : ClassField.TameChar D.E (D.M * D.N)) {p : ℕ}
    [Fact p.Prime] (j : PadicPlace p) (hp : p.Coprime ϑ.normQ) :
    (denomBound (D := D) pair : ℂ) • normalizedPairLift H ϑ ∈ LevelForm.IntegralForm j := by
  let _ : PadicPlace p := j
  exact ClassField.CriticalPair.liftDenominator_smul_normalizedPairLiftAtLevel_mem_integralForm
    (P := P) (s := D.towerExp) (levelModulus := D.M * D.N) H ϑ (D.levelPlaces ϑ)
    (ClassField.CriticalPair.mul_tamePart_eq_one_of_subset ϑ (D.levelPlaces ϑ) D.range_chosenPlace.symm.subset)
    (D.piMBar : ℂ) D.M (NeZero.ne D.M)
    (by simpa using (normQ_mul_M_pow_mem_modulus (ϑ := ϑ) (c := 1))) j hp
    (norm_padic_star_le_one_of_isIntegral (a := (D.piMBar : ℂ)) D.piMBar.prop.algebraMap)
    (fun g ↦ D.classAut_eq_bot_of_le_chosenLevel le_rfl (by simpa using D.nat_le_of_hasLogBound) g)

/-- Let `pair = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
and let `φ = normalizedPairLift H ClassField.TameChar.one` be the normalised theta lift of `ν` to `U(n)`, with no
twist. The number `integralAlgebraicPart H ClassField.TameChar.one`, the squared norm `‖φ‖ ^ 2` times the
natural number `D.chosenGroupOrder * pair.denomBound ^ 2`, is integral at every prime `p`: its image
under every field isomorphism `ι : ℂ ≃+* PadicAlgCl p` has norm at most one. -/
lemma norm_integralAlgebraicPart_one_le_one (H : ClassField.CriticalPair.HasLiftRank pair n) {p : ℕ} [Fact p.Prime]
    (ι : ℂ ≃+* PadicAlgCl p) :
    ‖ι (integralAlgebraicPart H ClassField.TameChar.one)‖ ≤ 1 := by
  have h_rank : Fintype.card n ≤ 2 * D.n D.m :=
    H.1.trans_le (Nat.mul_le_mul_left 2
      (pair.z_mem.2.trans (D.nat_le_of_hasLogBound : D.t ≤ D.n D.m)))
  let ϑ : ClassField.TameChar D.E (D.M * D.N) := .one
  exact ClassField.CriticalPair.norm_map_integralAlgebraicPartAtLevel_le_one
    (P := P) (s := D.towerExp) (levelModulus := D.M * D.N) H ϑ (D.levelPlaces ϑ)
    (ClassField.CriticalPair.mul_tamePart_eq_one_of_subset ϑ (D.levelPlaces ϑ) D.range_chosenPlace.symm.subset)
    (D.piMBar : ℂ) D.M D.chosenGroupOrder (NeZero.ne D.M)
    (by simpa using (normQ_mul_M_pow_mem_modulus (ϑ := ϑ) (c := 1)))
    (fun p _ _ j ↦ by
      let _ : PadicPlace p := j
      exact norm_padic_star_le_one_of_isIntegral D.piMBar.prop.algebraMap)
    (Nat.coprime_one_right p) ι
    (fun g ↦ D.classAut_eq_bot_of_le_chosenLevel le_rfl (by simpa using D.nat_le_of_hasLogBound) g)
    (D.card_classAut_dvd_chosenGroupOrder h_rank levelOf_le_stdLevel)

/-- For a critical pair of point `z ≥ 2` and lift rank `2 z`, the integral algebraic part at
a tame character `ϑ'` is the squared norm of the normalized theta lift to `U(n)`, multiplied by
`D.chosenGroupOrder * pair.denomBound ^ 2` and divided by `ϑ'.normQ ^ (2 z - 1)`.
Among characters `ϑ'` with the fixed modulus `Q` of `ϑ`, the values form an integral measure:
they equal the sums `∑ a, c a * ϑ' (u a)` for finitely many adelic points `u a` of `U(1)` and
coefficients `c a` integral at primes that do not divide the norm of `Q`. -/
lemma isIntegralMeasure_integralAlgebraicPart
    (H : ClassField.CriticalPair.HasLiftRank pair n) (ϑ : ClassField.TameChar D.E (D.M * D.N)) :
    ϑ.IsIntegralMeasure (integralAlgebraicPart H) := by
  have h_rank : Fintype.card n ≤ 2 * D.n D.m :=
    H.1.trans_le (Nat.mul_le_mul_left 2
      (pair.z_mem.2.trans (D.nat_le_of_hasLogBound : D.t ≤ D.n D.m)))
  let L := lValueData H ϑ
  let X := lValueData H (ϑ.pow 0)
  let K := X.scaledPointKernel (P.vacuumScale D.towerExp)
    (star (D.piMBar : ℂ) * P.jetScale D.towerExp)
  let denom := pair.liftDenominator D.M D.f P.d
  have h_q : (∏ i : L.TwistIndex, (L.twistPlace i).q) = ϑ.normQ := prod_coe_sort _ _
  have h_den := ClassField.CriticalPair.pointKernelDenominator_eq_liftDenominator H
    X (fun _ ↦ rfl) D.M P.d
  have h_measure := L.isIntegralMeasure_of_norm_sq_eq_kernelPairing_sum K ϑ D.chosenGroupOrder denom
    (fun χ ↦ (‖normalizedPairLift H χ‖ : ℂ) ^ 2) h_q
    (D.card_classAut_dvd_chosenGroupOrder h_rank levelOf_le_stdLevel)
    (fun p _ hp j g k ↦ by
      exact X.weylGauge_smul_normalizedPointKernel_le_one (NeZero.ne D.M)
        (by simpa using (normQ_mul_M_pow_mem_modulus (ϑ := ϑ.pow 0) (c := 1)))
        (dvd_of_eq h_den) hp
        (norm_padic_star_le_one_of_isIntegral D.piMBar.prop.algebraMap) g k)
    (fun χ hQ ↦ ClassField.CriticalPair.norm_sq_normalizedPairLiftAtLevel_eq_sum
      (P := P) (s := D.towerExp) (levelModulus := D.M * D.N) H
      (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) (fun χ ↦ (D.levelPlaces χ).apart)
      (fun χ w hw ↦ by
        have h := ClassField.CriticalPair.mul_tamePart_eq_one_of_subset (p := pair)
          χ (D.levelPlaces χ) D.range_chosenPlace.symm.subset
        exact h w (by simpa [levelPlaces, LevelPlaces.ofFamilyAndFinset] using hw))
      (D.piMBar : ℂ) (fun g ↦ D.classAut_eq_bot_of_le_chosenLevel le_rfl
        (by simpa using D.nat_le_of_hasLogBound) g) ϑ hQ)
  exact h_measure

end CriticalPair

end New.Data

end
