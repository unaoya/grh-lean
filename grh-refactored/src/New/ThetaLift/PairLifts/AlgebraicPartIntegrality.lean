module

public import New.AutomorphicForm.Levels.FirstFactorModulus
public import New.NumberTheory.Twists.TrivialTwist
public import New.ThetaLift.PairLifts.CharacterLiftNorm
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import New.ThetaLift.PairLifts.TameCharacterMeasures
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
`1` and the descent pair's block datum. The point kernel `pointKernel H ϑ g h` evaluates it
with `pointDatum H ϑ` and scale `star (D.piMBar : ℂ) * P.jetScale D.towerExp`.
By `New.Data.CriticalPair.smul_kernelForm_apply`, rescaling the block kernel by
`P.vacuumScale D.towerExp ^ card n` and the derivative scale to the power `pair.rowLengthSum`
gives the sum of the point kernels at `(g * twistResidueLift A, h)`, over the twist residues `A`.

* `New.Data.CriticalPair.normalizedPairLift_apply`: the lift as a finite sum of values of the kernel
  `New.Data.CriticalPair.pointKernel`.
* `New.Data.CriticalPair.weylGauge_denomBound_smul_pointKernel_le_one`:
  `New.Data.CriticalPair.denomBound` times each kernel value is integral at primes prime to the norm
  of `Q`, in terms of the gauge `AutomorphicForm.weylGauge`.
* `New.Data.CriticalPair.denomBound_smul_normalizedPairLift_mem_integralForm`,
  `New.Data.CriticalPair.integralAlgebraicPart_mem_integralAway`: so
  `New.Data.CriticalPair.denomBound` times the lift is an integral form away from `Q`, and
  `New.Data.CriticalPair.integralAlgebraicPart` is an integral number away from `Q`.
* `New.Data.CriticalPair.norm_sq_normalizedPairLift_eq_sum`: the squared norm of the lift as a double sum
  of values of the tame character times pairings `New.Data.CriticalPair.kernelPairing` that depend
  on `Q` only.
* `New.Data.TameChar.IsIntegralMeasure`: functions of `ϑ` given, on the tame characters with set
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

namespace New

open Matrix Fintype LValueData LevelPlaces Parameters Complex Circle Finset Exchange Rows NumberField

variable {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]

/-- The normalized vacuum with the identity block condition at the level of the lift. -/
noncomputable def LValueData.normalizedPointDatum (X : LValueData (P.E s) n) :
    ((stdSpace (P.E s) Unit).hom (stdSpace (P.E s) n)).finitePart :=
  P.vacuumScale s ^ card (n × Unit) •
    vacuumDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) n) (X.descentPair.levelModulus 1)
      X.descentPair.identityBlockIndicator

/-- Rescaling derivatives and the vacuum in the block kernel gives the sum over twist residues. -/
lemma LValueData.smul_kernelForm_apply (X : LValueData (P.E s) n) (c : ℂ)
    (g : Gf (P.E s) Unit) (h : Gf (P.E s) n) :
    (P.vacuumScale s ^ card n * c ^ boxes X.descentPair.columnCount (card n)) • X.kernelForm g h =
      ∑ A : TwistGL X.toLevelPlaces Unit,
        X.kernelValue c X.normalizedPointDatum (g * X.toLevelPlaces.twistResidueLift A) h := by
  have form_eq : X.kernelForm g h = ∑ A : TwistGL X.toLevelPlaces Unit, X.kernelValue 1
      (vacuumDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) n) (X.descentPair.levelModulus 1)
        X.descentPair.identityBlockIndicator) (g * X.toLevelPlaces.twistResidueLift A) h := by
    simp [vacuumDatum, kernelForm, kernelValue, DescentPair.blockDatum_eq_sum_modDatum,
      sum_mulVec, rep_apply_apply]
  simp [form_eq, smul_sum, kernelValue, LValueData.normalizedPointDatum, smul_smul, smul_mulVec,
    schurJet_jetSeries_eq_smul X.isLiftWeight c]

/-- The specified denominator clears the gauge of the normalized point kernel. -/
lemma LValueData.weylGauge_smul_normalizedPointKernel_le_one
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
    simpa [LValueData.normalizedPointDatum] using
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
the twist modulus, at a source level whose stabilizers are trivial. -/
private lemma integralAlgebraicPart_mem_integralAway_of_pairLift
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


namespace New.Data

open Matrix Fintype LValueData LevelPlaces Parameters Complex Circle Finset Exchange Rows

variable {P : Parameters} {D : Data P} {pair : CriticalPair (P := P) D} {n : Type} [Fintype n]
  [DecidableEq n] (H : pair.HasLiftRank n) (ϑ : D.TameChar)

namespace CriticalPair

omit [DecidableEq n] in
private lemma boxes_lValueData (H : pair.HasLiftRank n) (ϑ : D.TameChar) :
    boxes (lValueData H ϑ).descentPair.columnCount (card n) = pair.rowLengthSum := by
  simp [boxes, DescentPair.columnCount, mixedWeight, (lValueData H ϑ).one_lt_card, Pi.single_apply]

omit [DecidableEq n] in
private lemma pointKernelDenominator_dvd (H : pair.HasLiftRank n) (ϑ : D.TameChar) :
    D.M ^ (2 * Core.numInfPlaces (P.E D.towerExp) * card (n × Unit)) *
      (D.M * P.d) ^ boxes (lValueData H ϑ).descentPair.columnCount (card n) ∣ pair.denomBound := by
  rw [boxes_lValueData, denomBound, Fintype.card_prod, Fintype.card_unit, mul_one, H.1]

omit [DecidableEq n] in
private lemma normQ_mul_M_mem_pairLiftModulus (H : pair.HasLiftRank n) (ϑ : D.TameChar) :
    ((ϑ.normQ * D.M : ℕ) : NumberField.RingOfIntegers D.E) ∈
      ((lValueData H ϑ).descentPair.levelModulus 1).ideal := by
  simpa using (normQ_mul_M_pow_mem_modulus (D := D) (ϑ := ϑ) (c := 1))

omit [DecidableEq n] in
private lemma classAut_lValueData_chosenLevel (H : pair.HasLiftRank n) (ϑ : D.TameChar)
    (g : Gf D.E Unit) :
    classAut stdRatPoints (lValueData H ϑ).chosenLevel g = ⊥ :=
  D.classAut_eq_bot_of_le_chosenLevel le_rfl (by simpa using D.nat_le_of_hasLogBound) g

/-- Let `pair = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
let `ϑ` be a tame character, `p` a prime that does not divide the norm of the modulus of `ϑ`, `j` an
embedding of `ℂ` into `ℂ_[p]`, and `g`, `h` finite adelic points of `U(1)` and `U(n)`. Let `M = D.M`
be the product of the two level primes, `f = D.f` the number of infinite places of `D.E`, and
`d = P.d` the prime with `P.K = ℚ(√-d)`. Then `pair.denomBound = M ^ (4 f z) * (M d) ^ pair.rowLengthSum`
times the value at `(g, h)` of the theta kernel `pointKernel H ϑ` has gauge at most `1` at the point
`h` with respect to `j`: the inverse of `h`, acting in the highest weight of the lift with no power
of the determinant, moves it to a vector whose coordinates have absolute value at most `1`. -/
lemma weylGauge_denomBound_smul_pointKernel_le_one (H : pair.HasLiftRank n) (ϑ : D.TameChar) {p : ℕ}
    [Fact p.Prime] {j : PadicPlace p} (g : Gf D.E Unit) (h : Gf D.E n) (hp : p.Coprime ϑ.normQ) :
    weylGauge (ι := j) (lValueData H ϑ).descentPair.columnCount 0 h
      ((pair.denomBound : ℂ) • pointKernel H ϑ g h) ≤ 1 := by
  let _ : PadicPlace p := j
  have h_mod := normQ_mul_M_mem_pairLiftModulus H ϑ
  exact (lValueData H ϑ).weylGauge_smul_normalizedPointKernel_le_one (NeZero.ne D.M)
    h_mod (pointKernelDenominator_dvd H ϑ) hp (norm_star_piMBar_le_one (D := D)) g h

/-- Let `pair = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
let `ϑ` be a tame character, `p` a prime that does not divide the norm of the modulus of `ϑ`, and
`j` an embedding of `ℂ` into `ℂ_[p]`. Then the theta lift `normalizedPairLift H ϑ` of `ν ϑ` to `U(n)`,
times the natural number `pair.denomBound`, is a form integral at `j`. -/
lemma denomBound_smul_normalizedPairLift_mem_integralForm (H : pair.HasLiftRank n) (ϑ : D.TameChar) {p : ℕ}
    [Fact p.Prime] (j : PadicPlace p) (hp : p.Coprime ϑ.normQ) :
    (pair.denomBound : ℂ) • normalizedPairLift H ϑ ∈ LevelForm.IntegralForm j := by
  let _ : PadicPlace p := j
  have h_mod := normQ_mul_M_mem_pairLiftModulus H ϑ
  have h_int := denom_smul_pairLift_mem_integralForm (lValueData H ϑ)
    (NeZero.ne D.M) h_mod (pointKernelDenominator_dvd H ϑ) (classAut_lValueData_chosenLevel H ϑ)
    j hp (norm_star_piMBar_le_one (D := D))
  simpa only [boxes_lValueData H ϑ, normalizedPairLift_eq_scale_smul] using h_int

/-- Let `pair = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
and let `ϑ` be a tame character whose modulus has norm `N = ϑ.normQ`. The number
`integralAlgebraicPart H ϑ = D.chosenGroupOrder * pair.denomBound ^ 2 * ‖φ‖ ^ 2 / N ^ (2 z - 1)`, where
`φ = normalizedPairLift H ϑ` is the normalised theta lift of `ν ϑ` to `U(n)`, is integral at every prime
that does not divide `N`. -/
lemma integralAlgebraicPart_mem_integralAway (H : pair.HasLiftRank n) (ϑ : D.TameChar) :
    integralAlgebraicPart H ϑ ∈ Seesaw.integralAway ϑ.normQ := by
  have h_mod := normQ_mul_M_mem_pairLiftModulus H ϑ
  have h_int := integralAlgebraicPart_mem_integralAway_of_pairLift (lValueData H ϑ)
    D.M ϑ.normQ D.chosenGroupOrder pair.denomBound (NeZero.ne D.M) h_mod
    (pointKernelDenominator_dvd H ϑ) (classAut_lValueData_chosenLevel H ϑ)
    (D.card_classAut_dvd_chosenGroupOrder (H.1.trans_le D.nat_le_of_hasLogBound) levelOf_le_stdLevel)
    (star (D.piMBar : ℂ)) (fun p _ _ j ↦ by
      let _ : PadicPlace p := j
      exact norm_star_piMBar_le_one (D := D))
  simpa [integralAlgebraicPart, algPart_eq_norm_sq_div, normalizedPairLift_eq_scale_smul,
    boxes_lValueData H ϑ, mul_div_assoc] using h_int

/-- Let `pair = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
and let `φ = normalizedPairLift H TameChar.one` be the normalised theta lift of `ν` to `U(n)`, with no
twist. The number `integralAlgebraicPart H TameChar.one`, the squared norm `‖φ‖ ^ 2` times the
natural number `D.chosenGroupOrder * pair.denomBound ^ 2`, is integral at every prime `p`: its image
under every field isomorphism `ι : ℂ ≃+* PadicAlgCl p` has norm at most one. -/
lemma norm_integralAlgebraicPart_one_le_one (H : pair.HasLiftRank n) {p : ℕ} [Fact p.Prime]
    (ι : ℂ ≃+* PadicAlgCl p) :
    ‖ι (integralAlgebraicPart H TameChar.one)‖ ≤ 1 := by
  -- The modulus of the trivial character is empty, so every prime `p` is allowed.
  have h_coprime : p.Coprime (TameChar.one : D.TameChar).normQ := by
    simp [TameChar.normQ, toAutChar_one_and_toTwist_one_and_Q_one]
  calc ‖ι (integralAlgebraicPart H TameChar.one)‖
      = ‖complexToCp ι (integralAlgebraicPart H TameChar.one)‖ :=
        (PadicComplex.norm_extends p _).symm
    _ ≤ 1 := integralAlgebraicPart_mem_integralAway H TameChar.one p h_coprime (complexToCp ι)

/-- The number `kernelPairing H ϑ a b` is the class sum over the unitary group `U(n)` of the pairing
of the kernel values at `liftPoint ϑ b` and `liftPoint ϑ a`. Times
`D.chosenGroupOrder * pair.denomBound ^ 2` it is integral at every prime `p` that does not divide the
norm of the modulus: its image under an embedding `j` of `ℂ` into `ℂ_[p]` has norm at most `1`. -/
lemma mul_kernelPairing_mem_embValRing (H : pair.HasLiftRank n) (ϑ : D.TameChar)
    (a b : NormalizedPairLiftIndex ϑ) {p : ℕ} [Fact p.Prime] (hp : p.Coprime ϑ.normQ) (j : PadicPlace p) :
    (D.chosenGroupOrder * pair.denomBound ^ 2 : ℕ) * kernelPairing H ϑ a b ∈ embValRing (ι := j) := by
  have scaled_eq : (D.chosenGroupOrder * pair.denomBound ^ 2 : ℕ) * kernelPairing H ϑ a b =
      D.chosenGroupOrder • classSum stdRatPoints (lValueData H ϑ).descentPair.levelGroup
        fun k : Gf D.E n ↦
          gramForm ((pair.denomBound : ℂ) • pointKernel H (ϑ.pow 0) (liftPoint ϑ b) k)
            ((pair.denomBound : ℂ) • pointKernel H (ϑ.pow 0) (liftPoint ϑ a) k) := by
    simp [kernelPairing, ← mul_classSum, sq, mul_assoc]
  rw [scaled_eq]
  -- the orders of the automorphism groups divide `D.chosenGroupOrder`
  refine smul_classSum_mem _ (D.card_classAut_dvd_chosenGroupOrder
    (H.1.trans_le D.nat_le_of_hasLogBound) levelOf_le_stdLevel) fun k ↦ ?_
  -- both kernel values, scaled by `pair.denomBound`, have gauge at most one
  apply gramForm_mem_embValRing <;> exact weylGauge_denomBound_smul_pointKernel_le_one H (ϑ.pow 0) _
    k hp

/-- The pairing coefficient in the character sum for `integralAlgebraicPart`, including the
denominator of the norm comparison at `ϑ.normQ`. -/
def integralAlgebraicPartCoefficient (H : pair.HasLiftRank n) (ϑ : D.TameChar)
    (a b : NormalizedPairLiftIndex ϑ) : ℂ :=
  (D.chosenGroupOrder * pair.denomBound ^ 2 : ℕ) * kernelPairing H ϑ a b *
    (ϑ.normQ ^ (card n - 1) : ℂ)⁻¹

/-- Each coefficient of the character sum is integral at primes prime to `ϑ.normQ`. -/
lemma integralAlgebraicPartCoefficient_mem_integralAway (H : pair.HasLiftRank n) (ϑ : D.TameChar)
    (a b : NormalizedPairLiftIndex ϑ) :
    integralAlgebraicPartCoefficient H ϑ a b ∈ Seesaw.integralAway ϑ.normQ := by
  intro p _ hp j
  have h_norm : ‖j ((ϑ.normQ ^ (card n - 1) : ℂ)⁻¹)‖ ≤ 1 := by
    rw [map_inv₀, map_pow, map_natCast, norm_inv, norm_pow, hp.norm_natCast_eq_one, one_pow, inv_one]
  exact mul_mem (mul_kernelPairing_mem_embValRing H ϑ a b hp ⟨j⟩) h_norm

/-- At each character `ϑ'` with modulus `ϑ.Q`, the algebraic part is the sum of the
pairing coefficients times `ϑ'` evaluated on the determinant of each quotient of lift points. -/
lemma integralAlgebraicPart_eq_sum (H : pair.HasLiftRank n) (ϑ : D.TameChar) {ϑ' : D.TameChar}
    (hQ : ϑ'.Q = ϑ.Q) :
    integralAlgebraicPart H ϑ' =
      ∑ x : NormalizedPairLiftIndex ϑ × NormalizedPairLiftIndex ϑ,
        integralAlgebraicPartCoefficient H ϑ x.1 x.2 *
          ϑ'.toAutChar.1 (G.det (s := 1) ((1, liftPoint ϑ x.2) / (1, liftPoint ϑ x.1))) := by
  have h_normQ : ϑ'.normQ = ϑ.normQ := by rw [TameChar.normQ, hQ]
  rw [integralAlgebraicPart, algPart_eq_norm_sq_div, norm_sq_normalizedPairLift_eq_sum H ϑ hQ,
    h_normQ, ← sum_prod_type', sum_div, mul_sum]
  exact sum_congr rfl fun x _ ↦ by
    rw [integralAlgebraicPartCoefficient]
    ring

/-- Let `pair = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
and let `ϑ` be a tame character of modulus `Q`. For a tame character `ϑ'`, the number
`integralAlgebraicPart H ϑ'` is
`D.chosenGroupOrder * pair.denomBound ^ 2 * ‖normalizedPairLift H ϑ'‖ ^ 2 / ϑ'.normQ ^ (2 z - 1)`: the squared
norm of the theta lift of `ν ϑ'` to `U(n)`, divided by a power of the norm of the modulus and
multiplied by a natural number that does not depend on `ϑ'`. This function of `ϑ'` is an integral
measure at `Q`: there are finitely many points `u a` of `U(1)(𝔸)` and numbers `c a`, integral at the
primes that do not divide the norm of `Q`, such that its value at every `ϑ'` of modulus `Q` is
`∑ a, c a * ϑ' (u a)`. -/
lemma isIntegralMeasure_integralAlgebraicPart (H : pair.HasLiftRank n) (ϑ : D.TameChar) :
    ϑ.IsIntegralMeasure (integralAlgebraicPart H) := by
  let u (x : NormalizedPairLiftIndex ϑ × NormalizedPairLiftIndex ϑ) : unitary (𝔸 D.E) :=
    G.det (s := 1) ((1, liftPoint ϑ x.2) / (1, liftPoint ϑ x.1))
  exact ⟨NormalizedPairLiftIndex ϑ × NormalizedPairLiftIndex ϑ, inferInstance, u,
    fun x ↦ integralAlgebraicPartCoefficient H ϑ x.1 x.2,
    fun x ↦ integralAlgebraicPartCoefficient_mem_integralAway H ϑ x.1 x.2,
    fun _ hQ ↦ integralAlgebraicPart_eq_sum H ϑ hQ⟩

end CriticalPair

end New.Data

end
