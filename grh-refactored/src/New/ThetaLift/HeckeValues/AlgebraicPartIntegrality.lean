module

public import New.AutomorphicForm.Levels.FirstFactorModulus
public import New.NumberTheory.Twist.TrivialTwist
public import New.ThetaLift.HeckeValues.CharacterLiftNorm
public import New.ThetaLift.AuxiliaryPair
public import New.ThetaLift.HeckeValues.TameCharacterMeasures
public import New.ThetaLift.HeckeValues.NormalizedPairLiftExpansion
public import New.NumberTheory.Fields.ChosenPlaces.PadicGeneratorNorm
public import New.ThetaLift.Kernels.SchurJetGauge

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
  of `Q`, in terms of the gauge `New.weylGauge`.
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
squared norms of theta lifts from U(1) (see `Lib.SiegelWeil.RallisInner.SharpData`). Here only the
side of the squared norms is treated.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Matrix Fintype LValueData LevelPlaces Parameters Complex Circle Finset Exchange Rows

variable {P : Parameters} {D : Data P} {pair : CriticalPair (P := P) D} {n : Type} [Fintype n]
  [DecidableEq n] (H : pair.HasLiftRank n) (ϑ : D.TameChar)

namespace CriticalPair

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
  -- `pair.denomBound` clears the denominators of the datum `pointDatum H ϑ` and those of the jets; so
  -- the kernel of `pair.denomBound • pointDatum H ϑ` does not increase gauges, and the vector `1` has
  -- gauge one.
  let X : LValueData D.E n := lValueData H ϑ
  let datumDenom : ℕ := (D.M ^ 1) ^ (2 * Core.numInfPlaces (P.E D.towerExp) * card (n × Unit))
  have h_std : (datumDenom : ℂ) • (pointDatum H ϑ).1 ∈ Parameters.standardData _ (D.M ^ 1 : ℕ) :=
    smul_vacuumDatum_mem_standardData normQ_mul_M_pow_mem_modulus
      (by grind [DescentPair.identityBlockIndicator, one_mem, zero_mem]) hp
  have h_den : datumDenom * (D.M ^ 1 * P.d) ^ boxes X.descentPair.columnCount (card n) ∣
      pair.denomBound := by
    simp [X, datumDenom, denomBound, boxes, DescentPair.columnCount, mixedWeight,
      (lValueData H ϑ).one_lt_card, ← H.1, Pi.single_apply]
  have h_raises : (pair.denomBound : ℂ) • pointDatum H ϑ ∈
      (thetaKernel X.isLiftWeight (star ↑D.piMBar * P.jetScale D.towerExp) X.charW_hasWeight
        X.charV_hasWeight ⊤).raises 1 1 1 :=
    smul_mem_raises_of_dvd _ h_std norm_star_piMBar_le_one h_den
  -- the jet at `(g, h)` applied to `1` is the kernel value by definition; the weight of `U(1)` is
  -- trivial, so `1` has gauge one
  simpa +contextual [weylGauge, weylRep, schur_eq_one] using! h_raises g h 1

/-- Let `pair = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
let `ϑ` be a tame character, `p` a prime that does not divide the norm of the modulus of `ϑ`, and
`j` an embedding of `ℂ` into `ℂ_[p]`. Then the theta lift `normalizedPairLift H ϑ` of `ν ϑ` to `U(n)`,
times the natural number `pair.denomBound`, is a form integral at `j`. -/
lemma denomBound_smul_normalizedPairLift_mem_integralForm (H : pair.HasLiftRank n) (ϑ : D.TameChar) {p : ℕ}
    [Fact p.Prime] (j : PadicPlace p) (hp : p.Coprime ϑ.normQ) :
    (pair.denomBound : ℂ) • normalizedPairLift H ϑ ∈ LevelForm.IntegralForm j := by
  -- The value at `h` is a sum of kernel values, each integral after scaling by `pair.denomBound`,
  -- and the gauge is ultrametric.
  intro h
  change weylGauge (lValueData H ϑ).descentPair.columnCount (lValueData H ϑ).descentPair.detExp h
    ((pair.denomBound : ℂ) • normalizedPairLift H ϑ h) ≤ 1
  rw [normalizedPairLift_apply, Finset.smul_sum,
    show (lValueData H ϑ).descentPair.detExp = 0 from funext fun τ ↦ by simp]
  exact weylGauge_sum_le h zero_le_one fun c _ ↦
    weylGauge_denomBound_smul_pointKernel_le_one H ϑ _ h hp

/-- Let `pair = (ν, z)` be a critical pair with `z ≥ 2`, let `n` have `2 z` elements (hypothesis `H`),
and let `ϑ` be a tame character whose modulus has norm `N = ϑ.normQ`. The number
`integralAlgebraicPart H ϑ = D.chosenGroupOrder * pair.denomBound ^ 2 * ‖φ‖ ^ 2 / N ^ (2 z - 1)`, where
`φ = normalizedPairLift H ϑ` is the normalised theta lift of `ν ϑ` to `U(n)`, is integral at every prime
that does not divide `N`. -/
lemma integralAlgebraicPart_mem_integralAway (H : pair.HasLiftRank n) (ϑ : D.TameChar) :
    integralAlgebraicPart H ϑ ∈ Seesaw.integralAway ϑ.normQ := by
  -- The form `φ` is integral at `j` and at `j ∘ conj`, so its squared norm is integral up to the
  -- orders of the stabilisers; the norm of the modulus is a unit.
  intro p _ hp j
  let φ : (lValueData H ϑ).descentPair.FormV := (pair.denomBound : ℂ) • normalizedPairLift H ϑ
  have h_inner : ‖j (D.chosenGroupOrder • inner ℂ φ φ)‖ ≤ 1 :=
    LevelForm.norm_nsmul_inner_le_one φ φ ⟨j⟩
      (D.card_classAut_dvd_chosenGroupOrder (H.1.trans_le D.nat_le_of_hasLogBound)
        levelOf_le_stdLevel)
      (denomBound_smul_normalizedPairLift_mem_integralForm H ϑ _ hp)
      (denomBound_smul_normalizedPairLift_mem_integralForm H ϑ _ hp)
  have h_value : integralAlgebraicPart H ϑ =
      D.chosenGroupOrder • inner ℂ φ φ / (ϑ.normQ : ℂ) ^ (card n - 1) := by
    simp [φ, integralAlgebraicPart, algPart_eq_norm_sq_div, inner_self_eq_norm_sq_to_K,
      norm_smul, mul_pow, mul_assoc, mul_div_assoc]
  rwa [h_value, map_div₀, map_pow, map_natCast, norm_div, norm_pow, hp.norm_natCast_eq_one, one_pow,
    div_one]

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
