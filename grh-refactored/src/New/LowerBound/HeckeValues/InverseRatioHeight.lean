module

public import New.LowerBound.HeckeValues.TestFormPairings
public import New.GoodTwists.RegularFamily

/-!
# Heights of ratios of twisted to untwisted Hecke values via rank-one theta lifts

This file builds a test form (`New.DescentPair.IsTestForm`: integral above `ℓ` and orthogonal to the
false lifts) from class sums on four blocks of indices. Its pairing with the lift of a main pair has
small valuation at `ℓ`. With the bound for the denominators of the projections to the line of the
lift, this bounds the valuation of the squared norm of the twisted lift from above. Here
`New.HeightLe c y` says that the family `y ι`, one number for each `ι : ℂ ≃ ℚ̄_ℓ`, has height at
most `c`; the file bounds the heights of inverse ratios of twisted to untwisted Hecke values, with
twists along a family `θ` with `New.Data.IsRegularFamily`.

## Main definitions and results

* `New.Data.exists_isTestForm_le_norm_inner_normalizedPairLift`: at every prime `p` coprime to `ϑ.normQ` of
  a twist `ϑ`, some test form has a pairing of small valuation with the lift
  `New.Data.CriticalPair.normalizedPairLift` of a main pair.
* `New.Data.heightLe_inv_ratio`: the inverse ratios of a main pair have height at most
  `mainPairInverseRatioLogError - directionAmount`.
* `New.Data.heckeValueRatioFactors`: the quotient of the Hecke values
  `New.Data.heckeValueProd j` at a twist and at `1` as a product of ratios of L-values.
* `New.Data.heightLe_inv_heckeValueProd_div`: a bound for the height of the inverse of this
  quotient.

Notions from other files:
* `New.Data.CriticalPair`: An integer 1 ≤ z ≤ t and a character ν of U(1)(𝔸) of weight −c,
  z ≤ c(v) ≤ 4b, with tame part supported on the chosen places.
* `New.Data.CriticalPair.integralAlgebraicPart`: The product of
  `n_L = chosenGroupOrder * denomBound ^ 2` and the algebraic part `‖φ‖² / N(Q) ^ (2 z - 1)`
  (`New.Data.CriticalPair.algPart`); the first factor of `n_L` clears the orders of automorphism
  groups, the second the denominators of `φ`.
* `New.Data.CriticalPair.ratio`: The ratio |L(z, (νϑ^s)⁻¹)| / |L(z, ν⁻¹)| for a sign s (by default
  1), without the Euler factors at the level.

The data `D` over the parameters `P` supply the CM field `D.E`, with `f` infinite places and
`D.towerExp` its index in the tower over `K = ℚ(i√d)`, the natural numbers `m`, `k`, `r`, `t`, `M`
and `a`, and the reals `b`, `x`, `x₁` of the bounds. Here `M ^ f` is the norm of the product of the
chosen places, `x` the length of the prime sum, `denominatorBudget = f a log³ b / (m k)` and
`directionAmount` the sum over the infinite places `σ` of `jetSize (κ σ) - primeSum (κ σ) σ`, where
`κ = D.weight`, `jetSize` is the size of a derivative and `primeSum` measures its guaranteed
divisibility.

`P.vacuumScale D.towerExp` scales the vacuum of rank one to integral values, `P.jetScale D.towerExp`
scales Taylor series of theta functions, `modKernel` is the theta kernel given by a function on
matrices modulo an ideal and a polynomial, and `p.rowLengthSum` is `∑ τ, (p.negWeight τ - p.z)`.

## Relation to the literature

Norms of lifts of Hecke characters as L-values, their divisibility via congruences, and divisibility
at inert primes are known from the literature. Related work: Prasanna, Integrality of a ratio of
Petersson norms, 2006; Coates–Liang–Sujatha, Tate–Shafarevich group for elliptic curves with CM II,
2010 (after Katz, 1977); Y.-S. Lee, Hida family of theta lift from U(1) to definite U(2), 2024.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Matrix Fintype Real Finset IsUltrametricDist Rows LValueData Submodule CriticalPair Exchange
  AutChar

variable {P : Parameters} {D : Data P}

/-- The logarithmic errors for the untwisted norm, projection denominators, two auxiliary
ratios and the two conjugate test-form multipliers in the inverse ratio of one main pair. -/
def mainPairInverseRatioLogError (D : Data P) : ℝ :=
  (D.x ^ 33 + 8 * D.f) + D.denominatorBudget + 2 * D.x₁ +
    2 * (D.f * D.m / D.k * D.b + 3 * D.x ^ 34)

/-- Let `θ ι` be `m`-fold twists (characters of weight zero whose first `m` powers are ramified at
every place of the modulus), one for each prime `p` and isomorphism `ι : ℂ ≃ ℚ̄_p`. Let them form a
regular family (`IsRegularFamily`): the modulus is prime to `p`, the inverse ratios of `L`-values of
ramified pairs have height at most the second cut-off `x₁ = D.x₁`, and the logarithmic denominators
of projections to lifts add up over `p` to at most `denominatorBudget`. Let `mainPair = (ν, z)` be a main
pair for `j` (`IsMainPair`) and `mainPair.ratio ϑ = |L(z, (ν ϑ)⁻¹)| / |L(z, ν⁻¹)|`, without the Euler
factors at the level. Then the family over `ι` of the inverse ratios at `ϑ = (θ ι) ^ j` has height
(`New.HeightLe`) at most `mainPairInverseRatioLogError - directionAmount`. Here
`denominatorBudget = f a log³ b / (m k)`. -/
theorem heightLe_inv_ratio {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.IsRegularFamily θ D.regularRatioLogBound
      D.regularProjectionLogBound D.regularDenominatorBound)
    (j : D.LiftIndex) (mainPair : D.CriticalPair) (hMainPair : mainPair.IsMainPair j) :
    HeightLe (D.mainPairInverseRatioLogError - D.directionAmount) fun ι : PrimePadicIso ↦
      (mainPair.ratio ((θ ι).powTwist j))⁻¹ := by
  -- Up to a power of `N(Q)`, the inverse ratio is `‖φ₁‖² / ‖φ‖²` for the untwisted lift `φ₁` and
  -- the twisted lift `φ`. With test forms `Ξ`, `Ξ'` at `ι` and at its conjugate it is the product
  -- of four factors: `‖φ₁‖²`, `⟪pr Ξ, pr Ξ'⟫`, `1 / ρ²` and `ρ² / (⟪Ξ, φ⟫ ⟪φ, Ξ'⟫)`, where `pr`
  -- projects to the line of `φ` and `ρ = q₂.ratio`. Their heights add.
  have h_large : 10000 ≤ D.m := D.ten_thousand_le_m
  have h_rank : mainPair.HasLiftRank (RankOneIndex mainPair.z) := hMainPair.hasLiftRank
  -- The pair `q₂` with empty row over `D.chiM` is ramified and gives the ratio `ρ`.
  have h_tame (w : FinPlace D.E) (hw : w ∉ D.finite_isChosen.toFinset) : D.chiMLocal w = 1 :=
    D.chiMLocal_eq_one_of_not_isChosen (by simpa using hw)
  have h_four_le : card (Fin 4) ≤ D.t := (Fintype.card_fin 4).trans_le D.nat_le_of_hasLogBound
  let χ : tameChars D.finite_isChosen.toFinset := ⟨(D.chiM, D.chiMLocal), D.chiM_hasWeight, h_tame⟩
  let q₂ := D.emptyRowPair (Fin 4) (by simp) h_four_le χ
  obtain ⟨hχ₂, hq₂⟩ : (rankTwist q₂.character (Fin 4) = D.chiM ∧ q₂.tamePart = D.chiMLocal) ∧
      q₂.HasEmptyRow (Fin 4) := D.emptyRowPair_spec _ _ h_four_le (by simp) χ
  have h_ram : q₂.IsRamified := by
    simpa [CriticalPair.IsRamified, hχ₂] using
      D.chiMLocal_zpow_ne_one_iff_isChosen 1 one_ne_zero (by omega)
  obtain ⟨c₀, hc₀_ne, hc₀_small, h_test⟩ := exists_isTestForm_le_norm_inner_normalizedPairLift hMainPair hq₂
  let φ (ι : PrimePadicIso) := CriticalPair.normalizedPairLift h_rank ((θ ι).powTwist j)
  let ρ (ι : PrimePadicIso) : ℂ := q₂.ratio ((θ ι).powTwist j)
  -- Multiply the bounds at `ι` and at its conjugate; `ρ` is real.
  have exists_tests (ι : PrimePadicIso) :
      ∃ Ξ Ξ', (lValueData h_rank ((θ ι).powTwist j)).descentPair.IsTestForm ι.1 Ξ ∧
        (lValueData h_rank ((θ ι).powTwist j)).descentPair.IsTestForm ι.1 Ξ' ∧
        ‖ι.2 (c₀ * star c₀ * ρ ι ^ 2)‖ * ((ι.1 : ℝ) ^ (-D.localPrimeSumTotal ι.1)) ^ 2 ≤
          ‖ι.2 (inner ℂ Ξ (φ ι) * inner ℂ (φ ι) Ξ')‖ := by
    obtain ⟨Ξ, hΞ, h_le⟩ := @h_test ι.1 _ ⟨complexToCp ι.2⟩ ((θ ι).powTwist j) (hθ.coprime ι)
    obtain ⟨Ξ', hΞ', h_le'⟩ := @h_test ι.1 _ ⟨(complexToCp ι.2).comp starRingAut.toRingHom⟩
      ((θ ι).powTwist j) (hθ.coprime ι)
    refine ⟨Ξ, Ξ', hΞ, hΞ', ?_⟩
    have h_mul : ‖ι.2 (c₀ * ρ ι)‖ * ι.1 ^ (-D.localPrimeSumTotal ι.1) *
        (‖ι.2 (star c₀ * ρ ι)‖ * ι.1 ^ (-D.localPrimeSumTotal ι.1)) ≤
        ‖ι.2 (inner ℂ Ξ (φ ι))‖ * ‖ι.2 (inner ℂ (φ ι) Ξ')‖ := by
      simpa [φ, ρ, star_ratio] using
        mul_le_mul h_le h_le' (by positivity) (norm_nonneg _)
    simp only [map_mul, map_pow, norm_mul, norm_pow] at h_mul ⊢
    linarith
  choose Ξ Ξ' hΞ hΞ' h_both using exists_tests
  have hρ (ι : PrimePadicIso) : ρ ι ≠ 0 := q₂.ratio_ne_zero ((θ ι).powTwist j) 1
  have h_pos (ι : PrimePadicIso) : 0 < ‖ι.2 (inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι))‖ := by
    have h_ne : ι.2 (c₀ * star c₀ * ρ ι ^ 2) ≠ 0 := by simp [hc₀_ne, hρ]
    exact lt_of_lt_of_le (by have := ι.1.2.pos; positivity) (h_both ι)
  -- The projection pairing is bounded at each finite place by the congruence denominators.
  let projectedPairing (ι : PrimePadicIso) : ℂ :=
    inner ℂ ((ℂ ∙ φ ι).starProjection (Ξ ι)) ((ℂ ∙ φ ι).starProjection (Ξ' ι))
  have h_proj_local (ι : PrimePadicIso) :
      ‖ι.iso (projectedPairing ι)‖ ≤ exp (D.regularDenominatorBound ι.prime) := by
    have h_line : (ℂ ∙ (lValueData h_rank ((θ ι).powTwist j)).pairLift) = ℂ ∙ φ ι :=
      (span_singleton_smul_eq
        (left_ne_zero_of_smul (normalizedPairLift_ne_zero h_rank .one)).isUnit _).symm
    simpa only [projectedPairing, h_line] using
      (hθ.hasDenominatorsLe j ι).mainPair mainPair hMainPair (hΞ ι) (hΞ' ι)
  have h_proj : HeightLe D.denominatorBudget projectedPairing :=
    (HeightLe.of_le D.sum_regularDenominatorBound_le h_proj_local).mono
      D.regularDenominatorLogSumBound_le_denominatorBudget fun _ ↦ le_rfl
  -- The two pairings give the finite-place estimate with the same multiplier at every place.
  let pairing (ι : PrimePadicIso) : ℂ := inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι)
  let primeCost (p : ℕ) : ℝ := 2 • (D.localPrimeSumTotal p * log p)
  have h_pair_local (ι : PrimePadicIso) :
      ‖ι.iso ((c₀ * star c₀) * (ρ ι ^ 2 / pairing ι))‖ ≤ exp (primeCost ι.prime) := by
    have h_exp : ((ι.1 : ℝ) ^ (-D.localPrimeSumTotal ι.1)) ^ 2 =
        (exp (primeCost ι.prime))⁻¹ := by
      dsimp only [primeCost]
      rw [rpow_def_of_pos (mod_cast ι.1.2.pos), Real.exp_nsmul, ← inv_pow, ← Real.exp_neg,
        mul_neg, mul_comm]
    rw [← mul_div_assoc, map_div₀, norm_div, div_le_iff₀' (h_pos ι), ← div_le_iff₀ (exp_pos _),
      div_eq_mul_inv, ← h_exp]
    exact h_both ι
  have h_pair_arch (σ : ℂ ≃+* ℂ) : ‖σ (c₀ * star c₀)‖ ≤ exp (2 * (D.f * D.m / D.k * D.b + 3 * D.x ^ 34)) := by
    rw [two_mul, exp_add, map_mul]
    exact norm_mul_le_of_le (hc₀_small σ) (hc₀_small (.trans starRingAut σ))
  have h_pair : HeightLe (2 * (D.f * D.m / D.k * D.b + 3 * D.x ^ 34) + ∑ τ, D.primeSum (D.weight τ) τ)
      (fun ι ↦ ρ ι ^ 2 / pairing ι) :=
    HeightLe.of_mul_le (e := primeCost) (mul_ne_zero hc₀_ne (star_ne_zero.2 hc₀_ne))
      h_pair_arch h_pair_local fun T hT ↦
        add_le_add_right (D.sum_localPrimeSumTotal_mul_log_le T hT) _
  refine ((((heightLe_norm_normalizedPairLift_sq hMainPair).mul h_proj).mul
    (((hθ.toHasSmallRatios.height_le j q₂ 1 h_ram).mono
      D.regularRatioLogSumBound_le_x₁ (fun _ ↦ le_rfl)).pow 2)).mul h_pair).mono ?_ fun ι ↦ ?_
  · rw [mainPairInverseRatioLogError, directionAmount, sum_sub_distrib]
    ring_nf
    exact le_rfl
  -- `‖φ‖²` is the product of the two pairings over the pairing of the projections.
  have h_ne : inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι) ≠ 0 := fun h ↦ by simpa [h] using h_pos ι
  have h_norm : inner ℂ ((ℂ ∙ φ ι).starProjection (Ξ ι)) ((ℂ ∙ φ ι).starProjection (Ξ' ι)) =
      inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι) / (‖φ ι‖ : ℂ) ^ 2 := by
    rw [inner_starProjection_left_eq_right,
      starProjection_eq_self_iff.2 (starProjection_apply_mem ..), starProjection_singleton,
      inner_smul_right]
    simp [field]
  have h_four : (mainPair.ratio ((θ ι).powTwist j))⁻¹ =
      (((θ ι).powTwist j).normQ ^ (card (RankOneIndex mainPair.z) - 1) : ℕ) *
        ((‖CriticalPair.normalizedPairLift h_rank .one‖ : ℂ) ^ 2 *
          inner ℂ ((ℂ ∙ φ ι).starProjection (Ξ ι)) ((ℂ ∙ φ ι).starProjection (Ξ' ι)) *
          (ρ ι)⁻¹ ^ 2 * (ρ ι ^ 2 / (inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι)))) := by
    have h_value : (mainPair.ratio ((θ ι).powTwist j))⁻¹ =
        (((θ ι).powTwist j).normQ ^ (card (RankOneIndex mainPair.z) - 1) : ℕ) *
          ((‖CriticalPair.normalizedPairLift h_rank .one‖ : ℂ) ^ 2 / (‖φ ι‖ : ℂ) ^ 2) := by
      have h_one : (TameChar.one : D.TameChar).normQ = 1 := by
        simp [TameChar.normQ, toAutChar_one_and_toTwist_one_and_Q_one]
      rw [ratio_eq_algPart_div h_rank, inv_div, algPart_eq_norm_sq_div h_rank TameChar.one,
        algPart_eq_norm_sq_div h_rank ((θ ι).powTwist j), h_one, Nat.cast_one, one_pow, div_one,
        div_div_eq_mul_div, Nat.cast_pow, mul_comm, mul_div_assoc]
    have hρι : ρ ι ≠ 0 := hρ ι
    rw [h_value, h_norm]
    generalize inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι) = pairings at h_ne
    field_simp
  -- The power of `N(Q)` is an integer, so it has norm at most one.
  refine (congrArg (‖ι.2 ·‖) h_four).trans_le ?_
  rw [map_mul, norm_mul, map_natCast]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one ..)

/-- Let `1 ≤ j ≤ m`, and let `exchangePair j none = (ν_j, z_*)` be the pair made from the character
of the `j`-th lift, of tame part `D.chiMLocal ^ j`, at the point
`z_* = mainPairPoint = 7 (m / 2) + k / 2`, where `m = D.m` and `k = D.r + 1 - m`. For
`7 (m / 2) < z ≤ z_*` the pair `lowerPoint z = (ν_j, z)` is a main pair for `j`. -/
lemma isMainPair_lowerPoint_exchangePair_none (j : D.LiftIndex) {z : ℕ}
    (hz : z ∈ Ioc (7 * (D.m / 2)) D.mainPairPoint) :
      ((exchangePair j none).lowerPoint z).IsMainPair j := by
  set p : D.CriticalPair := (exchangePair j none).lowerPoint z
  have hz_mem : z ∈ Set.Ioc D.m D.r := by grind [mainPairPoint, ten_thousand_le_m]
  have h_point : p.z = z := by
    change 1 ⊔ z ⊓ D.mainPairPoint = z
    grind
  have h_card : card (RankOneIndex p.z) = 20 + (2 * p.z - 20) := by simp
  have h_weight (v : D.Φ) : p.negWeight v = D.liftWeight j v - (j + (D.t - 11 * D.m - 1) / 2) := rfl
  exact
    { hasLiftRank := by grind [ten_thousand_le_m]
      z_mem := by rwa [h_point]
      j_mem := j.2
      tamePart_eq := rfl
      negWeight_le v := by grind [ten_thousand_le_m]
      le_negWeight v := by grind [ten_thousand_le_m] }

/-- For every `z`, the pair `(exchangePair j i).lowerPoint z`, which has the same character as
`exchangePair j i`, is ramified: its tame part is non-trivial exactly at the chosen places. -/
lemma isRamified_lowerPoint_exchangePair (j : D.LiftIndex) (i : Option ℤˣ) (z : ℕ) :
    ((exchangePair j i).lowerPoint z).IsRamified := by
  obtain ⟨hj_pos : 1 ≤ j.val, hj_le : j.val ≤ D.m⟩ := j.2
  cases i with
  | none => exact chiMLocal_zpow_ne_one_iff_isChosen j (by omega) (by omega)
  | some s =>
    have h_abs : ((s : ℤ) * j).natAbs = j := by simp [Int.natAbs_mul]
    exact chiMLocal_zpow_ne_one_iff_isChosen (s * j) (by omega) (by omega)

/-- The Hecke value `heckeValueProd j ϑ` is the product, over the three pairs
`(ν_i, z_i) = exchangePair j i` for `i = none, 1, -1`, of `∏_{w ∈ S} q_w ^ (z_i ^ 2) ∏_{1 ≤ z ≤ z_i}
|L^S(z, (ν_i ϑ ^ s_i)⁻¹)|²`. Here `s_i = i.getD 1` is a sign, and `S` consists of the chosen places
and the places `ϑ.Q` of the twist `ϑ`. It equals the untwisted value `heckeValueProd j 1`, times
`ϑ.normQ ^ ∑ z_i ^ 2` (the product of the norms of the places of `ϑ.Q`), times the square of the
product of the ratios `ratio ϑ s_i = |L(z, (ν_i ϑ ^ s_i)⁻¹)| / |L(z, ν_i⁻¹)|`. These ratios are
taken for the pairs `lowerPoint z = (ν_i, z)` with `1 ≤ z ≤ z_i`. -/
lemma heckeValueProd_eq_mul_prod_ratio_sq (j : D.LiftIndex) (ϑ : D.Twist) :
    heckeValueProd j ϑ = ϑ.normQ ^ (∑ i : Option ℤˣ, (exchangePair j i).z ^ 2) *
      (∏ i : Option ℤˣ, ∏ z ∈ Icc 1 (exchangePair j i).z,
        ((exchangePair j i).lowerPoint z).ratio ϑ (i.getD 1)) ^ 2 * heckeValueProd j 1 := by
  have h_one : heckeValueProd j 1 = ∏ i : Option ℤˣ,
      (lValueProd {w : FinPlace D.E | D.IsChosen w} (exchangePair j i).character⁻¹
        (exchangePair j i).z : ℂ) := by
    simp [heckeValueProd, toAutChar_one_and_toTwist_one_and_Q_one]
  rw [h_one, heckeValueProd]
  simp only [lValueProd_eq_mul_prod_ratio_sq, prod_mul_distrib, prod_pow_eq_pow_sum, ← prod_pow]
  ring

/-- Let `heckeValueProd j ϑ` be the product of the squared `L`-values at `1 ≤ z ≤ z_i` of the three
pairs `(ν_i, z_i) = exchangePair j i`, twisted by `ϑ` or its inverse, with powers of the norms of
the omitted places. It is the untwisted value times a power `e` of the norm `ϑ.normQ` of the modulus
of `ϑ` and the square of a product of ratios `(ν, z).ratio ϑ s = |L(z, (ν ϑ ^ s)⁻¹)| / |L(z, ν⁻¹)|`.
Of these `k / 2` belong to main pairs `p a` for `j` (`IsMainPair`), with `s = 1`, and `5 m` to
ramified pairs `q b`, with signs `s b`. Here `m = D.m` is the number of lifts and `k = D.r + 1 - m`.
The exponent, the pairs and the signs do not depend on `ϑ`. -/
noncomputable def heckeRatioExponent (j : D.LiftIndex) : ℕ :=
  ∑ i, (exchangePair j i).z ^ 2

/-- heckeMainIndices in `heckeValueRatioFactors`. -/
noncomputable def heckeMainIndices (D : Data P) : Finset ℕ :=
  Ioc (7 * (D.m / 2)) D.mainPairPoint

/-- heckeRamifiedIndices in `heckeValueRatioFactors`. -/
noncomputable def heckeRamifiedIndices (D : Data P) : Finset (Σ _ : Option ℤˣ, ℕ) :=
  univ.sigma fun i ↦ Ioc 0 (i.elim (7 * (D.m / 2)) D.signPoint)

/-- heckeMainPair in `heckeValueRatioFactors`. -/
noncomputable def heckeMainPair (j : D.LiftIndex) : ℕ → D.CriticalPair :=
  (exchangePair j none).lowerPoint

/-- heckeRamifiedPair in `heckeValueRatioFactors`. -/
noncomputable def heckeRamifiedPair (j : D.LiftIndex) : (Σ _ : Option ℤˣ, ℕ) → D.CriticalPair :=
  fun ⟨i, z⟩ ↦ (exchangePair j i).lowerPoint z

/-- heckeRatioSign in `heckeValueRatioFactors`. -/
noncomputable def heckeRatioSign : (Σ _ : Option ℤˣ, ℕ) → ℤˣ :=
  fun ⟨i, _⟩ ↦ i.getD 1

/-- The Hecke value product factors into the untwisted value, a norm power, and squared ratios. -/
lemma heckeValueRatioFactors_spec (j : D.LiftIndex) :
    let e := heckeRatioExponent j
    let A := heckeMainIndices D
    let B := heckeRamifiedIndices D
    let p := heckeMainPair j
    let q := heckeRamifiedPair j
    let s := heckeRatioSign
    2 * #A = D.k ∧
      #B = 5 * D.m ∧
      (∀ a ∈ A, (p a).IsMainPair j) ∧
      (∀ b : Σ _ : Option ℤˣ, ℕ, (q b).IsRamified) ∧
      ∀ ϑ : D.Twist, heckeValueProd j ϑ = ϑ.normQ ^ e *
        ((∏ a ∈ A, (p a).ratio ϑ) * ∏ b ∈ B, (q b).ratio ϑ (s b)) ^ 2 * heckeValueProd j 1 := by
  -- The factors of `exchangePair j none` with `7 (m / 2) < z ≤ mainPairPoint` are main pairs; `B`
  -- indexes the remaining factors.
  let B : Finset (Σ _ : Option ℤˣ, ℕ) :=
    univ.sigma fun i ↦ Ioc 0 (i.elim (7 * (D.m / 2)) D.signPoint)
  dsimp only [heckeRatioExponent, heckeMainIndices, heckeRamifiedIndices, heckeMainPair, heckeRamifiedPair, heckeRatioSign]
  refine ⟨?_, ?_, fun z ↦ isMainPair_lowerPoint_exchangePair_none j,
    fun ⟨i, z⟩ ↦ isRamified_lowerPoint_exchangePair j i z, fun ϑ ↦ ?_⟩
  · simp [mainPairPoint, Nat.mul_div_cancel' D.k_even.two_dvd]
  · change #B = 5 * D.m
    have h_card : #B = 7 * (D.m / 2) + (D.m + D.m / 2) := by simp [B, signPoint]
    obtain ⟨m', hm' : D.m = m' + m'⟩ := D.m_even
    omega
  · -- The two products together run over `1 ≤ z ≤ (exchangePair j i).z` for the three `i`.
    have range_eq (i : Option ℤˣ) :
        Icc 1 (exchangePair j i).z = Ioc 0 (i.elim D.mainPairPoint D.signPoint) := by
      cases i <;> rfl
    rw [heckeValueProd_eq_mul_prod_ratio_sq]
    congr 3
    simp only [Finset.prod_sigma, range_eq, mainPairPoint, Fintype.prod_option, Option.elim,
      Option.getD, ← prod_Ioc_consecutive _ zero_le le_self_add]
    ring

/-- Let `θ ι` be `m`-fold twists, one for each prime `p` and isomorphism `ι : ℂ ≃ ℚ̄_p`. Let them
form a regular family (`IsRegularFamily`): the modulus is prime to `p`, the inverse ratios of
`L`-values of ramified pairs have height at most the second cut-off `x₁ = D.x₁`, and the logarithmic
denominators of projections to lifts add up over `p` to at most `denominatorBudget`. Let
`1 ≤ j ≤ m`, and let `heckeValueProd j ϑ` be the product of the Hecke values `lValueProd` of the
three pairs `exchangePair j i`, twisted by `ϑ` or its inverse: the pair made from the character of
the `j`-th lift, and two flat pairs of tame parts `D.chiMLocal ^ (± j)` at the points `m` and
`m / 2`. Then the family over `ι` of the inverse ratios of its value at `(θ ι) ^ j` to its value at
`1` has height (`New.HeightLe`) at most `10 m x₁ + k (mainPairInverseRatioLogError - directionAmount)`.
The proof uses `heckeValueRatioFactors`. -/
theorem heightLe_inv_heckeValueProd_div {θ : PrimePadicIso → D.MFoldTwist}
    (hθ : D.IsRegularFamily θ D.regularRatioLogBound
      D.regularProjectionLogBound D.regularDenominatorBound) (j : D.LiftIndex) :
    HeightLe (10 * D.m * D.x₁ + D.k * (D.mainPairInverseRatioLogError - D.directionAmount))
      fun ι : PrimePadicIso ↦ (heckeValueProd j ((θ ι).powTwist j) / heckeValueProd j 1)⁻¹ := by
  -- A main pair costs `mainPairInverseRatioLogError - directionAmount`, and a ramified pair costs `x₁`.
  have spec := heckeValueRatioFactors_spec j
  set e := heckeRatioExponent j
  set A := heckeMainIndices D
  set B := heckeRamifiedIndices D
  set p := heckeMainPair j
  set q := heckeRamifiedPair j
  set s := heckeRatioSign
  obtain ⟨hA, hB, h_main, h_ram, h_eq⟩ := spec
  have h_height_main : HeightLe (∑ _a ∈ A, (D.mainPairInverseRatioLogError - D.directionAmount))
      (∏ a ∈ A, fun ι ↦ ((p a).ratio ((θ ι).powTwist j))⁻¹) :=
    HeightLe.prod fun a ha ↦ heightLe_inv_ratio hθ j _ (h_main a ha)
  have h_height_ram : HeightLe (∑ _b ∈ B, D.x₁)
      (∏ b ∈ B, fun ι ↦ ((q b).ratio ((θ ι).powTwist j) (s b))⁻¹) :=
    HeightLe.prod fun b _ ↦ (hθ.toHasSmallRatios.height_le j _ _ (h_ram b)).mono
      D.regularRatioLogSumBound_le_x₁ fun _ ↦ le_rfl
  refine hθ.heightLe_of_eq_zpow_mul ((h_height_main.mul h_height_ram).pow 2) (le_of_eq ?_)
    fun ι h_ne ↦ ⟨-e, ?_⟩
  · simp [← hA, hB]
    ring
  · have h_one : heckeValueProd j 1 ≠ 0 := fun h ↦ h_ne (by simp [h])
    rw [h_eq, mul_div_cancel_right₀ _ h_one,
      show ((θ ι).powTwist j).normQ = (θ ι).normQ from rfl]
    simp [mul_pow, mul_comm]

end New.Data

end
