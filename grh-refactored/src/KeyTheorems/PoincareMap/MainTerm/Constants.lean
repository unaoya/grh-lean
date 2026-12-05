module

public import KeyTheorems.PoincareMap.MainTerm.SiegelStep.Gram
public import KeyTheorems.PoincareMap.MainTerm.GlobalSieve
public import NumberTheory.NumberFields.General.NumberTheory.RootDiscriminant

/-!
# Constants in the main-term bound

The sieve constants and the constants from the Siegel estimate give the main-term error factor.

## Relation to the literature

Source: new. Constants of the main-term bound of the Poincaré map estimate, set up for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open PoincareMap

section MainTermEstimate

open MeasureTheory Real Finset Matrix Filter Fintype RingHom Complex

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}

/-- With `f` the number of infinite places, the factor `(1 + S.b⁻¹ ^ 10) ^ f` of the sieve is at
most `1 + S.b⁻¹ ^ 9`, because `f ≤ S.b / 1000` by the hypothesis `S.HasLevelAndSizeBounds`. -/
lemma one_add_inv_pow_ten_pow_le [S.HasLevelAndSizeBounds] :
    (1 + S.b⁻¹ ^ 10) ^ Core.numInfPlaces E ≤ 1 + S.b⁻¹ ^ 9 := by
  have hb_one : 1 ≤ S.b := le_trans (by norm_num) S.thousand_le_b
  set u : ℝ := S.b⁻¹ ^ 9 / 1000 with hu_def
  have hu : 0 ≤ u := by positivity
  have h_le_one : S.b⁻¹ ^ 9 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hb_one)
  have h_exp : |rexp u - 1| ≤ 2 * |u| := abs_exp_sub_one_le (abs_le.2 ⟨by linarith, by linarith⟩)
  calc (1 + S.b⁻¹ ^ 10) ^ Core.numInfPlaces E
      ≤ rexp (S.b⁻¹ ^ 10) ^ Core.numInfPlaces E := by grw [add_comm, add_one_le_exp]
    _ = rexp (Core.numInfPlaces E * S.b⁻¹ ^ 10) := (Real.exp_nat_mul _ _).symm
    _ ≤ rexp (S.b / 1000 * S.b⁻¹ ^ 10) := by grw [S.numInfPlaces_le_div]
    _ = rexp u := by simp [u, field]
    _ ≤ 1 + S.b⁻¹ ^ 9 := by linarith [le_abs_self (rexp u - 1), abs_of_nonneg hu]

/-- For `0 ≤ u ≤ 1 / 1000` one has `(1 + u⁶) ((1 + u⁹)² (1 + u⁶) + u¹⁰) ≤ 1 + u⁴`. With `u = b⁻¹`
this collects the error factors in `sieve_constant_le`. -/
lemma one_add_pow_six_mul_add_pow_ten_le_one_add_pow_four {u : ℝ} (hu : 0 ≤ u)
    (hu_le : u ≤ 1 / 1000) :
    (1 + u ^ 6) * ((1 + u ^ 9) * (1 + u ^ 9) * (1 + u ^ 6) + u ^ 10) ≤ 1 + u ^ 4 := by
  -- All powers on the left are at most `s = u ^ 4 / 100`.
  have hu_one : u ≤ 1 := by linarith
  set s : ℝ := u ^ 4 / 100 with hs_def
  have hs : 0 ≤ s := by positivity
  have hs_one : s ≤ 1 := by linarith [pow_le_one₀ hu hu_one (n := 4)]
  have h_six : u ^ 6 ≤ s := by
    have h_sq : u ^ 2 ≤ 1 / 100 := by nlinarith
    calc u ^ 6 = u ^ 4 * u ^ 2 := by ring
      _ ≤ u ^ 4 * (1 / 100) := by gcongr
      _ = s := by ring
  have h_nine : u ^ 9 ≤ s := (pow_le_pow_of_le_one hu hu_one (by norm_num)).trans h_six
  have h_ten : u ^ 10 ≤ s := (pow_le_pow_of_le_one hu hu_one (by norm_num)).trans h_six
  calc
    _ ≤ (1 + s) * ((1 + s) * (1 + s) * (1 + s) + s) := by gcongr
    _ = 1 + s * (5 + 7 * s + 4 * s ^ 2 + s ^ 3) := by ring
    _ ≤ 1 + s * (5 + 7 * 1 + 4 * 1 ^ 2 + 1 ^ 3) := by gcongr
    _ ≤ 1 + u ^ 4 := by linarith

/-- Assume `S.HasLevelAndSizeBounds` and `𝔰.k = kPred + 1`. The product of the Poisson summation constants
`S.poissonConst i` over `i < 𝔰.n` is `S.frameScaleProductOverBesselCard kPred ^ 2` times
`volÔ E ^ 𝔰.n (dim / Λ) ^ 2 / c_G ^ f`, where `dim = Fintype.card S.BesselCoord` is the number of
Bessel coordinates, `Λ = S.frameScaleProd`, `c_G = 𝔰.openCellConst` and `f` is the number of
infinite places. -/
lemma prod_poissonConst_eq [S.HasLevelAndSizeBounds] {kPred : ℕ} (hk : 𝔰.k = kPred + 1) :
    ∏ i ∈ Finset.range 𝔰.n, S.poissonConst i =
      S.frameScaleProductOverBesselCard kPred ^ 2 *
        (volÔ E ^ 𝔰.n * (Fintype.card S.BesselCoord / S.frameScaleProd) ^ 2 /
          𝔰.openCellConst ^ Core.numInfPlaces E) := by
  have h_scale (v : NumberField.InfinitePlace E) (a : ℕ) : S.frameScaleSq v a ≠ 0 :=
    (S.frameScaleSq_pos v a).ne'
  have h_cell : 𝔰.openCellConst ≠ 0 := 𝔰.openCellConst_pos.ne'
  -- one factor `S.frameScaleSq v a` splits off each power in `S.frameScaleProd`
  have h_prod : S.frameScaleProd =
      (∏ v : NumberField.InfinitePlace E, ∏ a : Fin 𝔰.n,
        S.frameScaleSq v a ^ (kPred + 2 * a.rev)) *
        ∏ a : Fin 𝔰.n, ∏ v : NumberField.InfinitePlace E, S.frameScaleSq v a := by
    rw [Finset.prod_comm (s := univ) (t := univ) (f := fun (a : Fin 𝔰.n) v ↦ S.frameScaleSq v a)]
    simp only [frameScaleProd, hk, ← prod_mul_distrib, ← pow_succ, Fin.val_rev, Nat.succ_sub_succ,
      add_right_comm kPred 1]
  simp only [poissonConst, frameScaleProductOverBesselCard, prod_range, prod_div_distrib, prod_const, card_univ,
    card_range, prod_mul_distrib, prod_pow, h_prod, div_pow, mul_pow, ← pow_mul, mul_comm _ 2]
  rw [pow_mul √𝔰.openCellConst, sq_sqrt 𝔰.openCellConst_pos.le]
  field [prod_eq_zero_iff, h_scale]

-- Keeps definitional checks from unfolding the finite sums.
/-- The error is measured against the identity second moment. Let `f` be the number of infinite
places, `n = 𝔰.n = ϱ + 1` the number of frame vectors, `k = 𝔰.k` and `dim` the number of Bessel
coordinates. The left side has three factors: the constant `scaledSiegelConst` of Siegel's step; the
quotient `vol(Ô) ^ n (dim / Λ)² / c_G ^ f` of the constants of Poisson summation by the squared
normalising constant, where `Λ = frameScaleProd` is a product of powers of the squared scales of the
frame vectors and `c_G = openCellConst = vol U(k)² / (vol U(k + 2ϱ + 1) vol U(k - 1))`; and
`archimedeanDecayFactor`, the product over the infinite places `v` of a volume ratio of the shape times
`(|κ_v| ^ (2ϱ + 1) / (M N)) ^ (k - n⁷)` with `κ_v = S.realM v`. It is at most `b ^ (n⁹ f)` times
`dim * identitySecondMoment * unipotentCovolume²`. Here `identitySecondMoment` is the order of the
reduction of the Bessel subgroup times the number of classes times `dim`. -/
lemma scaledSiegelConst_mul_archimedeanDecayFactor_le [S.HasLevelAndSizeBounds] :
    S.scaledSiegelConst * (volÔ E ^ 𝔰.n * (Fintype.card S.BesselCoord / S.frameScaleProd) ^ 2 /
        𝔰.openCellConst ^ Core.numInfPlaces E) * S.archimedeanDecayFactor ≤
      S.b ^ (𝔰.n ^ 9 * Core.numInfPlaces E) *
        (Fintype.card S.BesselCoord * S.identitySecondMoment * S.unipotentCovolume ^ 2) := by
  -- Apart from the common factor `c`, both sides are `f`-th powers, of `A` and of `b ^ n⁹ * B`.
  have hb : 1 ≤ S.b := S.one_le_b
  have hM : (1 : ℝ) ≤ S.M := mod_cast one_le_two.trans two_le_M
  have hN : (1 : ℝ) ≤ S.N := mod_cast S.N_prime.pos
  obtain ⟨s, hs, hs_sq⟩ : ∃ s : ℝ, 1 ≤ s ∧ NumberField.rootDiscr E = s ^ 2 :=
    ⟨√(NumberField.rootDiscr E), Real.one_le_sqrt.2 (one_le_rootDiscr E),
      (sq_sqrt (rootDiscr_pos E).le).symm⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 𝔰.k = 𝔰.n ^ 7 + K := exists_add_of_le (by
    grw [← S.pow_le_k, Nat.pow_le_pow_right 𝔰.ϱ.succ_pos (by norm_num : 7 ≤ 9)]
    lia)
  -- `Q ^ f` is the product of the `|κ_v|` and `x` the base of the decay at one place. The power
  -- `S.M ^ D` is an explicit factor of `A`, and its square is a factor of `B`.
  let Q : ℝ := S.M * s ^ 2 / (2 * π)
  let x : ℝ := Q ^ (2 * 𝔰.ϱ + 1) / (S.M * S.N)
  let D : ℕ := 𝔰.ϱ * (2 * 𝔰.k + 2 * 𝔰.ϱ + 1)
  let A : ℝ := S.M ^ D * (π ^ 𝔰.k / (𝔰.k - 1).factorial / S.N ^ 𝔰.k * s * (2 / s ^ 2) ^ 𝔰.k) *
    ((2 / s ^ 2) ^ 𝔰.n / 𝔰.openCellConst) * (𝔰.scaledVolumeRatio * x ^ K)
  let B : ℝ := (S.M ^ D / S.N ^ 𝔰.k * (s ^ 2 / 2) ^ (𝔰.ϱ * (𝔰.k + 𝔰.ϱ)) * s ^ 𝔰.ϱ) ^ 2
  let c : ℝ := Nat.card (S.reducedImage besselS) * card S.Classes *
    (card S.BesselCoord / S.frameScaleProd) ^ 2
  have h_kappa : ∏ v, |S.realM v| = Q ^ Core.numInfPlaces E := by rw [prod_abs_realM, hs_sq]
  have h_disc : √√|(NumberField.discr E : ℝ)| = s ^ Core.numInfPlaces E := by
    rw [abs_discr_eq_rootDiscr_pow, sqrt_sq (pow_pos (rootDiscr_pos E) _).le, hs_sq,
      pow_right_comm, sqrt_sq (by positivity)]
  have h_vol : (volÔ E : ℝ) = (2 / s ^ 2) ^ Core.numInfPlaces E := by
    rw [volÔ_eq, hs_sq, ← inv_pow, inv_div]
  have h_left : S.scaledSiegelConst * (volÔ E ^ 𝔰.n * (card S.BesselCoord / S.frameScaleProd) ^ 2 /
      𝔰.openCellConst ^ Core.numInfPlaces E) * S.archimedeanDecayFactor = c * A ^ Core.numInfPlaces E := by
    rw [scaledSiegelConst, unipotentOrder, Nat.cast_pow]
    simp only [siegelConst, archimedeanDecayFactor, show 𝔰.k - 𝔰.n ^ 7 = K by lia, prod_mul_distrib, prod_pow,
      prod_div_distrib, prod_const, card_univ, h_kappa, h_disc, h_vol, A, c, x, D, mul_pow, div_pow]
    ring
  have h_right : card S.BesselCoord * S.identitySecondMoment * S.unipotentCovolume ^ 2 =
      c * B ^ Core.numInfPlaces E := by
    have h_sum : ∑ a ∈ range 𝔰.ϱ, (a + (𝔰.k + 1) + a) = 𝔰.ϱ * (𝔰.k + 𝔰.ϱ) := by
      induction 𝔰.ϱ with
      | zero => simp
      | succ n ih => grind [sum_range_succ]
    simp only [identitySecondMoment, sourceDim, unipotentCovolume, h_sum, h_disc, h_vol,
      Nat.cast_mul, B, c, D, mul_pow, div_pow, div_div_eq_mul_div]
    ring
  -- At one place, `A` is `B` times factors that do not depend on `k`.
  have hQ : 1 ≤ Q :=
    (one_le_pow_iff_of_nonneg (by positivity) Fintype.card_ne_zero).1
      ((Finset.one_le_prod₀ fun v _ ↦ S.one_le_abs_realM v).trans_eq h_kappa)
  have h_place : A = B * ((2 / s ^ 2) ^ (𝔰.n + 2 * 𝔰.ϱ ^ 2) * (s / s ^ (2 * 𝔰.ϱ)) /
      (2 * S.M ^ (𝔰.ϱ * (2 * 𝔰.ϱ + 1))) * x⁻¹ ^ 𝔰.n ^ 7) := by
    have h_x : x ^ K = x ^ 𝔰.k * x⁻¹ ^ 𝔰.n ^ 7 := by
      simp [hK, pow_add, field]
    simp only [A, B, h_x]
    generalize x⁻¹ ^ 𝔰.n ^ 7 = y
    simp only [x, Q, D, Shape.openCellConst, Shape.scaledVolumeRatio, sphereDensity, one_pow,
      mul_pow, div_pow]
    field_simp [(volU_pos _).ne']
    ring
  -- Those factors are at most `b ^ n⁹`: `2 / s²` is at most `b`, `s / s^(2ϱ)` at most `1` and
  -- `x⁻¹` at most a power of `b`.
  have h_factor : (2 / s ^ 2) ^ (𝔰.n + 2 * 𝔰.ϱ ^ 2) * (s / s ^ (2 * 𝔰.ϱ)) /
      (2 * S.M ^ (𝔰.ϱ * (2 * 𝔰.ϱ + 1))) * x⁻¹ ^ 𝔰.n ^ 7 ≤ S.b ^ 𝔰.n ^ 9 := by
    have h_two : 2 / s ^ 2 ≤ S.b := (div_le_self zero_le_two (one_le_pow₀ hs)).trans two_le_b
    have h_s : s / s ^ (2 * 𝔰.ϱ) ≤ 1 :=
      div_le_one_of_le₀ (le_self_pow₀ hs (by grind [S.ten_pow_five_le_varrho])) (by positivity)
    have h_inv : x⁻¹ ≤ S.b ^ 23 * S.b ^ (60 * 𝔰.n) := by
      grw [inv_div, div_le_self (by positivity) (one_le_pow₀ hQ), S.M_le_b_pow, S.N_le]
    grw [div_le_self (by positivity) (by bound), h_two, h_s, h_inv, mul_one, ← pow_add, ← pow_mul,
      ← pow_add]
    refine pow_le_pow_right₀ hb ?_
    obtain ⟨m, hm⟩ : ∃ m : ℕ, 𝔰.ϱ = 10 ^ 5 + m := exists_add_of_le S.ten_pow_five_le_varrho
    simp only [Shape.n, hm]
    lia
  rw [h_left, h_right, pow_mul, mul_left_comm, ← mul_pow, h_place, mul_comm B]
  gcongr

/-- Let `S` be admissible with size parameter `b`, `kPred = 𝔰.k - 1`, and let the number `numSieved`
of places at which vectors are fixed be at most `f`, the number of infinite places. The theorem
`sieve` bounds a sum of last entry densities over pairs of heads by `(∏ i, poissonConst i) * ((∏ v,
(1 + b⁻¹⁰) / deg v) * m + ε)`. Here `poissonConst i`, the constant of Poisson summation in entry
`i`, is vol(Ô) over the Jacobian of the scaling at the infinite places; `deg v` is the degree of the
Bessel system at `v`; `m` bounds the mass at the finite places; and
`ε = b^(2403 𝔰.n⁹ f) * archimedeanDecayFactor` is the error factor. Here
`archimedeanDecayFactor` is the product of the constants in
the decay at the infinite places. For `m = (1 + b⁻⁶) / b^(6 𝔰.k numSieved)`, this bound times the
constant `(1 + b⁻⁶) * scaledSiegelConst` of Siegel's step is at most `r² (1 + b⁻⁴) b^(-6 𝔰.k
numSieved) * mainSecondMoment * unipotentCovolume²`, where `r = S.frameScaleProductOverBesselCard kPred` and
`mainSecondMoment = sourceDim² / ((∏ v, deg v) * mass)`, with the mass of the genus of the standard
Hermitian lattice of rank `𝔰.r`. -/
lemma sieve_constant_le [S.HasLevelAndSizeBounds] {kPred numSieved : ℕ} (hk : 𝔰.k = kPred + 1)
    (h_numSieved : numSieved ≤ Core.numInfPlaces E) :
    (1 + S.b⁻¹ ^ 6) * S.scaledSiegelConst *
        ((∏ i ∈ Finset.range 𝔰.n, S.poissonConst i) *
          ((∏ v : NumberField.InfinitePlace E, (1 + S.b⁻¹ ^ 10) / (S.besselSystem v).deg) *
              ((1 + S.b⁻¹ ^ 6) / (S.b ^ (6 * 𝔰.k)) ^ numSieved) +
            S.b ^ (2403 * 𝔰.n ^ 9 * Core.numInfPlaces E) * S.archimedeanDecayFactor)) ≤
      S.frameScaleProductOverBesselCard kPred ^ 2 *
        ((1 + (S.b ^ 4)⁻¹) * (S.b ^ (6 * 𝔰.k))⁻¹ ^ numSieved * S.mainSecondMoment *
          S.unipotentCovolume ^ 2) := by
  have hb : 1 ≤ S.b := S.one_le_b
  have h_main : 0 ≤ S.mainSecondMoment := mainSecondMoment_nonneg
  have h_id : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  have h_deg : 0 < S.besselDegree := S.besselDegree_pos
  have h_cell : 0 < 𝔰.openCellConst := 𝔰.openCellConst_pos
  rw [prod_poissonConst_eq hk]
  set f : ℕ := Core.numInfPlaces E
  set r : ℝ := S.frameScaleProductOverBesselCard kPred
  set w : ℝ := volÔ E ^ 𝔰.n * (card S.BesselCoord / S.frameScaleProd) ^ 2 / 𝔰.openCellConst ^ f
  set y : ℝ := (S.b ^ (6 * 𝔰.k))⁻¹ ^ numSieved * S.mainSecondMoment * S.unipotentCovolume ^ 2
  -- The masses: the constants make up the main second moment.
  have h_const : S.scaledSiegelConst * w ≤
      (1 + S.b⁻¹ ^ 9) * S.mainSecondMoment * S.besselDegree * S.unipotentCovolume ^ 2 := by
    have h_scale : 0 < S.frameScaleProd :=
      prod_pos fun v _ ↦ prod_pos fun a _ ↦ pow_pos (S.frameScaleSq_pos v a) _
    grw [HasLevelAndSizeBounds.scaledSiegelConst_le]
    refine le_of_eq ?_
    simp only [w, f]
    field_simp [volÔ_ne_zero (E := E)]
  have h_mass : S.scaledSiegelConst * w * ((∏ v, (1 + S.b⁻¹ ^ 10) / (S.besselSystem v).deg) *
      ((1 + S.b⁻¹ ^ 6) / (S.b ^ (6 * 𝔰.k)) ^ numSieved)) ≤
        (1 + S.b⁻¹ ^ 9) * (1 + S.b⁻¹ ^ 10) ^ f * (1 + S.b⁻¹ ^ 6) * y := by
    grw [prod_div_distrib, prod_const, card_univ, ← besselDegree, h_const]
    refine le_of_eq ?_
    simp only [y, f, inv_pow (S.b ^ (6 * 𝔰.k))]
    field_simp
  let decayFactor := S.b ^ (2403 * 𝔰.n ^ 9 * f) * S.b ^ (𝔰.n ^ 9 * f)
  have h_error : S.scaledSiegelConst * w * (S.b ^ (2403 * 𝔰.n ^ 9 * f) * S.archimedeanDecayFactor) ≤
      decayFactor * (card S.BesselCoord * S.identitySecondMoment * S.unipotentCovolume ^ 2) := by
    calc
      _ = S.b ^ (2403 * 𝔰.n ^ 9 * f) * (S.scaledSiegelConst * w * S.archimedeanDecayFactor) := by ring
      _ ≤ S.b ^ (2403 * 𝔰.n ^ 9 * f) * (S.b ^ (𝔰.n ^ 9 * f) *
          (card S.BesselCoord * S.identitySecondMoment * S.unipotentCovolume ^ 2)) := by
        grw [scaledSiegelConst_mul_archimedeanDecayFactor_le]
      _ = _ := by dsimp only [decayFactor]; ring
  calc
    _ = r ^ 2 * ((1 + S.b⁻¹ ^ 6) *
        (S.scaledSiegelConst * w * ((∏ v, (1 + S.b⁻¹ ^ 10) / (S.besselSystem v).deg) *
          ((1 + S.b⁻¹ ^ 6) / (S.b ^ (6 * 𝔰.k)) ^ numSieved)) +
        S.scaledSiegelConst * w * (S.b ^ (2403 * 𝔰.n ^ 9 * f) * S.archimedeanDecayFactor))) := by ring
    _ ≤ r ^ 2 * ((1 + S.b⁻¹ ^ 6) *
        ((1 + S.b⁻¹ ^ 9) * (1 + S.b⁻¹ ^ 10) ^ f * (1 + S.b⁻¹ ^ 6) * y +
          decayFactor * (card S.BesselCoord * S.identitySecondMoment * S.unipotentCovolume ^ 2))) := by
      grw [h_mass, h_error]
    _ ≤ r ^ 2 * ((1 + S.b⁻¹ ^ 6) *
        ((1 + S.b⁻¹ ^ 9) * (1 + S.b⁻¹ ^ 9) * (1 + S.b⁻¹ ^ 6) + S.b⁻¹ ^ 10) * y) := by
      -- Express the errors as fractions of the main term at the final comparison.
      have h_exp : 2403 * 𝔰.n ^ 9 * f + 𝔰.n ^ 9 * f + 2 * 𝔰.k * f + (10 + 6 * 𝔰.k * numSieved) ≤
          11 * (𝔰.k * f) := by
        have h_rank : 512000 * 𝔰.n ^ 9 ≤ 𝔰.k := S.pow_le_k.trans_eq' (by ring)
        have h_nf : 0 < 𝔰.n ^ 9 * f := Nat.mul_pos (by positivity) Fintype.card_pos
        linarith [Nat.mul_le_mul_right f h_rank, Nat.mul_le_mul_left 𝔰.k h_numSieved]
      have h_error_le : decayFactor * (card S.BesselCoord * S.identitySecondMoment *
          S.unipotentCovolume ^ 2) ≤ S.b⁻¹ ^ 10 * y := by
        calc
          _ ≤ decayFactor * (S.b ^ (2 * 𝔰.k * f) * S.identitySecondMoment * S.unipotentCovolume ^ 2) :=
            by grw [HasLevelAndSizeBounds.card_besselCoord_le]
          _ = S.b ^ (2403 * 𝔰.n ^ 9 * f + 𝔰.n ^ 9 * f + 2 * 𝔰.k * f + (10 + 6 * 𝔰.k * numSieved)) *
              S.identitySecondMoment *
              (S.b⁻¹ ^ 10 * (S.b ^ (6 * 𝔰.k))⁻¹ ^ numSieved * S.unipotentCovolume ^ 2) := by
            simp only [decayFactor, pow_add, inv_pow, ← pow_mul]
            field_simp
          _ ≤ S.mainSecondMoment *
              (S.b⁻¹ ^ 10 * (S.b ^ (6 * 𝔰.k))⁻¹ ^ numSieved * S.unipotentCovolume ^ 2) := by
            grw [S.pow_mul_identitySecondMoment_le_mainSecondMoment h_exp]
          _ = _ := by ring
      grw [one_add_inv_pow_ten_pow_le, h_error_le]
      exact le_of_eq (by ring)
    _ ≤ r ^ 2 * ((1 + S.b⁻¹ ^ 4) * y) := by
      grw [one_add_pow_six_mul_add_pow_ten_le_one_add_pow_four (by positivity)
        (by simpa using inv_anti₀ (by simp) S.thousand_le_b)]
    _ = _ := by ring

/-- The square of the normalising constant is positive. -/
lemma frameScaleProductOverBesselCard_sq_pos [S.HasLevelAndSizeBounds] (kPred : ℕ) :
    0 < S.frameScaleProductOverBesselCard kPred ^ 2 := by
  have h_prod : 0 < ∏ v : NumberField.InfinitePlace E,
      √𝔰.openCellConst * ∏ a : Fin 𝔰.n, S.frameScaleSq v a ^ (kPred + 2 * a.rev) :=
    prod_pos fun v _ ↦ mul_pos (Real.sqrt_pos.2 𝔰.openCellConst_pos)
      (prod_pos fun a _ ↦ pow_pos (S.frameScaleSq_pos v a) _)
  unfold frameScaleProductOverBesselCard
  positivity

end PoincareMap.BesselSeriesData

end MainTermEstimate
