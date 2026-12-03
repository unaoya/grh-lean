module

public import New.LowerBound.CarrierForms.ClassSumExchanges
public import New.NumberTheory.Twists.LValues.LValueRatios
public import New.NumberTheory.Twists.CriticalPairRamification
public import NumberTheory.ProductFormula.PrimePadicIso

/-!
# Factorization of the twisted Hecke value product

The lift character gives an upper interval of main pairs. The other factors come from the
remaining lower interval for the lift and the two signed characters. Their lengths and the
sum of squares of the three endpoints determine the factorization.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

open ProductFormula

noncomputable section

namespace New.Data

open Fintype Finset Rows CriticalPair Exchange AutChar

variable {P : Parameters} {D : Data P}

/-- Let `1 ≤ j ≤ m`, and let `exchangePair j none = (ν_j, z_*)` be the pair made from the character
of the `j`-th lift, of tame part `D.chiMLocal ^ j`, at the point
`z_* = mainPairPoint = 7 (m / 2) + k / 2`, where `m = D.m` and `k = D.r + 1 - m`. For
`7 (m / 2) < z ≤ z_*` the pair `lowerPoint z = (ν_j, z)` is a main pair for `j`. -/
lemma isMainPair_lowerPoint_exchangePair_none (j : D.LiftIndex) {z : ℕ}
    (hz : z ∈ Ioc (7 * (D.m / 2)) D.mainPairPoint) :
      ((exchangePair j none).lowerPoint z).IsMainPair j := by
  set p : D.CriticalPair := (exchangePair j none).lowerPoint z
  have hz_mem : z ∈ Set.Ioc D.m D.r := by grind [mainPairPoint, ten_thousand_le_m]
  have h_lower : 1 ⊔ z ⊓ D.mainPairPoint = z := by grind
  have h_point : p.z = z := h_lower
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

/-- The exponent of the twist modulus norm is the sum of the squares of the three exchange
evaluation points. -/
noncomputable def heckeRatioExponent (j : D.LiftIndex) : ℕ :=
  ∑ i, (exchangePair j i).z ^ 2

/-- The upper interval `7 (m / 2) < z ≤ mainPairPoint` for the lift character. -/
noncomputable def heckeMainIndices (D : Data P) : Finset ℕ :=
  Ioc (7 * (D.m / 2)) D.mainPairPoint

/-- The remaining factors: `1 ≤ z ≤ 7 (m / 2)` for the lift character, and
`1 ≤ z ≤ signPoint s` for the two signed characters. The former name
`heckeRamifiedIndices` referred to the lower factors bounded using ramified pairs. -/
noncomputable def lowerExchangeRatioIndices (D : Data P) : Finset (Σ _ : Option ℤˣ, ℕ) :=
  univ.sigma fun i ↦ Ioc 0 (i.elim (7 * (D.m / 2)) D.signPoint)

/-- The lift character evaluated at `z`; on `heckeMainIndices` this gives a main pair. -/
noncomputable def heckeMainPair (j : D.LiftIndex) : ℕ → D.CriticalPair :=
  (exchangePair j none).lowerPoint

/-- Keep the character of `exchangePair j i` and use its lower point `z`.
The former name `heckeRamifiedPair` referred to its use on the lower ratio indices. -/
noncomputable def exchangePairAtPoint (j : D.LiftIndex) : (Σ _ : Option ℤˣ, ℕ) → D.CriticalPair :=
  fun ⟨i, z⟩ ↦ (exchangePair j i).lowerPoint z

/-- The twist has exponent `1` for the lift character and exponent `i` for a signed character. -/
noncomputable def heckeRatioSign : (Σ _ : Option ℤˣ, ℕ) → ℤˣ :=
  fun ⟨i, _⟩ ↦ i.getD 1

/-- The main interval has length `k / 2`. -/
lemma two_mul_card_heckeMainIndices (D : Data P) : 2 * #(heckeMainIndices D) = D.k := by
  simp [heckeMainIndices, mainPairPoint, Nat.mul_div_cancel' D.k_even.two_dvd]

/-- The remaining intervals have total length `5 m`. -/
lemma card_lowerExchangeRatioIndices (D : Data P) : #(lowerExchangeRatioIndices D) = 5 * D.m := by
  have h_card : #(lowerExchangeRatioIndices D) = 7 * (D.m / 2) + (D.m + D.m / 2) := by
    simp [lowerExchangeRatioIndices, signPoint]
  obtain ⟨m', hm' : D.m = m' + m'⟩ := D.m_even
  omega

/-- The Hecke value product factors into the untwisted value, a power of the twist modulus norm,
and the squares of the ratios from the upper interval and the three remaining intervals. -/
lemma heckeValueRatioFactors_spec (j : D.LiftIndex) :
    2 * #(heckeMainIndices D) = D.k ∧
      #(lowerExchangeRatioIndices D) = 5 * D.m ∧
      (∀ a ∈ heckeMainIndices D, (heckeMainPair j a).IsMainPair j) ∧
      (∀ b : Σ _ : Option ℤˣ, ℕ, (exchangePairAtPoint j b).IsRamified) ∧
      ∀ ϑ : D.Twist, heckeValueProd j ϑ = ϑ.normQ ^ heckeRatioExponent j *
        ((∏ a ∈ heckeMainIndices D, (heckeMainPair j a).ratio ϑ) *
          ∏ b ∈ lowerExchangeRatioIndices D, (exchangePairAtPoint j b).ratio ϑ (heckeRatioSign b)) ^ 2 *
        heckeValueProd j 1 := by
  refine ⟨two_mul_card_heckeMainIndices D, card_lowerExchangeRatioIndices D,
    fun z ↦ isMainPair_lowerPoint_exchangePair_none j,
    fun ⟨i, z⟩ ↦ isRamified_lowerPoint_exchangePair j i z, fun ϑ ↦ ?_⟩
  dsimp only [heckeRatioExponent, heckeMainIndices, lowerExchangeRatioIndices, heckeMainPair,
    exchangePairAtPoint, heckeRatioSign]
  -- The two products together run over `1 ≤ z ≤ (exchangePair j i).z` for the three `i`.
  have range_eq (i : Option ℤˣ) :
      Icc 1 (exchangePair j i).z = Ioc 0 (i.elim D.mainPairPoint D.signPoint) := by
    cases i <;> rfl
  rw [heckeValueProd_eq_mul_prod_ratio_sq]
  congr 3
  simp only [Finset.prod_sigma, range_eq, mainPairPoint, Fintype.prod_option, Option.elim,
    Option.getD, ← prod_Ioc_consecutive _ zero_le le_self_add]
  ring

/-- Square the product of the main-pair reciprocals `G a ϑ` and the reciprocals of
the signed ramified ratios. Multiply by `((ϑ.normQ : ℂ) ^ heckeRatioExponent j)⁻¹`. -/
noncomputable def normalizedHeckeValueReciprocal (j : D.LiftIndex)
    (G : ↥(heckeMainIndices D) → D.Twist → ℂ) (ϑ : D.Twist) : ℂ :=
  ((ϑ.normQ : ℂ) ^ heckeRatioExponent j)⁻¹ *
    ((∏ a ∈ (heckeMainIndices D).attach, G a ϑ) *
      ∏ b ∈ lowerExchangeRatioIndices D, ((exchangePairAtPoint j b).ratio ϑ (heckeRatioSign b))⁻¹) ^ 2

private lemma criticalPair_ratio_trivial (p : D.CriticalPair) (u : ℤˣ) :
    p.ratio (1 : D.Twist).toTameChar u = 1 := by
  have h_ne : p.character⁻¹.L {w : FinPlace D.E | D.IsChosen w} p.z ≠ 0 :=
    p.hasWeight.inv.L_ne_zero D.finite_isChosen (neg_ne_zero.2 p.neg_negWeight_ne_zero) p.one_le_cast_z
  simp [CriticalPair.ratio, AutChar.lValueNormRatio, toAutChar_one_and_toTwist_one_and_Q_one, h_ne]

/-- At the trivial twist only the supplied main-pair values remain. -/
lemma normalizedHeckeValueReciprocal_one (j : D.LiftIndex)
    (G : ↥(heckeMainIndices D) → D.Twist → ℂ) :
    normalizedHeckeValueReciprocal j G 1 = (∏ a ∈ (heckeMainIndices D).attach, G a 1) ^ 2 := by
  simp [normalizedHeckeValueReciprocal, TameChar.normQ, toAutChar_one_and_toTwist_one_and_Q_one,
    criticalPair_ratio_trivial]

/-- The normalized reciprocal times the Hecke value has the same value at every twist. -/
lemma normalizedHeckeValueReciprocal_mul_heckeValueProd (j : D.LiftIndex)
    (G : ↥(heckeMainIndices D) → D.Twist → ℂ)
    (hG : ∀ (a : ↥(heckeMainIndices D)) (ϑ : D.Twist),
      G a ϑ * (heckeMainPair j a).ratio ϑ = G a 1) (ϑ : D.Twist) :
    normalizedHeckeValueReciprocal j G ϑ * heckeValueProd j ϑ =
      (∏ a ∈ (heckeMainIndices D).attach, G a 1) ^ 2 * heckeValueProd j 1 := by
  let s := heckeMainIndices D
  let r := lowerExchangeRatioIndices D
  let R (b : Σ _ : Option ℤˣ, ℕ) := (exchangePairAtPoint j b).ratio ϑ (heckeRatioSign b)
  have hM : (∏ a ∈ s.attach, G a ϑ) * (∏ a ∈ s, (heckeMainPair j a).ratio ϑ) =
      ∏ a ∈ s.attach, G a 1 := by
    calc _ = ∏ a ∈ s.attach, G a ϑ * (heckeMainPair j a).ratio ϑ := by
          rw [prod_mul_distrib, s.prod_attach (fun a : ℕ ↦ (heckeMainPair j a).ratio ϑ)]
      _ = _ := prod_congr rfl fun a _ ↦ hG a ϑ
  have hR : (∏ b ∈ r, R b) ≠ 0 := prod_ne_zero_iff.2 fun b _ ↦
    (exchangePairAtPoint j b).ratio_ne_zero ϑ (heckeRatioSign b)
  have hQ : (ϑ.normQ : ℂ) ≠ 0 := by simp [TameChar.normQ, Finset.prod_eq_zero_iff]
  have h_comb : (∏ a ∈ s.attach, G a ϑ) * (∏ b ∈ r, R b)⁻¹ *
      ((∏ a ∈ s, (heckeMainPair j a).ratio ϑ) * ∏ b ∈ r, R b) = ∏ a ∈ s.attach, G a 1 := by
    rw [← hM]
    field_simp
  have h_pow : ((ϑ.normQ : ℂ) ^ heckeRatioExponent j) ≠ 0 := pow_ne_zero _ hQ
  rw [normalizedHeckeValueReciprocal, (heckeValueRatioFactors_spec j).2.2.2.2 ϑ, prod_inv_distrib]
  calc _ = (((ϑ.normQ : ℂ) ^ heckeRatioExponent j)⁻¹ *
        (ϑ.normQ : ℂ) ^ heckeRatioExponent j) *
        (((∏ a ∈ s.attach, G a ϑ) * (∏ b ∈ r, R b)⁻¹) ^ 2 *
          ((∏ a ∈ s, (heckeMainPair j a).ratio ϑ) * ∏ b ∈ r, R b) ^ 2) *
        heckeValueProd j 1 := by ac_rfl
    _ = _ := by rw [inv_mul_cancel₀ h_pow, one_mul, ← mul_pow, h_comb]

/-- The trivial-twist value has an archimedean bound from the main factors alone. -/
lemma norm_map_normalizedHeckeValueReciprocal_one_le (j : D.LiftIndex)
    {G : ↥(heckeMainIndices D) → D.Twist → ℂ} {α : ℝ} (σ : ℂ ≃+* ℂ)
    (hG : ∀ a : ↥(heckeMainIndices D), ‖σ (G a 1)‖ ≤ Real.exp α) :
    ‖σ (normalizedHeckeValueReciprocal j G 1)‖ ≤ Real.exp (D.k * α) := by
  rw [normalizedHeckeValueReciprocal_one, map_pow, norm_pow, map_prod, norm_prod]
  calc _ ≤ (∏ _a ∈ (heckeMainIndices D).attach, Real.exp α) ^ 2 := by
          gcongr with a
          exact hG a
    _ = _ := by
      rw [prod_const, Finset.card_attach, ← pow_mul, mul_comm _ 2, two_mul_card_heckeMainIndices,
        ← Real.exp_nat_mul]

/-- The local norm is bounded at one twist of coprime modulus, with separate bounds
for the main-pair factors and the ramified factors. -/
lemma norm_padic_normalizedHeckeValueReciprocal_le (j : D.LiftIndex)
    {G : ↥(heckeMainIndices D) → D.Twist → ℂ} (ι : PrimePadicIso)
    (ϑ : D.Twist) (hϑ : (ι.prime : ℕ).Coprime ϑ.normQ) {a ρ : ℝ}
    (hG : ∀ b : ↥(heckeMainIndices D), ‖ι.iso (G b ϑ)‖ ≤ Real.exp a)
    (h_ram : ∀ b ∈ lowerExchangeRatioIndices D,
      ‖ι.iso ((exchangePairAtPoint j b).ratio ϑ (heckeRatioSign b))⁻¹‖ ≤ Real.exp ρ) :
    ‖ι.iso (normalizedHeckeValueReciprocal j G ϑ)‖ ≤ Real.exp (D.k * a + 10 * D.m * ρ) := by
  have h_unit : ‖ι.iso ((ϑ.normQ : ℂ) ^ heckeRatioExponent j)⁻¹‖ = 1 := by
    simp only [map_inv₀, map_pow, map_natCast, norm_inv, norm_pow, hϑ.norm_natCast_eq_one, one_pow, inv_one]
  have h_main : ‖ι.iso (∏ b ∈ (heckeMainIndices D).attach, G b ϑ)‖ ≤
      Real.exp a ^ #(heckeMainIndices D) := by
    rw [map_prod, norm_prod, ← Finset.card_attach (s := heckeMainIndices D), ← prod_const]
    exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun b _ ↦ hG b
  have h_other : ‖ι.iso (∏ b ∈ lowerExchangeRatioIndices D,
        ((exchangePairAtPoint j b).ratio ϑ (heckeRatioSign b))⁻¹)‖ ≤
      Real.exp ρ ^ #(lowerExchangeRatioIndices D) := by
    rw [map_prod, norm_prod, ← prod_const]
    exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) h_ram
  rw [normalizedHeckeValueReciprocal, map_mul, norm_mul, h_unit, one_mul, map_pow, norm_pow,
    map_mul, norm_mul]
  calc _ ≤ (Real.exp a ^ #(heckeMainIndices D) * Real.exp ρ ^ #(lowerExchangeRatioIndices D)) ^ 2 := by
        gcongr
    _ = _ := by
      have h_main_card : (2 : ℝ) * #(heckeMainIndices D) = D.k :=
        by exact_mod_cast two_mul_card_heckeMainIndices D
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul,
        card_lowerExchangeRatioIndices]
      congr 1
      push_cast
      linear_combination a * h_main_card

end New.Data

end
