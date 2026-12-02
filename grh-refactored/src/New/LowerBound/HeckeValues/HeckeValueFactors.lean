module

public import New.LowerBound.CarrierForms.ClassSumExchanges
public import New.NumberTheory.LValues.TwistRatio.LValueRatios
public import New.NumberTheory.Fields.ChosenPlaces.CriticalPairRamification

/-!
# Factorization of the twisted Hecke value product

The lift character gives an upper interval of main pairs. The other factors come from the
remaining lower interval for the lift and the two signed characters. Their lengths and the
sum of squares of the three endpoints determine the factorization.
-/

@[expose] public section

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

/-- The remaining factors: `1 ≤ z ≤ 7 (m / 2)` for the lift character,
and `1 ≤ z ≤ signPoint s` for the two signed characters. -/
noncomputable def heckeRamifiedIndices (D : Data P) : Finset (Σ _ : Option ℤˣ, ℕ) :=
  univ.sigma fun i ↦ Ioc 0 (i.elim (7 * (D.m / 2)) D.signPoint)

/-- The lift character evaluated at `z`; on `heckeMainIndices` this gives a main pair. -/
noncomputable def heckeMainPair (j : D.LiftIndex) : ℕ → D.CriticalPair :=
  (exchangePair j none).lowerPoint

/-- Keep the character indexed by `i` and use its lower point `z`.
The designation refers to the factors indexed by `heckeRamifiedIndices`. -/
noncomputable def heckeRamifiedPair (j : D.LiftIndex) : (Σ _ : Option ℤˣ, ℕ) → D.CriticalPair :=
  fun ⟨i, z⟩ ↦ (exchangePair j i).lowerPoint z

/-- The twist has exponent `1` for the lift character and exponent `i` for a signed character. -/
noncomputable def heckeRatioSign : (Σ _ : Option ℤˣ, ℕ) → ℤˣ :=
  fun ⟨i, _⟩ ↦ i.getD 1

/-- The main interval has length `k / 2`. -/
lemma two_mul_card_heckeMainIndices (D : Data P) : 2 * #(heckeMainIndices D) = D.k := by
  simp [heckeMainIndices, mainPairPoint, Nat.mul_div_cancel' D.k_even.two_dvd]

/-- The remaining intervals have total length `5 m`. -/
lemma card_heckeRamifiedIndices (D : Data P) : #(heckeRamifiedIndices D) = 5 * D.m := by
  have h_card : #(heckeRamifiedIndices D) = 7 * (D.m / 2) + (D.m + D.m / 2) := by
    simp [heckeRamifiedIndices, signPoint]
  obtain ⟨m', hm' : D.m = m' + m'⟩ := D.m_even
  omega

/-- The Hecke value product factors into the untwisted value, a power of the twist modulus norm,
and the squares of the ratios from the upper interval and the three remaining intervals. -/
lemma heckeValueRatioFactors_spec (j : D.LiftIndex) :
    2 * #(heckeMainIndices D) = D.k ∧
      #(heckeRamifiedIndices D) = 5 * D.m ∧
      (∀ a ∈ heckeMainIndices D, (heckeMainPair j a).IsMainPair j) ∧
      (∀ b : Σ _ : Option ℤˣ, ℕ, (heckeRamifiedPair j b).IsRamified) ∧
      ∀ ϑ : D.Twist, heckeValueProd j ϑ = ϑ.normQ ^ heckeRatioExponent j *
        ((∏ a ∈ heckeMainIndices D, (heckeMainPair j a).ratio ϑ) *
          ∏ b ∈ heckeRamifiedIndices D, (heckeRamifiedPair j b).ratio ϑ (heckeRatioSign b)) ^ 2 *
        heckeValueProd j 1 := by
  refine ⟨two_mul_card_heckeMainIndices D, card_heckeRamifiedIndices D,
    fun z ↦ isMainPair_lowerPoint_exchangePair_none j,
    fun ⟨i, z⟩ ↦ isRamified_lowerPoint_exchangePair j i z, fun ϑ ↦ ?_⟩
  dsimp only [heckeRatioExponent, heckeMainIndices, heckeRamifiedIndices, heckeMainPair,
    heckeRamifiedPair, heckeRatioSign]
  -- The two products together run over `1 ≤ z ≤ (exchangePair j i).z` for the three `i`.
  have range_eq (i : Option ℤˣ) :
      Icc 1 (exchangePair j i).z = Ioc 0 (i.elim D.mainPairPoint D.signPoint) := by
    cases i <;> rfl
  rw [heckeValueProd_eq_mul_prod_ratio_sq]
  congr 3
  simp only [Finset.prod_sigma, range_eq, mainPairPoint, Fintype.prod_option, Option.elim,
    Option.getD, ← prod_Ioc_consecutive _ zero_le le_self_add]
  ring

end New.Data

end
