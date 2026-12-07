module

public import NumberTheory.CyclotomicTower.Setting.Parameters.DataScales
public import MainProof.Data.Defs
public import AutomorphicTheory.ThetaFunction.CMConstants.AdmissibleDataExistence

/-!
# Admissible data exist at every large x

For every large integer `x`, this file constructs the data `AdmissibleData`. It builds the ranks and the
field, the places, the scales and the primes in turn.

## Main definitions and results

* `CyclotomicTower.Parameters.IsAdmissibleData`: admissible data, with explicit values of the ranks and scales
  and any `b`-places and primes that have the required properties.
* `AdmissibleData.eventually_exists_data_of_isAdmissibleData`: at every large `x` such data are the fields
  (`AdmissibleData.HasFields`) of the data `AdmissibleData`.
* `AdmissibleData.eventually_exists_data_with_common_place_ratio`: for large `x`, admissible data exist at every `x₁` in
  the logarithmic window, with a single place-count ratio independent of `x₁`.

Notions from other files:
* `P : Parameters` fixes `q₀` and the prime `d` with `K = ℚ(√-d)`; at the exponent `s` it gives
  `P.q₁ s = q₀ * towerDeg s`, where `towerDeg s = 3 l₀ 2 ^ s` and `l₀ = 3 ^ (⌊log₃ s⌋ + 4)` is, for
  `s ≥ 1`, the least power of `3` above `27 s`.
* `P.Φ s` is the set of infinite places of the field `E = P.E s`, a group identified with `(ℤ/q₁)ˣ`;
  `P.placeOfInt s ν` is the place of the class of `ν`, and `P.placeClass` reduces this class modulo
  a divisor of `q₁`.
* `P.IsSparse s L T`: no places `σ, τ, ρ` in `T` have `τ / σ ≡ ± ℓ ^ i` and `ρ / σ ≡ ± ℓ ^ j` modulo
  the part of `q₁` prime to `ℓ`, for a prime `ℓ ≤ L` and `0 < i < j < l₀`.
* `P.q₂ s = (q₀ d) ^ (s + 6)`; its square, written `q₂²`, is the modulus of the primes to be found.
* `P.logLevelMin s m κ M L` is `log N₋`, where `N₋ = κ̄ ^ m (M rd_E / 2π) ^ (m - 1) b ^ (-15 / 2)`,
  `κ̄` being the geometric mean of the weights `κ`, `rd_E` the root discriminant and `L = log b`.

## Relation to the literature

Known result: Behrend's construction for several equations at once. Source: Shapira, Behrend-type
constructions for sets of linear equations, Acta Arith. 2006 (after Behrend, PNAS 32, 1946); compare
Alon–Shapira, A characterization of easily testable induced subgraphs (2006), Lemma 4.1 (preprint
numbering). Form here: all weights up to a given bound are avoided at once, modulo an
integer, with a fixed number of digits and the explicit count of points on a sphere. This concerns
`behrendExponents_spec`.
-/

/-!
## Existence of admissible data at every large integer x

The ranks `m`, `r`, the exponent `s` and the field come from `x`. The places of weight `b` are
`-g ^ e` with `g = 1 + 3 l₀ q₀` and `e` in a set of Behrend's type. The chosen `x₁` determines `b`.
The primes
`p₀`, `p₁` and `N` come from windows for primes in progressions, the element of norm `p₀ p₁` from
a pigeonhole argument in the class group of `K`, and the element of norm `N` from a sum of two
squares. The windows are those of `Nat.exists_prime_modEq_one_log_mem_Icc`, a consequence of the
Siegel–Walfisz theorem. That lemma needs an upper bound for the start of a window, so the upper
bound for `log N₋` is used as well.
-/

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil ThetaFunction CyclotomicTower

namespace CyclotomicTower.Parameters
end CyclotomicTower.Parameters
namespace CyclotomicTower.Parameters.IsAdmissibleData
end CyclotomicTower.Parameters.IsAdmissibleData
namespace CyclotomicTower.Parameters.IsLargeScale
end CyclotomicTower.Parameters.IsLargeScale

@[expose] public section

open Selmer

section

open Finset Behrend Real Filter NumberField ClassGroup NeZero QuadField

/-! ### Admissible data -/

/-- The fields of the admissible data `D` are the given values, including the scale `x₁`. The arguments
are those of `Parameters.IsAdmissibleData`. The heterogeneous equality `≍` is used where the type of
a field depends on `D.towerExp`. -/
structure AdmissibleData.HasFields {P : Parameters} (D : AdmissibleData P) (x x₁ m r s b : ℕ)
    (T : Finset (P.Φ s)) (g : Fin 2 → ℕ) (α : 𝓞 P.K) (N : ℕ) (β : 𝓞 (P.E s)) : Prop where
  /-- The length of the prime sum is `x`. -/
  natX_eq : D.natX = x
  /-- The scale `D.natX₁` is `x₁`. -/
  natX₁_eq : D.natX₁ = x₁
  /-- The scale `D.natB` is `b`. -/
  natB_eq : D.natB = b
  /-- The rank `D.m` is `m`. -/
  m_eq : D.m = m
  /-- The rank `D.r` is `r`. -/
  r_eq : D.r = r
  /-- The exponent of the tower is `s`. -/
  towerExp_eq : D.towerExp = s
  /-- The set of `b`-places is `T`. -/
  bPlaces_heq : D.bPlaces ≍ T
  /-- The primes `p₀`, `p₁` are `g 0`, `g 1`. -/
  levelPrime_eq : D.levelPrime = g
  /-- The integer of `K` of norm `p₀ p₁` is `α`. -/
  piMBar_eq : D.piMBar = α
  /-- The level is `N`. -/
  N_eq : D.N = N
  /-- The integer of `E` whose product with its conjugate is the level is `β`. -/
  piN_heq : D.piN ≍ β

open CyclotomicTower.Parameters CyclotomicTower.Parameters.IsAdmissibleData in
/-- The reduction data `D : AdmissibleData P` with the given ranks, scales, levels, and defining integers. -/

noncomputable def _root_.CyclotomicTower.Parameters.IsAdmissibleData.toData {P : Parameters} {x x₁ n m r s b N : ℕ} {W : ℝ}
    {T : Finset (P.Φ s)} {g : Fin 2 → ℕ} {α : 𝓞 P.K} {β : 𝓞 (P.E s)}
    (h_adm : P.IsAdmissibleData x x₁ W m r s b T g α N β)
    (h_scale : P.IsLargeScale n (log x) W)
    (hx₁_lower : 1e6 * log x ≤ log x₁) (hx₁_upper : log x₁ ≤ W) : AdmissibleData P :=
  let bounds : AdmissibleFieldBounds P x x₁ m r s b W := by
    exact h_adm.toData_bounds h_scale hx₁_lower hx₁_upper
  { h_adm with
    m, r, towerExp := s, levelPrime := g, N
    natX := x, natX₁ := x₁, natB := b
    logX := log x, logX₁ := log x₁, logB := log b
    bPlaces := T, piMBar := α, piN := β
    levelPrime_prime := h_adm.levelPrime_prime
    levelPrime_modEq_one_q₂_sq := h_adm.levelPrime_modEq_one
    levelPrime_injective := h_adm.levelPrime_injective
    N_modEq_one_q₂_sq := h_adm.N_modEq_one
    weight τ := if τ ∈ T then b else x * b / x₁
    exp_logX := bounds.exp_logX
    exp_logX₁ := bounds.exp_logX₁
    exp_logB := bounds.exp_logB
    constantBound_le := bounds.constantBound_le
    mul_log_logB_le_logX := bounds.mul_log_logB_le_logX
    logX_le_logX₁ := bounds.logX_le_logX₁
    logX₁_le_logB := bounds.logX₁_le_logB
    log_logX₁_le_log_logB := bounds.log_logX₁_le_log_logB
    m_mem := bounds.m_mem, r_mem := bounds.r_mem
    binaryPowerIndex_spec := by
      rw [bounds.binaryRank_eq, bounds.towerExponent_eq]
      simp [binaryPowerAtLeastExpHalf, reductionTowerExponent, rankPowerIndex,
        Nat.log_pow (by decide : 1 < 2)]
    ternaryPowerIndex_spec := by
      rw [bounds.ternaryRank_eq]
      simp [ternaryPowerAtLeastExpFiveMul, rankPowerIndex, Nat.log_pow (by decide : 1 < 3)]
    towerExp_le := bounds.towerExp_le, dvd_natB := bounds.dvd_natB, weight_eq _ := rfl
    placeClass_of_mem_bPlaces := h_adm.placeClass_eq_neg_one
    towerDeg_le_card_bPlaces_mul := h_adm.towerDeg_le
    levelPrime_mem i := by simpa only [bounds.exp_logB] using h_adm.levelPrime_mem i
    piMBar_mul_star := h_adm.α_mul_star, piN_mul_star := h_adm.β_mul_star }

/-- For large `x` and `10⁶ log x ≤ log x₁ ≤ x^(ε/6)`, admissible data with scales `x, x₁`
are the fields of a `D : AdmissibleData P` with `x^ε ≤ D.logB ≤ x^ε + 1`. -/
private theorem AdmissibleData.eventually_exists_data_of_isAdmissibleData (P : Parameters) {ε : ℝ} (hε : 0 < ε)
    (hε_lt : ε < 1 / 100) :
    ∀ᶠ x : ℕ in atTop, ∀ (x₁ m r s b : ℕ) (T : Finset (P.Φ s)) (g : Fin 2 → ℕ) (α : 𝓞 P.K)
      (N : ℕ) (β : 𝓞 (P.E s)), 1e6 * log x ≤ log x₁ → log x₁ ≤ (x : ℝ) ^ (ε / 6) →
      P.IsAdmissibleData x x₁ ((x : ℝ) ^ (ε / 6)) m r s b T g α N β →
      ∃ D : AdmissibleData P, D.HasFields x x₁ m r s b T g α N β ∧ #D.bPlaces = #T ∧
        D.logB ∈ Set.Icc ((x : ℝ) ^ ε) ((x : ℝ) ^ ε + 1) := by
  filter_upwards [P.largeScaleRank_spec hε hε_lt] with x hx x₁ m r s b T g α N β hlo hhi h_adm
  let D := h_adm.toData hx hlo hhi
  have bounds := h_adm.toData_bounds hx hlo hhi
  have h_logB : D.logB = log b := rfl
  refine ⟨D, ⟨rfl, rfl, rfl, rfl, rfl, rfl, .rfl, rfl, rfl, rfl, .rfl⟩, rfl, ?_⟩
  simpa only [h_logB, rpow_div_six_pow_six] using bounds.logB_mem

/-- For every large integer `x`, there is a ratio `c ∈ (0, x^ε]` such that each integer `x₁` with
`10⁶ log x ≤ log x₁ ≤ x^(ε/6)` gives data with `log b ≤ 2 x^ε`, `√x ≤ m` and
`#Φ_a / #Φ_b = c`. The ranks and sparse places determine `c` before `x₁` is chosen.
The former name `eventually_exists_data_at_natX₁` referred to the specified integer second scale. -/
theorem AdmissibleData.eventually_exists_data_with_common_place_ratio (P : Parameters) {ε : ℝ}
    (hε : 0 < ε) (hε_lt : ε < 1 / 100) :
    ∀ᶠ x : ℕ in atTop, ∃ c ∈ Set.Ioc (0 : ℝ) ((x : ℝ) ^ ε),
      ∀ x₁ : ℕ, 1e6 * log x ≤ log x₁ → log x₁ ≤ (x : ℝ) ^ (ε / 6) →
        ∃ D : AdmissibleData P, D.natX = x ∧ D.natX₁ = x₁ ∧ D.logB ≤ 2 * (x : ℝ) ^ ε ∧
          √(x : ℝ) ≤ D.m ∧ (#D.aPlaces : ℝ) / #D.bPlaces = c := by
  let n := P.largeScaleRank ε
  have h_four : 4 ∣ P.q₀ * P.d := Dvd.dvd.mul_right (.trans (by norm_num) P.dvd_q₀) P.d
  have hW : Tendsto (fun x : ℕ ↦ (x : ℝ) ^ (ε / 6)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [P.largeScaleRank_spec hε hε_lt,
    hW.eventually (Nat.exists_prime_modEq_one_log_mem_Icc _ (n + 7) h_four),
    AdmissibleData.eventually_exists_data_of_isAdmissibleData P hε hε_lt, eventually_ge_atTop 1]
    with x hx h_window h_data hx_one
  obtain ⟨m, r, s, T, h_card, h_exists⟩ := hx.exists_isAdmissibleData h_window
  have h_deg_pos : (0 : ℝ) < towerDeg s := Nat.cast_pos.2 <| by
    rw [towerDeg]
    exact Nat.mul_pos (pow_pos (by decide : 0 < (3 : ℕ)) _) (pow_pos (by decide : 0 < (2 : ℕ)) _)
  have hT_pos : (0 : ℝ) < #T := by
    by_contra! hT
    exact h_deg_pos.not_ge (h_card.trans (mul_nonpos_of_nonpos_of_nonneg hT (by positivity)))
  refine ⟨(towerDeg s : ℝ) / #T, ⟨div_pos h_deg_pos hT_pos, ?_⟩, fun x₁ hlo hhi ↦ ?_⟩
  · rw [div_le_iff₀ hT_pos, mul_comm, ← rpow_div_six_pow_six]
    exact h_card
  obtain ⟨b, g, α, N, β, h_adm⟩ := h_exists x₁ hlo hhi
  obtain ⟨D, h_fields, h_bPlaces, h_logB⟩ := h_data x₁ m r s b T g α N β hlo hhi h_adm
  have h_one : 1 ≤ (x : ℝ) ^ ε := one_le_rpow (by exact_mod_cast hx_one) hε.le
  refine ⟨D, h_fields.natX_eq, h_fields.natX₁_eq, by linarith [h_logB.2], ?_, ?_⟩
  · rw [h_fields.m_eq]
    exact h_adm.isLeast_m.1.2
  · have h_aPlaces : #D.aPlaces = towerDeg D.towerExp :=
      Parameters.card_placeClass_eq_one_eq_towerDeg (P := P)
        (P.q₀.dvd_mul_right (towerDeg D.towerExp))
    rw [h_aPlaces, h_bPlaces, h_fields.towerExp_eq]

end
