module

public import GaloisRepresentations.Existence.General.Geometry.HolomorphicJets
public import NumberTheory.NumberFields.General.NumberTheory.EmbeddingsAndDifferent
public import NumberTheory.NumberFields.General.NumberTheory.RootDiscriminant
public import AutomorphicTheory.ThetaFunction.CMConstants.ConstantBound
public import Representations.DiscreteSeries.YoungDiagram.General.ColumnBasis
public import Representations.DiscreteSeries.YoungDiagram.General.GridParameters
public import Representations.SchurModule.YoungDiagram.General.TowerWeights
public import NumberTheory.CyclotomicTower.Setting.Parameters.FieldsAndPlaces
public import NumberTheory.CyclotomicTower.Setting.Parameters.SparsePlacesAndLevelBounds

/-!
# Admissible data

Fix parameters `P : CyclotomicTower.Parameters`. The data `D : AdmissibleData P` are the objects that grow with the
length `x` of the prime sum: scales, ranks, the field `E`, the `a`-places and `b`-places, weights,
three primes, and numbers read off from them.

Letters used in comments, and the names in the code:

| letter | code |
|---|---|
| `p₀`, `p₁` | `D.levelPrime 0`, `D.levelPrime 1` |
| `π_M`, `π_N` | `star D.piMBar`, `D.piN` |
| `κ(τ)`, `κ_j(τ)` | `D.weight τ`, `D.liftWeight j τ` |
| `s`, `Δ` | `D.towerExp`, `D.gap` |
| `s_∞` | `D.jetSize` |

## Main definitions and results

* `AdmissibleData`: the data; `CyclotomicTower.Parameters.IsSparse` is the condition on the `b`-places. The scales and
  ranks are asked to lie in ranges only. The data with the exact values are
  `CyclotomicTower.Parameters.IsAdmissibleData`; they are admissible for large `x`
  (`AdmissibleData.eventually_exists_data_of_isAdmissibleData`). Sizes are compared in the files `Magnitudes`
  and `ScaleAndTowerBounds`.

Notions from other files:
* `CyclotomicTower.Parameters`: a multiple `q₀` of `1680 = 16 · 3 · 5 · 7` and a prime `d` with
  `d ≡ q₀/2 - 1 mod q₀`; they determine the field `P.K = ℚ(√-d)`.
* `CyclotomicTower.towerDeg s`: the number `3 l₀ 2 ^ s`, where `l₀ = CyclotomicTower.l₀ s` is, for `s ≥ 1`, the least power
  of `3` above `27 s`. The modulus `P.q₁ s` is `q₀ * towerDeg s`.
* `P.E s`, `P.Φ s`: the field `E = K(ζ)`, with `ζ` a primitive `q₁`-th root of unity, and its
  infinite places, which form a group isomorphic to `(ℤ/q₁)ˣ`.
* `P.q₂ s`: the number `(q₀ d) ^ (s + 6)`.
-/

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open CyclotomicTower

open Selmer

noncomputable section

open NumberField Set
open Real (exp log)

/-- The prime-sum length, the ranks and the cyclotomic tower exponent. -/
structure AdmissibleData.TowerRanks (P : Parameters) where
  /-- The length `x` of the prime sum, an integer. -/
  natX : ℕ
  /-- The number `m` of lifts in the chain. -/
  m : ℕ
  /-- The rank `r` of the target, that is, of the hermitian spaces `AdmissibleData.spaceW` over `E`. -/
  r : ℕ
  /-- The exponent `s` with `2 ^ s = m ^ 22`; the field is `P.E s`. -/
  towerExp : ℕ
  /-- `m` lies in `[√x, 2 √x]`. -/
  m_mem_halfLogScale : (m : ℝ) ∈ Icc (exp (log (natX : ℝ) / 2)) (2 * exp (log (natX : ℝ) / 2))
  /-- `r` lies in `[x⁵, 3 x⁵]`. -/
  r_mem_fiveLogScale : (r : ℝ) ∈ Icc (exp (5 * log (natX : ℝ))) (3 * exp (5 * log (natX : ℝ)))
  /-- `m` is a power of `2` with positive exponent, and `2 ^ s = m ^ 22`. -/
  binaryPowerIndex_spec : 2 ^ (rankPowerIndex 2 m + 1) = m ∧ towerExp = (rankPowerIndex 2 m + 1) * 22
  /-- `r` is a power of `3` with positive exponent. -/
  ternaryPowerIndex_spec : 3 ^ (rankPowerIndex 3 r + 1) = r
  /-- `s ≤ 32 log x`. -/
  towerExp_le_mul_log_natX : towerExp ≤ 32 * log (natX : ℝ)

namespace AdmissibleData.TowerRanks

variable {P : Parameters} (D : AdmissibleData.TowerRanks P)

/-- The logarithm of the length of the prime sum. -/
def logX : ℝ := log D.natX

/-- The length `x` of the prime sum, as a real number. -/
abbrev x : ℝ := exp D.logX

/-- The field `E = K(ζ)`, with `ζ` a primitive root of unity of order `q₁`. -/
@[reducible] def E : Type := P.E D.towerExp deriving NumberField, CharZero, IsCMField

/-- The infinite places of `E`; they form the group `Gal(E/K) = (ℤ/q₁)ˣ`. -/
protected abbrev Φ : Type := InfinitePlace D.E

/-- The order `q₁ = 3 l₀ m ^ 22 q₀` of the root of unity that generates `E` over `K`; here
`l₀ = CyclotomicTower.l₀ D.towerExp` and `m ^ 22 = 2 ^ D.towerExp`. -/
abbrev q₁ : ℕ := P.q₁ D.towerExp

/-- The number `f` of infinite places of `E`. -/
abbrev f : ℕ := Core.numInfPlaces D.E

/-- The number `q₁ d`; the field `E` lies in the cyclotomic field of this order. -/
protected abbrev cyclotomicConductor : ℕ := D.q₁ * P.d

/-- The root discriminant `rd_E` of `E`. -/
abbrev rootDisc : ℝ := rootDiscr D.E

/-- The rank `k = r + 1 - m` of the source; the subtraction is exact by `AdmissibleData.r_add_one`. -/
def k : ℕ := D.r + 1 - D.m

/-- The number `t = 5 r`; consecutive ranks `n j` differ by `t + 1`. -/
def t : ℕ := 5 * D.r

/-- Half the gap, `Δ / 2 = r ^ 8`. -/
def halfGap : ℕ := D.r ^ 8

/-- The gap `Δ = 2 r ^ 8` between the weights `D.liftWeight j σ` of consecutive lifts. -/
def gap : ℕ := 2 * D.halfGap

/-- The number `Δ / 2 - (t + 1) / 2`, where `Δ / 2 = D.halfGap`; note that `t` is odd. -/
def reducedHalfGap : ℕ := D.halfGap - (D.t + 1) / 2

/-- The place that corresponds to the class of `j` in `(ℤ/q₁)ˣ` if `j` is prime to `q₁`, and the
identity place otherwise. -/
abbrev placeOfInt (j : ℤ) : D.Φ := P.placeOfInt D.towerExp j

/-- The ranks `n_j = k + j (t + 1)`. -/
abbrev n (j : ℕ) : ℕ := DiscreteSeries.columnStageRank D.k D.t j

/-- The rank in stage zero is `k`. -/
@[simp]
lemma n_apply_zero : D.n 0 = D.k := by simp [n, DiscreteSeries.columnStageRank]

/-- In stage `j` the rank is `k + j * (t + 1)`. -/
lemma n_apply (j : ℕ) : D.n j = D.k + j * (D.t + 1) := rfl

/-- The number `k + j - 1`. In the `j`-th step, `1 ≤ j ≤ m`, of the chain of theta lifts it is the
number of plus signs of the diagonal hermitian space `W_j = AdmissibleData.spaceW` of rank `r` over `E`,
whose signs are `AdmissibleData.signsW`. -/
abbrev posRank (j : ℕ) : ℕ := DiscreteSeries.positiveRankAt D.k j

/-- The set `Φ_a` of `a`-places: the places `≡ 1` modulo `q₀`. -/
def aPlaces : Finset D.Φ := {τ : D.Φ | P.placeClass (P.q₀.dvd_mul_right
  (towerDeg D.towerExp)) τ = 1}

/-- The number of lifts lies between `√x` and `2 √x`. -/
lemma m_mem : (D.m : ℝ) ∈ Icc (exp (D.logX / 2)) (2 * exp (D.logX / 2)) :=
  D.m_mem_halfLogScale

/-- The target rank lies between `x⁵` and `3 x⁵`. -/
lemma r_mem : (D.r : ℝ) ∈ Icc (exp (5 * D.logX)) (3 * exp (5 * D.logX)) :=
  D.r_mem_fiveLogScale

/-- The exponent of the tower is at most `32 log x`. -/
lemma towerExp_le : D.towerExp ≤ 32 * D.logX :=
  D.towerExp_le_mul_log_natX

end AdmissibleData.TowerRanks

/-- The selected infinite places and their class and sparsity conditions. -/
structure AdmissibleData.SparsePlaces (P : Parameters) extends AdmissibleData.TowerRanks P where
  /-- The set `Φ_b` of `b`-places. -/
  bPlaces : Finset (P.Φ towerExp)
  /-- The `b`-places are `≡ -1` modulo `q₀`. -/
  placeClass_of_mem_bPlaces : ∀ σ ∈ bPlaces,
    P.placeClass (P.q₀.dvd_mul_right (towerDeg towerExp)) σ = -1
  /-- The `b`-places are sparse for the primes up to `k t`, where `k = r + 1 - m` and `t = 5 r`. -/
  sparse : P.IsSparse towerExp ((r + 1 - m) * (5 * r)) bPlaces

/-- The scales that determine the weights of the infinite places. -/
structure AdmissibleData.WeightScales (P : Parameters) extends AdmissibleData.SparsePlaces P where
  /-- The second cut-off `x₁`, an integer. -/
  natX₁ : ℕ
  /-- The weight `b` at the `b`-places, an integer. -/
  natB : ℕ
  /-- `log log b ≥ 10¹² c`, where `c = P.constantBound` bounds the constants that depend on `P`
  only. -/
  constantBound_le_log_log_natB : 1e12 * P.constantBound ≤ log (log (natB : ℝ))
  /-- `(log b) ^ 100 ≤ x`. -/
  mul_log_log_natB_le_log_natX : 100 * log (log (natB : ℝ)) ≤ log (natX : ℝ)
  /-- `x ^ 10⁶ ≤ x₁`. -/
  mul_log_natX_le_log_natX₁ : 1e6 * log (natX : ℝ) ≤ log (natX₁ : ℝ)
  /-- `x₁ ^ 10⁶ ≤ b`. -/
  mul_log_natX₁_le_log_natB : 1e6 * log (natX₁ : ℝ) ≤ log (natB : ℝ)
  /-- `(log x₁) ^ 6 ≤ log b`. -/
  mul_log_log_natX₁_le_log_log_natB : 6 * log (log (natX₁ : ℝ)) ≤ log (log (natB : ℝ))
  /-- `b` is a multiple of `q₁ x₁`. -/
  dvd_natB : P.q₁ towerExp * natX₁ ∣ natB
  /-- There are at least `towerDeg s / log b` of them; `towerDeg s` is the number of places `≡ 1`
  modulo `q₀`. -/
  towerDeg_le_card_bPlaces_mul_log_natB : towerDeg towerExp ≤ bPlaces.card * log (natB : ℝ)

namespace AdmissibleData.WeightScales

variable {P : Parameters} (D : AdmissibleData.WeightScales P)

/-- The logarithm of the second cut-off. -/
def logX₁ : ℝ := log D.natX₁

/-- The logarithm of the weight at the selected places. -/
def logB : ℝ := log D.natB

/-- The second cut-off `x₁`, as a real number. -/
abbrev x₁ : ℝ := exp D.logX₁

/-- The weight `b` at the `b`-places, as a real number. -/
abbrev b : ℝ := exp D.logB

/-- The constant from the parameters is bounded by `10⁻¹² log log b`. -/
lemma constantBound_le : 1e12 * P.constantBound ≤ log D.logB :=
  D.constantBound_le_log_log_natB

/-- The scale `x` is at least the hundredth power of `log b`. -/
lemma mul_log_logB_le_logX : 100 * log D.logB ≤ D.logX :=
  D.mul_log_log_natB_le_log_natX

/-- The second cut-off is at least the millionth power of `x`. -/
lemma logX_le_logX₁ : 1e6 * D.logX ≤ D.logX₁ :=
  D.mul_log_natX_le_log_natX₁

/-- The weight at the selected places is at least the millionth power of `x₁`. -/
lemma logX₁_le_logB : 1e6 * D.logX₁ ≤ D.logB :=
  D.mul_log_natX₁_le_log_natB

/-- The sixth power of `log x₁` is at most `log b`. -/
lemma log_logX₁_le_log_logB : 6 * log D.logX₁ ≤ log D.logB :=
  D.mul_log_log_natX₁_le_log_log_natB

private lemma logX_pos : 0 < D.logX := by
  linarith only [(AdmissibleData.le_constantBound (P := P)).1, D.constantBound_le, D.mul_log_logB_le_logX]

private lemma logX₁_pos : 0 < D.logX₁ := by
  linarith only [D.logX_pos, D.logX_le_logX₁]

private lemma logB_pos : 0 < D.logB := by
  linarith only [D.logX₁_pos, D.logX₁_le_logB]

/-- Exponentiating the logarithm of the prime sum length recovers the length. -/
lemma exp_logX : exp D.logX = D.natX := by
  have h : (1 : ℝ) < D.natX := (Real.log_pos_iff (Nat.cast_nonneg _)).mp D.logX_pos
  exact Real.exp_log (lt_trans zero_lt_one h)

/-- Exponentiating the logarithm of the second cut-off recovers the cut-off. -/
lemma exp_logX₁ : exp D.logX₁ = D.natX₁ := by
  have h : (1 : ℝ) < D.natX₁ := (Real.log_pos_iff (Nat.cast_nonneg _)).mp D.logX₁_pos
  exact Real.exp_log (lt_trans zero_lt_one h)

/-- Exponentiating the logarithm of the weight at the selected places recovers the weight. -/
lemma exp_logB : exp D.logB = D.natB := by
  have h : (1 : ℝ) < D.natB := (Real.log_pos_iff (Nat.cast_nonneg _)).mp D.logB_pos
  exact Real.exp_log (lt_trans zero_lt_one h)

/-- The number of selected places times `log b` bounds the degree of the tower. -/
lemma towerDeg_le_card_bPlaces_mul : towerDeg D.towerExp ≤ D.bPlaces.card * D.logB :=
  D.towerDeg_le_card_bPlaces_mul_log_natB

/-- The number `a = x b`, called the long order; the sum `D.primeSum` runs over `1 ≤ ν ≤ a`. -/
def a : ℕ := D.natX * D.natB

/-- The weight `a / x₁` at the places outside the set `D.bPlaces` of `b`-places. -/
def offWeight : ℕ := D.a / D.natX₁

/-- The weight `κ(τ)` of a place. -/
def weight : P.Φ D.towerExp → ℕ :=
  P.placeWeight D.bPlaces D.natX D.natX₁ D.natB

/-- The weight is `b = a / x` at the `b`-places and `a / x₁` elsewhere, where `a = x b`. -/
lemma weight_eq (τ : P.Φ D.towerExp) :
    D.weight τ = if τ ∈ D.bPlaces then D.natB else D.natX * D.natB / D.natX₁ := rfl

/-- The number `κ(σ) + (i + 1) Δ / 2`, where `κ = D.weight` and `Δ / 2 = D.halfGap` is half the
gap. -/
def shiftedWeight (i : ℕ) (σ : D.Φ) : ℕ :=
  SchurModule.shiftedWeightAt (D.weight σ) D.halfGap i

/-- The natural weight magnitude `κ_j(σ) = κ(σ) + (j + 1/2) Δ`. The character of the
`j`-th lift has signed weight `-(κ_j(σ) : ℤ)`. -/
def liftWeight (j : ℕ) (σ : D.Φ) : ℕ :=
  SchurModule.liftWeightAt (D.weight σ) D.halfGap j

/-- The unit of loss `f a log³ b`, with `f` the number of infinite places and `a = x b`. -/
abbrev errorUnit : ℝ := D.f * D.a * D.logB ^ 3

end AdmissibleData.WeightScales

/-- The two primes of the principal level and the integer whose norm is their product. -/
structure AdmissibleData.LevelPrimes (P : Parameters) extends AdmissibleData.WeightScales P where
  /-- The two primes `p₀`, `p₁` of the principal level. -/
  levelPrime : Fin 2 → ℕ
  /-- `p₀` and `p₁` are prime. -/
  levelPrime_prime (i : Fin 2) : (levelPrime i).Prime
  /-- `p₀, p₁ ≡ 1` modulo `q₂²`, with `q₂ = P.q₂ s`. -/
  levelPrime_modEq_one_q₂_sq (i : Fin 2) : levelPrime i ≡ 1 [MOD P.q₂ towerExp ^ 2]
  /-- `p₀ ≠ p₁`. -/
  levelPrime_injective : levelPrime.Injective
  /-- `p₀` and `p₁` lie in `[b¹⁰, b¹¹]`. -/
  levelPrime_mem_Icc_natB (i : Fin 2) : (levelPrime i : ℝ) ∈ Icc ((natB : ℝ) ^ 10) ((natB : ℝ) ^ 11)
  /-- An integer of `K` of norm `M = p₀ p₁`; its conjugate is written `π_M`. -/
  piMBar : 𝓞 P.K
  /-- `piMBar` times its conjugate is `p₀ p₁`. -/
  piMBar_mul_star : piMBar * star piMBar = levelPrime 0 * levelPrime 1

namespace AdmissibleData.LevelPrimes

variable {P : Parameters} (D : AdmissibleData.LevelPrimes P)

instance (j : Fin 2) : Fact (D.levelPrime j).Prime := ⟨D.levelPrime_prime j⟩

/-- The principal level `M = p₀ p₁`. -/
def M : ℕ := D.levelPrime 0 * D.levelPrime 1 deriving NeZero

/-- The size `s_∞(j) = log j! + j log (M / Ω)` of a derivative of order `j`. Here `M = D.M` and
`Ω = P.bigOmega D.towerExp = exp (γ - Re L'/L(1, χ_K)) 2π / rd_E`. -/
def jetSize (j : ℕ) : ℝ := log j.factorial + j * log (D.M / P.bigOmega D.towerExp)

/-- Both primes of the principal level lie between `b¹⁰` and `b¹¹`. -/
lemma levelPrime_mem (i : Fin 2) :
    (D.levelPrime i : ℝ) ∈ Icc (exp D.logB ^ 10) (exp D.logB ^ 11) := by
  simpa only [D.exp_logB] using D.levelPrime_mem_Icc_natB i

end AdmissibleData.LevelPrimes

/-- The data for the parameters `P`: scales `x`, `x₁`, `b`, the number `m` of lifts, the rank `r`,
the exponent `s` of the field `E = P.E s`, a sparse set of `b`-places with the weights that it
determines, and primes `p₀`, `p₁`, `N` with integers of `K` and of `E` whose products with their
conjugates are `p₀ p₁` and `N`. The scales, `m` and `r` are not fixed: they lie in ranges, `m` and
`r` are powers of `2` and `3`, and `q₁ x₁` divides `b`. `eventually_exists_data` constructs data
with explicit `x₁`, `b`, `m`, `r` for every large integer `x`. -/
structure AdmissibleData (P : Parameters) extends AdmissibleData.LevelPrimes P where
  /-- The level `N`. -/
  N : ℕ
  /-- `N` is prime. -/
  N_prime : N.Prime
  /-- `N ≡ 1` modulo `q₂²`. -/
  N_modEq_one_q₂_sq : N ≡ 1 [MOD P.q₂ towerExp ^ 2]
  /-- `log N₋ ≤ log N ≤ log N₋ + √(log b)`, with `N₋` as in `CyclotomicTower.Parameters.logLevelMin`. -/
  log_N_mem_levelWindow : log N ∈ Icc
    (P.logLevelMin towerExp m (P.placeWeight bPlaces natX natX₁ natB) (levelPrime 0 * levelPrime 1) (log (natB : ℝ)))
    (P.logLevelMin towerExp m (P.placeWeight bPlaces natX natX₁ natB) (levelPrime 0 * levelPrime 1) (log (natB : ℝ)) + √(log (natB : ℝ)))
  /-- An integer `π_N` of `E` whose product with its complex conjugate is `N`. -/
  piN : 𝓞 (P.E towerExp)
  /-- `π_N` times its conjugate is `N`. -/
  piN_mul_star : piN * star piN = N

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P)

/-- The logarithm of the level lies in the window starting at `log N₋`. -/
lemma log_N_mem :
    log D.N ∈ Icc (P.logLevelMin D.towerExp D.m D.weight (D.levelPrime 0 * D.levelPrime 1) D.logB)
      (P.logLevelMin D.towerExp D.m D.weight (D.levelPrime 0 * D.levelPrime 1) D.logB + √D.logB) :=
  D.log_N_mem_levelWindow

end AdmissibleData

end
