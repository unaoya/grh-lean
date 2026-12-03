module

public import AutomorphicTheory.ThetaFunction.JetEstimates.Sharpness.BoundAttained
public import New.NumberTheory.PrimeSums.NearPairs
public import New.JetEstimates.Sharpness.LevelFrame

/-! # The sharpness bound at the admissible level and weights -/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open Finset MvPowerSeries ComplexConjugate Real IsUltrametricDist Fintype Nat Finsupp
namespace New.Data

open CMLattice Parameters QuadField Pointwise

section DegreeConditions

variable {P : Parameters}

/-- The degree `l` is near the weights: `κ(τ) ≤ l_τ ≤ κ(τ) + x ^ 42` at every place `τ`, where
`l_τ = l (τ, ())`, `κ(τ) = D.weight τ` and `x = D.x`.
The former name `IsNearWeights` referred to degrees lying close to their weights. -/
structure IsDegreeInWeightInterval (D : Data P) (l : D.Φ × Unit →₀ ℕ) : Prop where
  /-- The degree at `τ` is at least the weight `κ(τ)`. -/
  weight_le (τ : D.Φ) : (D.weight τ : ℝ) ≤ l (τ, ())
  /-- The degree at `τ` exceeds the weight `κ(τ)` by at most `x ^ 42`. -/
  le_weight_add (τ : D.Φ) : l (τ, ()) ≤ (D.weight τ : ℝ) + D.x ^ 42

/-- At each place, the degree lies between the weight and the weight plus
`D.lossFactorCount`, and is at most `2 * D.b`. For each prime at most `D.k`, the valuation of
the loss product also bounds the stated sum of the degree excess and the error terms. -/
def SharpnessDegreeConditions (D : Data P) (l : D.Φ × Unit →₀ ℕ) : Prop :=
  (∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l (τ, ())) ∧
  (∀ τ : D.Φ, (l (τ, ()) : ℝ) ≤ 2 * D.b) ∧
  (∀ τ : D.Φ, (l (τ, ()) : ℝ) ≤ (D.weight τ : ℝ) + D.lossFactorCount) ∧
  ∀ (p : ℕ) [Fact p.Prime], p ≤ D.k → ∀ τ : D.Φ,
    3 * (D.logB + 2) + ((l (τ, ()) : ℝ) - D.weight τ) +
      1 + l₀ D.towerExp * (D.a / D.x₁) + 2 * D.b / (D.k * p) ≤
        padicValNat p (D.lossProduct (l (τ, ())))

/-- The uniform degree window supplies the local conditions for the sharpness argument. -/
lemma IsDegreeInWeightInterval.toSharpnessDegreeConditions {D : Data P} {l : D.Φ × Unit →₀ ℕ}
    (hl : D.IsDegreeInWeightInterval l) : D.SharpnessDegreeConditions l := by
  refine ⟨hl.weight_le, fun τ ↦ (hl.le_weight_add τ).trans (D.weight_add_x_pow_le_two_mul_b τ),
    fun τ ↦ (hl.le_weight_add τ).trans (add_le_add_right D.x_pow_le_lossFactorCount _), ?_⟩
  intro p _ hp τ
  linarith [hl.le_weight_add τ, D.error_le_padicValNat_lossProduct hp (l (τ, ()))]

/-- The degree at each place is at most twice the weight at the `b`-places. -/
lemma le_two_mul_b (D : Data P) {l : D.Φ × Unit →₀ ℕ} (hl : D.SharpnessDegreeConditions l)
    (place : D.Φ × Unit) : l place ≤ 2 * D.b :=
  hl.2.1 place.1

/-- Let `p` be a prime with `D.k < p` and let `l` satisfy the local sharpness conditions. At each
place `τ` the number `⌊(l_τ - n♯)₊ / p⌋` is at most `n♯ = D.lossFactorCount = ⌈6 * D.b / D.k⌉`. -/
lemma div_le_lossFactorCount (D : Data P) {p : ℕ} [Fact p.Prime] {l : D.Φ × Unit →₀ ℕ}
    (hl : D.SharpnessDegreeConditions l) (hk : D.k < p) (place : D.Φ × Unit) :
    (l place - D.lossFactorCount) / p ≤ D.lossFactorCount := by
  have hk_pos : (0 : ℝ) < D.k := mod_cast D.k_pos
  rw [← cast_le (α := ℝ)]
  calc (((l place - D.lossFactorCount) / p : ℕ) : ℝ) ≤ l place / p := by
        grw [cast_div_le, Nat.sub_le]
    _ ≤ 2 * D.b / D.k := by grw [D.le_two_mul_b hl, ← hk]
    _ ≤ 6 * D.b / D.k := by
      gcongr
      norm_num
    _ ≤ D.lossFactorCount := le_ceil _

/-- Let `p` be a prime that does not split in `ℚ(√-d)` and is at most `k = D.k = r + 1 - m` (the
rank of the source, for the ranks `m`, `r` of the data), and let `(τ, e τ)` be a near pair for each
`τ ∈ Φ₀`: `e τ < l₀ / 2`, with `l₀` the least power of `3` above `27 * D.towerExp`; `e τ` lies in
the set `I_p`; and `τ` and its partner `-p ^ e τ * τ` are `b`-places. Then `Φ₀` and `e` are a family
of couplings: the exponents are odd, and no other pair `(τ₁, e')` with `τ₁ ∈ Φ₀` and odd `e' ≤ e τ`
has the partner of `(τ, e τ)`. -/
lemma isCouplingFamily_of_isNearPair (D : Data P) {p : ℕ} [hp : Fact p.Prime]
    (h_nonsplit : chiK P.d p ≠ 1) (hk : p ≤ D.k) {Φ₀ : Finset D.Φ} {e : D.Φ → ℕ}
    (he : ∀ τ ∈ Φ₀, D.IsNearPair p τ (e τ)) :
    IsCouplingFamily (P.partner D.towerExp p) Φ₀ e := by
  refine ⟨fun τ hτ ↦ (he τ hτ).odd, fun τ hτ τ₁ hτ₁ e' he' h_odd h_end ↦ ?_⟩
  -- The pair `(τ₁, e')` is near, with the same end as `(τ, e τ)`.
  have h_pair : D.IsNearPair p τ₁ e' :=
    { exponent_mem := ⟨h_odd.pos, .inr ⟨(he τ hτ).inert, h_odd⟩⟩
      two_mul_lt := (Nat.mul_le_mul_left 2 he').trans_lt (he τ hτ).two_mul_lt
      start_mem := (he τ₁ hτ₁).start_mem
      end_mem := by simpa only [h_end] using (he τ hτ).end_mem }
  exact h_pair.eq_and_eq_of_partner_eq hp.out h_nonsplit hk (he τ hτ) h_end

/-- Let `p ≤ k = D.k` be a prime that does not split in `ℚ(√-d)` and `l` a degree satisfying
the local sharpness conditions at the weights `κ(τ) = D.weight τ`. For each `τ ∈ Φ₀` let `(τ, e τ)` be a
near pair. Then the couplings `z_τ ^ p ^ e τ * z_(-p ^ e τ * τ)`, each used `j τ = ⌊l_τ / p ^ e τ⌋`
times, have total degree at most `l`; `powerDegree` and `partnerDegree` are the degrees of the first
and of the second factors. -/
lemma powerDegree_add_partnerDegree_le_of_isNearPair (D : Data P) {p : ℕ} [hp : Fact p.Prime]
    {l : D.Φ × Unit →₀ ℕ} (hl : D.SharpnessDegreeConditions l) (h_nonsplit : chiK P.d p ≠ 1) (hk : p ≤ D.k)
    {Φ₀ : Finset D.Φ} {e j : D.Φ → ℕ} (he : ∀ τ ∈ Φ₀, D.IsNearPair p τ (e τ))
    (hj : ∀ τ ∈ Φ₀, j τ = l (τ, ()) / p ^ e τ) :
    powerDegree p Φ₀ e j + partnerDegree (P.partner D.towerExp p) Φ₀ e j ≤ l := by
  classical
  rintro ⟨t, ⟨⟩⟩
  rw [Finsupp.add_apply, partnerDegree_apply]
  set ends : Finset D.Φ := {τ ∈ Φ₀ | P.partner D.towerExp p (e τ) τ = t}
  by_cases ht : t ∈ Φ₀
  · -- A start is not an end.
    have h_zero : ∑ τ ∈ ends, j τ = 0 := sum_eq_zero fun τ hτ ↦
      absurd (mem_filter.1 hτ).2
        ((he τ (mem_filter.1 hτ).1).end_ne_start hp.out h_nonsplit hk (he t ht))
    simpa [powerDegree_apply_of_mem ht, hj t ht, h_zero] using mul_div_le _ _
  rw [powerDegree_apply_of_notMem ht, zero_add]
  rcases ends.eq_empty_or_nonempty with h_empty | ⟨τ, hτ⟩
  · simp [h_empty]
  -- At the end of the one near pair `(τ, e τ)` the degree is `j τ ≤ 2 b / p ^ e τ ≤ b ≤ l t`.
  obtain ⟨hτ₀, h_end⟩ := mem_filter.1 hτ
  have h_single : ∑ τ' ∈ ends, j τ' = j τ := by
    refine sum_eq_single_of_mem τ hτ fun τ' hτ' hne ↦ ?_
    obtain ⟨hτ'₀, h_end'⟩ := mem_filter.1 hτ'
    exact absurd ((he τ' hτ'₀).eq_and_eq_of_partner_eq hp.out h_nonsplit hk (he τ hτ₀)
      (h_end'.trans h_end.symm)).1 hne
  have h_pow : (2 : ℝ) ≤ p ^ e τ :=
    mod_cast hp.out.two_le.trans (le_self_pow (he τ hτ₀).pos.ne' p)
  have h_end_bPlace : t ∈ D.bPlaces := by simpa only [h_end] using (he τ hτ₀).end_mem
  rw [h_single, ← cast_le (α := ℝ)]
  calc (j τ : ℝ) ≤ 2 * D.b / 2 := by
        grw [hj τ hτ₀, cast_div_le, D.le_two_mul_b hl, cast_pow, ← h_pow]
    _ ≤ D.weight t := by linarith [D.b_le_weight h_end_bPlace]
    _ ≤ l (t, ()) := hl.1 t

private lemma fitsSmallPrimeCouplings (D : Data P) {p : ℕ} [hp : Fact p.Prime]
    {l : D.Φ × Unit →₀ ℕ} (hl : D.SharpnessDegreeConditions l)
    (h_nonsplit : chiK P.d p ≠ 1) (hk : p ≤ D.k) :
    ∃ (T : Finset D.Φ) (e j : D.Φ → ℕ),
      FitsSmallPrimeCouplings P.d p D.lossFactorCount (partnerPerm P D.towerExp p) D.weight l T e j := by
  classical
  let pairs : Finset (D.Φ × ℕ) :=
    (univ ×ˢ range (l₀ D.towerExp)).filter fun z ↦ D.IsNearPair p z.1 z.2
  let Φ₀ := pairs.image Prod.fst
  have mem_pairs (τ : D.Φ) (v : ℕ) : (τ, v) ∈ pairs ↔ D.IsNearPair p τ v := by
    refine ⟨fun h ↦ (mem_filter.1 h).2, fun h ↦ mem_filter.2 ⟨?_, h⟩⟩
    exact mem_product.2 ⟨mem_univ _, mem_range.2 (by have := h.two_mul_lt; omega)⟩
  let e (τ : D.Φ) : ℕ := ∑ z ∈ pairs with z.1 = τ, z.2
  have h_exponent (τ : D.Φ) (v : ℕ) (h_near : D.IsNearPair p τ v) : v = e τ := by
    symm
    refine sum_eq_single_of_mem (τ, v) (mem_filter.2 ⟨(mem_pairs τ v).2 h_near, rfl⟩) ?_
    rintro ⟨τ', v'⟩ hz hne
    obtain ⟨hz_pair, h_place : τ' = τ⟩ := mem_filter.1 hz
    subst τ'
    have h_eq := ((mem_pairs τ v').1 hz_pair).exponent_unique hp.out h_nonsplit hk h_near
    exact (hne (Prod.ext rfl h_eq)).elim
  have he (τ : D.Φ) (hτ : τ ∈ Φ₀) : D.IsNearPair p τ (e τ) := by
    obtain ⟨⟨t, v⟩, h_pair, h_place : t = τ⟩ := mem_image.1 hτ
    subst t
    have h_near := (mem_pairs τ v).1 h_pair
    exact (h_exponent τ v h_near) ▸ h_near
  let j (τ : D.Φ) : ℕ := if τ ∈ Φ₀ then l (τ, ()) / p ^ e τ else 0
  have hj_mem : ∀ τ ∈ Φ₀, j τ = l (τ, ()) / p ^ e τ := fun τ hτ ↦ ite_eq_left hτ
  have h_mem {τ : D.Φ} {e' : ℕ} (h_near : D.IsNearPair p τ e') : τ ∈ Φ₀ :=
    mem_image.2 ⟨(τ, e'), (mem_pairs τ e').2 h_near, rfl⟩
  have h_floor (τ : D.Φ) (e' : ℕ) (h_near : D.IsNearPair p τ e') : j τ = l (τ, ()) / p ^ e' := by
    rw [h_exponent τ e' h_near, hj_mem τ (h_mem h_near)]
  refine ⟨Φ₀, e, j, fun τ hτ ↦ ⟨(he τ hτ).exponent_mem, hj_mem τ hτ⟩,
    fun τ hτ ↦ ite_eq_right hτ, fun ⟨τ, hτ⟩ ↦ (he τ hτ).inert,
    D.isCouplingFamily_of_isNearPair h_nonsplit hk he, ?_⟩
  let α := powerDegree p Φ₀ e j
  let β := partnerDegree (P.partner D.towerExp p) Φ₀ e j
  let η := l - (α + β)
  have h_degrees : α + β ≤ l := D.powerDegree_add_partnerDegree_le_of_isNearPair hl h_nonsplit hk he hj_mem
  have h_decomp : l = α + β + η := (add_tsub_cancel_of_le h_degrees).symm
  refine ⟨h_degrees, fun τ ↦ ?_⟩
  have h_five : 5 ≤ p := P.five_le_of_chiK_ne_one hp.out h_nonsplit
  have h_split : (padicValNat p (l (τ, ()))! : ℝ) ≤
      padicValNat p (α (τ, ()))! + padicValNat p (β (τ, ()))! + padicValNat p (η (τ, ()))! +
        3 * (D.logB + 2) := by
    have hw : ((α + β + η) (τ, ()) : ℝ) ≤ 2 * D.b := by
      rw [← h_decomp]
      exact hl.2.1 τ
    have h := D.padicValNat_factorial_add_add_le (p := p) (by lia) (n₁ := α (τ, ()))
      (n₂ := β (τ, ())) (n₃ := η (τ, ())) (by simpa only [Finsupp.add_apply, cast_add] using hw)
    simpa only [← Finsupp.add_apply, ← h_decomp] using h
  have h_excess : gammaPrime P.d p * ((l (τ, ()) : ℝ) - D.weight τ) ≤
      (l (τ, ()) : ℝ) - D.weight τ :=
    mul_le_of_le_one_left (sub_nonneg.2 (hl.1 τ)) (gammaPrime_le_one P.d p)
  have h_min_bound : D.partnerMinSum p τ ≤ j τ + 1 + l₀ D.towerExp * (D.a / D.x₁) +
      2 * D.b / (D.k * p) := by
    refine D.partnerMinSum_le (e₀ := e τ) (cast_nonneg _) fun e' he' ↦ ⟨h_exponent τ e' he', ?_⟩
    calc (D.weight τ : ℝ) / p ^ e' ≤ l (τ, ()) / (p ^ e' : ℕ) := by grw [hl.1 τ, cast_pow]
      _ ≤ j τ + 1 := by grw [h_floor τ e' he', ← floor_div_eq_div (K := ℝ), ← lt_floor_add_one]
  have h_min : piPrimeValuation P.d p * partnerMinAt P.d p (partnerPerm P D.towerExp p) D.weight τ ≤
      D.partnerMinSum p τ :=
    mul_le_of_le_one_left (D.partnerMinSum_nonneg τ) (piPrimeValuation_le_one P.d p)
  have h_loss : lossProductAt D.lossFactorCount (l (τ, ())) = D.lossProduct (l (τ, ())) := rfl
  simp only [α, β, η, partnerPerm_apply, h_loss] at h_split ⊢
  linarith [hl.2.2.2 p hk τ]

/-- At the admissible weights, near pairs supply couplings for small primes. The loss-factor count
bounds the excess and the discarded quotient at each large inert prime. -/
lemma SharpnessDegreeConditions.hasSharpnessCouplings {D : Data P} {l : D.Φ × Unit →₀ ℕ}
    (hl : D.SharpnessDegreeConditions l) :
    HasSharpnessCouplings P D.towerExp D.k D.lossFactorCount D.weight l := by
  refine ⟨D.nat_le_of_hasLogBound, fun p _ hk _ ↦ ?_, fun p _ hk hn ↦ fitsSmallPrimeCouplings D hl hn hk⟩
  refine ⟨fun τ ↦ ⟨(Nat.cast_le (α := ℝ)).1 (hl.1 τ), ?_⟩,
    fun τ ↦ D.div_le_lossFactorCount hl hk (τ, ())⟩
  exact_mod_cast hl.2.2.1 τ

end DegreeConditions

section Level

variable {P : Parameters} {p : ℕ} [Fact p.Prime]

lemma not_dvd_q₁_mul_M (D : Data P) (h_nonsplit : chiK P.d p ≠ 1) : ¬p ∣ D.q₁ * D.M := by
  have hp : p.Prime := Fact.out
  have h_level (i : Fin 2) : ¬p ∣ D.levelPrime i := fun h_dvd ↦ by
    obtain rfl : p = D.levelPrime i := (prime_dvd_prime_iff_eq hp (D.levelPrime_prime i)).1 h_dvd
    exact h_nonsplit (Parameters.chiK_eq_one_of_modEq_one (D.levelPrime_modEq_one i))
  exact hp.not_dvd_mul (fun h_dvd ↦ h_nonsplit (P.chiK_eq_one_of_dvd hp h_dvd))
    (hp.not_dvd_mul (h_level 0) (h_level 1))

/-- The admissible level supplies the norm and prime exclusion for the frame proof. -/
lemma isSharpnessLevel (D : Data P) : IsSharpnessLevel P D.towerExp D.M D.piMBar :=
  ⟨by simpa [M] using D.piMBar_mul_star, NeZero.ne D.M, fun p _ hn ↦ D.not_dvd_q₁_mul_M (p := p) hn⟩

end Level

/-- The hermitian space `Hom(E, E¹²)` of `12 × 1` matrices over `E = D.E`, where `E` and `E¹²` carry
the sum of the norms of the coordinates (`stdSpace`). The sign of a coordinate is the product of
the signs of its row and column, here always `+1` (`homSigns 1 1`). The vectors of this file lie
in `𝒮 D.twelveSpace`, the space of functions on adelic vectors that models the adelic Heisenberg
representation. The abbreviation exposes the standard hom space and its standardness instance. -/
noncomputable abbrev twelveSpace {P : Parameters} (D : Data P) :
    Space D.E (Fin 12 × Unit) (homSigns 1 1) :=
  (stdSpace D.E Unit).hom (stdSpace D.E (Fin 12))

/-- The series `Space.jetSeries` of a vector `F` on `Hom(E, E¹²)` at the scale `a = π_M * jetScale`:
for `F` in the finite part it is the Taylor series at `0` of `z ↦ Θ_F(a z)`, where `Θ_F` is the
theta function `Space.entireTheta F`. Here `π_M` is the conjugate of `D.piMBar` and
`jetScale = periodFactor * areaScale / cmPeriod`, where `cmPeriod 𝓞_K` is the lattice of the curve
`P.cmCurve`, `areaScale = √(2π / √d)` for `d = P.d`, and
`periodFactor = vacuumRoot / chowlaSelbergUnit` is a constant of the field `D.E = P.E D.towerExp`,
the cyclotomic extension of `K` at the level `D.towerExp` of the tower. This abbreviation specializes
`Space.jetSeries` at that scale and space. -/
noncomputable abbrev twelveTaylor {P : Parameters} (D : Data P) :
    𝒮 D.twelveSpace →ₗ[ℂ] MvPowerSeries (D.Φ × Fin 12 × Unit) ℂ :=
  D.twelveSpace.jetSeries (conj ↑D.piMBar * P.jetScale D.towerExp)

/-- The vector on `Hom(E, E¹²)` whose part at infinity is the Gaussian `exp(-|x|² / 2)`
(`Fock.vacVector`), whose part at the places dividing `𝔪` is the indicator of the class `y₀` of
matrices over the residue ring `𝔪.ResidueRing = O_E/𝔪`, and which agrees with the vacuum
`Space.vacElem` at the other finite places. The abbreviation is `modDatum` applied to the
residue indicator and `Fock.vacVector`. -/
noncomputable abbrev indicatorDatum {P : Parameters} (D : Data P) (𝔪 : Modulus D.E)
    (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing) : 𝒮 D.twelveSpace :=
  modDatum (stdSpace D.E Unit) (stdSpace D.E (Fin 12)) 𝔪 (Pi.single y₀ 1) Fock.vacVector

-- Keeps definitional checks from unfolding the finite sums.
/-- The factor `M ^ (12 f) * (∏ τ, lossProduct (l τ) ^ 2) * intVacuum (finVec y)`
at the specified finite vacuum point. -/
noncomputable def sharpnessVacuumScale {P : Parameters} (D : Data P) (l : D.Φ → ℕ)
    (y : Fin 12 × Unit → 𝔸f D.E) : ℂ :=
  (D.M ^ (D.f * 12) * ∏ τ : D.Φ, D.lossProduct (l τ) ^ 2 : ℕ) *
    intVacuum D.twelveSpace (finVec y)

/-- The integer factor of `sharpnessVacuumScale` times the exponential bound for the
conjugates of the integral vacuum value in twelve copies. -/
noncomputable def sharpnessVacuumConjugateBound {P : Parameters} (D : Data P) (l : D.Φ → ℕ) : ℝ :=
  ((D.M ^ (D.f * 12) * ∏ τ : D.Φ, D.lossProduct (l τ) ^ 2 : ℕ) : ℝ) *
    exp (P.vacuumBoundConst * P.q₁ D.towerExp ^ 2) ^ card (Fin 12 × Unit)

/-- When each degree is at most `2 * D.b`, the conjugate bound is at most
`exp (D.f * D.m / D.k * D.b)`. -/
lemma sharpnessVacuumConjugateBound_le {P : Parameters} (D : Data P) {l : D.Φ → ℕ}
    (hl : ∀ τ : D.Φ, (l τ : ℝ) ≤ 2 * D.b) :
    D.sharpnessVacuumConjugateBound l ≤ exp (D.f * D.m / D.k * D.b) := by
  -- the vacuum and each loss product are bounded by exponentials; their exponents add up
  set lossBase : ℝ := 2 * D.b + D.lossFactorCount with h_lossBase
  have h_vac : exp (P.vacuumBoundConst * P.q₁ D.towerExp ^ 2) ^ card (Fin 12 × Unit) ≤
      exp (12 * (P.constantBound * D.q₁ ^ 2)) := by
    have h_const : (P.vacuumBoundConst : ℝ) ≤ P.constantBound := by
      rw [Parameters.constantBound, add_assoc]
      exact le_add_of_nonneg_right (by positivity)
    grw [← exp_nat_mul, h_const]
    simp
  have h_loss (τ : D.Φ) : (D.lossProduct (l τ) : ℝ) ≤ lossBase ^ D.lossFactorCount := by
    grw [lossProduct, ascFactorial_le_pow_add, tsub_le_self, cast_pow, cast_add, hl τ]
  have h_int : ((D.M ^ (D.f * 12) * ∏ τ : D.Φ, D.lossProduct (l τ) ^ 2 : ℕ) : ℝ) ≤
      exp (12 * D.f * Real.log D.M + 2 * D.f * D.lossFactorCount * Real.log lossBase) := by
    have h_lossBase_pos : 0 < lossBase := by positivity
    calc _ ≤ (D.M : ℝ) ^ (D.f * 12) * ∏ _τ : D.Φ, (lossBase ^ D.lossFactorCount) ^ 2 := by
          push_cast
          grw [h_loss]
      _ = exp (Real.log D.M) ^ (D.f * 12) *
            (exp (Real.log lossBase) ^ D.lossFactorCount) ^ (2 * D.f) := by
          simp [exp_log, NeZero.pos D.M, h_lossBase_pos, ← pow_mul, mul_assoc]
      _ = _ := by
          simp only [← exp_nat_mul, ← exp_add]
          congr 1
          push_cast
          ring
  have h_exponent : 12 * D.f * Real.log D.M + 2 * D.f * D.lossFactorCount * Real.log lossBase +
      12 * (P.constantBound * D.q₁ ^ 2) ≤ D.f * D.m / D.k * D.b := by
    rw [h_lossBase, lossFactorCount]
    exact D.le_of_hasLogBound
  unfold sharpnessVacuumConjugateBound
  grw [h_int, h_vac, ← exp_add, h_exponent]

/-- The local degree conditions give a nonzero scale `t` with conjugates bounded by
`sharpnessVacuumConjugateBound`. At each `p`-adic embedding, a residue indicator at the
level `D.piM` has a coefficient of the prescribed degrees whose normalized norm is at least
`p ^ (-D.localPrimeSumTotal p)`. -/
theorem sharpnessVacuumScale_spec_of_degreeConditions {P : Parameters} (D : Data P)
    (ν : D.Φ × Unit →₀ ℕ) (hl : D.SharpnessDegreeConditions ν)
    (y : Fin 12 × Unit → 𝔸f D.E) (hy : intVacuum D.twelveSpace (finVec y) ≠ 0) :
    let l := fun τ : D.Φ ↦ ν (τ, ())
    let t := D.sharpnessVacuumScale l y
    t ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ t‖ ≤ D.sharpnessVacuumConjugateBound l) ∧
      ∀ 𝔪 : Modulus D.E, 𝔪.ideal = .span {D.piM} → ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ∃ (γ : D.Φ × Fin 12 × Unit →₀ ℕ) (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing),
          (∀ τ : D.Φ, ∑ b : Fin 12, γ (τ, b, ()) = l τ) ∧
          p ^ (-D.localPrimeSumTotal p) ≤ ‖ιₚ
            (P.vacuumScale D.towerExp ^ 12 / t * (∏ τ : D.Φ, (l τ)!) *
            coeff γ (D.twelveTaylor (D.indicatorDatum 𝔪 y₀)))‖ := by
  intro l t
  let J := D.levelFrameIndex
  let w := D.levelFrameVector
  let c := D.levelFrameCopies
  obtain ⟨hw, hc, h_unit⟩ := D.levelFrame_spec
  have h_degree (i : J) : ν.degree * 3 ≤ c i := by
    have h_sum : (ν.degree : ℝ) ≤ D.f * (2 * D.b) := by
      rw [degree_eq_sum, cast_sum]
      calc _ ≤ ∑ x : D.Φ × Unit, (2 * D.b) := sum_le_sum fun x _ ↦ D.le_two_mul_b hl x
        _ = _ := by simp
    rify
    linarith [hc i]
  have hf (p : ℕ) [Fact p.Prime] [PadicPlace p] :
      HasUnitResolutionForm (P := P) (s := D.towerExp) (p := p) w :=
    ⟨D.levelUnitIndex p, fun x ↦ h_unit p x.1⟩
  have h := sharpnessVacuumScale_spec_of_tightFrame D.piMBar D.isSharpnessLevel
    w c hw D.weight ν (fun i ↦ by simpa [Nat.mul_comm] using h_degree i) hf hl.hasSharpnessCouplings y hy
  dsimp only at h
  simpa [t, l, sharpnessVacuumScale, sharpnessVacuumConjugateBound, lossProductAt, lossProduct,
    localPrimeSumTotal, localPrimeSum, weightPrimeSum, partner, Nat.mul_comm 12 D.f] using h

/-- Sharpness. Let `D` be admissible data for the parameters `P`, with `K = ℚ(√-d)` for the prime
`d = P.d` and `E = D.E = P.E D.towerExp` the extension of `K` by the roots of unity of order
`q₁ = D.q₁`. For degrees `l` with `κ ≤ l ≤ κ + x ^ 42` at the weights `κ = D.weight`, the scale
`t = sharpnessVacuumScale D l y` at a nonzero vacuum value is nonzero and has all conjugates at most
`exp (f m b / k)`. At each prime `p` and embedding `ιₚ : ℂ → ℂ_[p]`, there are an exponent `γ` of
degree `l` and a class `y₀` modulo `𝔪 = (π_M)` for which the coefficient of
`twelveTaylor (indicatorDatum 𝔪 y₀)` at `γ`, times `vacuumScale ^ 12 ∏ l!`, has valuation at most
`S_p + v(t)`.

The numbers `x`, `b` are scales and `m`, `r` ranks of `D`, `k = r + 1 - m`, and `π_M = D.piM` is an
integer of `K` of norm `D.M`. -/
theorem sharpnessVacuumScale_spec {P : Parameters} (D : Data P) (l : D.Φ → ℕ)
    (hl : ∀ τ : D.Φ, (D.weight τ : ℝ) ≤ l τ ∧ l τ ≤ (D.weight τ : ℝ) + D.x ^ 42)
    (y : Fin 12 × Unit → 𝔸f D.E) (hy : intVacuum D.twelveSpace (finVec y) ≠ 0) :
    let t := D.sharpnessVacuumScale l y
    t ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ t‖ ≤ exp (D.f * D.m / D.k * D.b)) ∧
      ∀ 𝔪 : Modulus D.E, 𝔪.ideal = .span {D.piM} → ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        ∃ (γ : D.Φ × Fin 12 × Unit →₀ ℕ) (y₀ : Matrix (Fin 12) Unit 𝔪.ResidueRing),
          (∀ τ : D.Φ, ∑ b : Fin 12, γ (τ, b, ()) = l τ) ∧
          p ^ (-D.localPrimeSumTotal p) ≤ ‖ιₚ
            (P.vacuumScale D.towerExp ^ 12 / t * (∏ τ : D.Φ, (l τ)!) *
            coeff γ (D.twelveTaylor (D.indicatorDatum 𝔪 y₀)))‖ := by
  obtain ⟨ν, rfl⟩ : ∃ ν : D.Φ × Unit →₀ ℕ, (fun τ ↦ ν (τ, ())) = l :=
    ⟨equivFunOnFinite.symm fun x ↦ l x.1, rfl⟩
  have hnear : D.IsDegreeInWeightInterval ν := ⟨fun τ ↦ (hl τ).1, fun τ ↦ (hl τ).2⟩
  have hdeg := hnear.toSharpnessDegreeConditions
  obtain ⟨hne, hnorm, hcoeff⟩ := D.sharpnessVacuumScale_spec_of_degreeConditions ν hdeg y hy
  exact ⟨hne, fun σ ↦ (hnorm σ).trans (D.sharpnessVacuumConjugateBound_le hdeg.2.1), hcoeff⟩


end New.Data
