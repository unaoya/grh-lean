module

public import New.ThetaFunction.FormalGroup.Couplings
public import New.NumberTheory.Size.NearPairs
public import New.JetEstimates.Sharpness.ResolutionForms

/-!
# The valuation bound `v(l!) + val₁₂(l) ≤ S_p + 2 ∑ v(B_τ)` for every prime

Let `w` be a tight frame of length `M` with a linear form of unit coefficients, and let `val₆` and
`val₁₂` be the least valuations on six and twelve copies along `w`. This file proves the bound
`v(l!) + val₁₂(l) ≤ S_p + 2 ∑ v(B_τ)` for every prime `p` and every degree `l` satisfying
`New.Data.SharpnessDegreeConditions`.
Here `v` is the `p`-adic valuation and `l! = ∏ l_τ!`.

## Main definitions and results

* `New.Data.leastValLE_twelve`: `v(l!) + val₁₂(l) ≤ S_p + 2 ∑ v(B_τ)` for every prime `p`.

Notions from other files:
* `IsTightFrame w c M`: the `w_i` lie in the lattice `𝔞₀` of `E` and satisfy
  `∑ c_i σ(w_i) conj (τ(w_i)) = M δ_(σ τ)` for all places `σ`, `τ` of the CM type.
* `C.LeastValLE μ c n ν r`: `val_n(ν) ≤ r`, where `val_n(ν)` is the least valuation of a coefficient
  of degree `ν` in a product of `n` copies of `Θ = ∏ θ(μ_i z) ^ c_i` times integral series.
* `chiK P.d p`: the character of `K = ℚ(√-d)`; it is `1`, `-1`, `0` for split, inert, ramified `p`.
* `gammaPrime P.d p`, `partnerExponents P.d p`: the rate `γ_p`, and the set `I_p°` of exponents (the
  odd numbers if `p` is inert, all numbers if `p = d`); `I_p` consists of its positive elements.
* `D.weight τ`, `P.partner D.towerExp p e τ`: the weight `κ(τ)` and the partner `-p ^ e * τ` of a
  place `τ`.
* `l₀ = New.l₀ D.towerExp`: the range of exponents in which the `b`-places are sparse.
* `D.localPrimeSumTotal p`, `D.lossProduct l_τ`: the predicted valuation
  `S_p = ∑ D.localPrimeSum p κ(τ) τ`, and the product `B_τ` of the `n♯ = D.lossFactorCount` integers
  after `(l_τ - n♯)₊`.
* `P.cmCurve`: the curve `ℂ / Ω₀ 𝓞_K`, whose theta series is `θ`.
-/

@[expose] public section

/-!
## The valuation bound on twelve copies

For non-split `p`, six copies carry couplings and six supply the remaining degrees. The three cases
are split `p`, inert `p > k` (all places are coupled with exponent `1`) and non-split `p ≤ k` (the
couplings follow the near pairs `D.IsNearPair`). They cover all primes, as the ramified prime `d` is
at most `k = D.k`.
-/

section SharpnessCases

open MvPowerSeries Finset Nat New.Parameters New.CMLattice

namespace New.Data

variable {P : Parameters}

/-- The degree `l` is near the weights: `κ(τ) ≤ l_τ ≤ κ(τ) + x ^ 42` at every place `τ`, where
`l_τ = l (τ, ())`, `κ(τ) = D.weight τ` and `x = D.x`.
The former name `IsNearWeights` referred to degrees lying close to their weights. -/
structure IsDegreeInWeightInterval (D : Data P) (l : D.Φ × Unit →₀ ℕ) : Prop where
  /-- The degree at `τ` is at least the weight `κ(τ)`. -/
  weight_le (τ : D.Φ) : (D.weight τ : ℝ) ≤ l (τ, ())
  /-- The degree at `τ` exceeds the weight `κ(τ)` by at most `x ^ 42`. -/
  le_weight_add (τ : D.Φ) : l (τ, ()) ≤ (D.weight τ : ℝ) + D.x ^ 42

/-- The local degree bounds and the loss-product valuation needed for the sharpness argument. -/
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
    _ ≤ 6 * D.b / D.k := by grw [show (2 : ℝ) ≤ 6 by norm_num]
    _ ≤ D.lossFactorCount := le_ceil _

/-- At a prime `p` that is inert in `ℚ(√-d)`, `d = P.d` (`χ_K(p) = -1`), the local prime sum
`D.localPrimeSum p κ(τ) τ = ∑ (κ(τ) / p ^ e - κ(-p ^ e * τ))₊` over odd `e` at a place `τ ∈ D.Φ` of
the CM type is at least its term for `e = 1`. -/
lemma posPart_le_localPrimeSum (D : Data P) {p : ℕ} [Fact p.Prime] (h_inert : chiK P.d p = -1)
    (τ : D.Φ) :
    (D.weight τ / p - D.weight (P.partner D.towerExp p 1 τ) : ℝ)⁺ ≤
      D.localPrimeSum p (D.weight τ) τ := by
  have h_ne : p ≠ P.d := ne_of_chiK_ne_zero (by simp [h_inert])
  let t (e : ℕ) : ℝ := if e ∈ positivePartnerExponents P.d p then
    (D.weight τ / p ^ e - D.weight (D.placeOfInt (-p ^ e) * τ))⁺ else 0
  calc _ = t 1 := by simp [t, partner, one_mem_positivePartnerExponents, h_inert]
    _ ≤ ∑' e : ℕ, t e :=
      (D.summable_posPart_sub_weight p (D.weight τ) τ).le_tsum 1 fun e _ ↦ by positivity
    _ = D.localPrimeSum p (D.weight τ) τ := by
      rw [localPrimeSum, piPrimeValuation_of_ne h_ne, one_mul]

/-- Let `p > D.k` be a prime that is inert in `ℚ(√-d)` and let the degrees `l_τ` satisfy the local
sharpness conditions at the weights `κ(τ) = D.weight τ`. Put `i_τ = ⌊(l_τ - n♯)₊ / p⌋` with
`n♯ = D.lossFactorCount = ⌈6 b / k⌉`, and `j_τ = min i_τ l_(-p τ)` with the partner `-p τ` of `τ`.
Then `v(l_τ!) - j_τ` exceeds the local prime sum `D.localPrimeSum p κ(τ) τ = ∑ (κ(τ) / p ^ e - κ(-p
^ e τ))₊` (over odd `e`) by at most `2 v(B_τ)`. -/
lemma padicValNat_factorial_sub_min_le (D : Data P) {p : ℕ} [Fact p.Prime] {l : D.Φ × Unit →₀ ℕ}
    (hl : D.SharpnessDegreeConditions l) (h_inert : chiK P.d p = -1) (hk : D.k < p) (τ : D.Φ) :
    (padicValNat p (l (τ, ()))! : ℝ) -
        (min ((l (τ, ()) - D.lossFactorCount) / p) (l (P.partner D.towerExp p 1 τ, ())) : ℕ) ≤
      D.localPrimeSum p (D.weight τ) τ + 2 * padicValNat p (D.lossProduct (l (τ, ()))) := by
  set i : ℕ := (l (τ, ()) - D.lossFactorCount) / p with hi
  set B : ℕ := D.lossProduct (l (τ, ()))
  have h_fact : padicValNat p i ! ≤ padicValNat p B :=
    (padicValNat_mono_of_dvd (factorial_dvd_factorial (D.div_le_lossFactorCount hl hk _))
      (factorial_ne_zero _)).trans (D.padicValNat_factorial_lossFactorCount_le _)
  have h_val : padicValNat p (l (τ, ()))! ≤ i + 2 * padicValNat p B :=
    calc _ ≤ padicValNat p (l (τ, ()) - D.lossFactorCount)! + padicValNat p B :=
          D.padicValNat_factorial_le_add_lossProduct _
      _ = i + padicValNat p i ! + padicValNat p B := by rw [padicValNat_factorial_eq_div_add]
      _ ≤ i + 2 * padicValNat p B := by lia
  have h_sub_le_weight : ((l (τ, ()) - D.lossFactorCount : ℕ) : ℝ) ≤ D.weight τ := by
    rw [cast_le, tsub_le_iff_right, ← cast_le (α := ℝ), cast_add]
    exact hl.2.2.1 τ
  have h_quot : (i : ℝ) ≤ D.weight τ / p := by grw [hi, cast_div_le, h_sub_le_weight]
  have h_min : (i : ℝ) - (min i (l (P.partner D.towerExp p 1 τ, ())) : ℕ) ≤
      (D.weight τ / p - D.weight (P.partner D.towerExp p 1 τ) : ℝ)⁺ := by
    rw [cast_min, ← max_sub_sub_left, sub_self]
    exact max_le (posPart_nonneg _) ((sub_le_sub h_quot (hl.1 _)).trans (le_posPart _))
  rw [← cast_le (α := ℝ), cast_add, cast_mul, cast_ofNat] at h_val
  linarith [D.posPart_le_localPrimeSum h_inert τ]

/-- For `l = ν' + ν'' + η` and `p ≥ 3`, the factorial valuations satisfy
`v(l!) ≤ v(ν'! ν''! η!) + 3 f (log b + 2)` when each degree is at most `2 b`.
Here `f = D.f` is the number of infinite places and
`log b = D.logB` is the logarithm of the weight `b = D.b` at the `b`-places; the number
`3 (log b + 2)` bounds the valuation of a multinomial coefficient. -/
lemma sum_padicValNat_factorial_le_add (D : Data P) {p : ℕ} [Fact p.Prime] {l : D.Φ × Unit →₀ ℕ}
    (hl : D.SharpnessDegreeConditions l) (hp3 : 3 ≤ p) {ν' ν'' η : D.Φ × Unit →₀ ℕ}
    (h_decomp : l = ν' + ν'' + η) :
    ∑ x : D.Φ × Unit, (padicValNat p (l x)! : ℝ) ≤
      ∑ x : D.Φ × Unit, (padicValNat p (ν' x)! : ℝ) +
        ∑ x : D.Φ × Unit, (padicValNat p (ν'' x)! : ℝ) +
        ∑ x : D.Φ × Unit, (padicValNat p (η x)! : ℝ) + 3 * D.f * (D.logB + 2) := by
  subst h_decomp
  have h_place (x : D.Φ × Unit) : (padicValNat p ((ν' + ν'' + η) x)! : ℝ) ≤
      padicValNat p (ν' x)! + padicValNat p (ν'' x)! + padicValNat p (η x)! + 3 * (D.logB + 2) :=
    D.padicValNat_factorial_add_add_le hp3 (D.le_two_mul_b hl x)
  refine (sum_le_sum fun x _ ↦ h_place x).trans_eq ?_
  simp [sum_add_distrib, mul_left_comm, mul_assoc]

/-- Comparison with the predicted valuation `S_p = D.localPrimeSumTotal p`, the sum over the
places `τ` of `v(π_p) ∑ (κ(τ) / p ^ e - κ(-p ^ e τ))₊` over `e ∈ I_p`, where `κ = D.weight` and
`v(π_p)` is `1/2` for `p = d` and `1` otherwise. The set `I_p` consists of the odd numbers if `p`
is inert in `ℚ(√-d)`, of all positive numbers if `p = d`, and is empty if `p` splits. Let
`p ≤ k = D.k` be a prime and `l` a degree satisfying the local sharpness conditions. Suppose
every near pair `(τ, e')` has `e' = e τ` and `j τ = ⌊l_τ / p ^ e'⌋`; near means that `e' ∈ I_p`,
that `e' < l₀ / 2`, where `l₀` is the least power of `3` above `27 * D.towerExp`, and that `τ`
and its partner `-p ^ e' * τ` are `b`-places, that is, lie in `D.bPlaces`, where the weight is
`b = D.b`. Then `γ_p |l| - |j| + 3 f (log b + 2) ≤ S_p + ∑ v(B_τ)`, where
`γ_p = gammaPrime P.d p` is `0`, `p / (p² - 1)`, `1 / (2 p - 2)` for split, inert, ramified `p`,
`f = D.f` is the number of infinite places, `log b = D.logB` and `B_τ = D.lossProduct l_τ` is the
product of the `n♯ = D.lossFactorCount` integers after `(l_τ - n♯)₊`. -/
lemma gammaPrime_mul_degree_sub_le_localPrimeSumTotal_add (D : Data P) {p : ℕ} [Fact p.Prime]
    {l : D.Φ × Unit →₀ ℕ} (hl : D.SharpnessDegreeConditions l) (hk : p ≤ D.k) {e j : D.Φ → ℕ}
    (h_exponent : ∀ (τ : D.Φ) (e' : ℕ), D.IsNearPair p τ e' → e' = e τ)
    (h_floor : ∀ (τ : D.Φ) (e' : ℕ), D.IsNearPair p τ e' → j τ = l (τ, ()) / p ^ e') :
    gammaPrime P.d p * l.degree - ∑ τ : D.Φ, (j τ : ℝ) + 3 * D.f * (D.logB + 2) ≤
      D.localPrimeSumTotal p + ∑ τ : D.Φ, (padicValNat p (D.lossProduct (l (τ, ()))) : ℝ) := by
  set γ : ℝ := gammaPrime P.d p
  have hγ : γ ≤ 1 := gammaPrime_le_one P.d p
  have h_excess : γ * l.degree ≤ γ * ∑ τ : D.Φ, (D.weight τ : ℝ) + ∑ τ : D.Φ, ((l (τ, ()) : ℝ) - D.weight τ) := by
    simp only [Finsupp.degree_eq_sum, cast_sum, Fintype.sum_prod_type, Fintype.sum_unique, mul_sum,
      ← sum_add_distrib]
    refine sum_le_sum fun τ _ ↦ ?_
    linarith [mul_le_of_le_one_left (sub_nonneg.2 (hl.1 τ)) hγ]
  have h_weights_sub_predicted :
      γ * ∑ τ : D.Φ, (D.weight τ : ℝ) - D.localPrimeSumTotal p ≤ ∑ τ : D.Φ, D.partnerMinSum p τ :=
    (D.mul_sum_weight_sub_localPrimeSumTotal p).trans_le <|
      mul_le_of_le_one_left (sum_nonneg fun τ _ ↦ D.partnerMinSum_nonneg τ)
        (piPrimeValuation_le_one P.d p)
  have h_place (τ : D.Φ) : 3 * (D.logB + 2) + ((l (τ, ()) : ℝ) - D.weight τ) + D.partnerMinSum p τ - j τ ≤
      padicValNat p (D.lossProduct (l (τ, ()))) := by
    have h_min : D.partnerMinSum p τ ≤ j τ + 1 + l₀ D.towerExp * (D.a / D.x₁) + 2 * D.b /
      (D.k * p) := by
      refine D.partnerMinSum_le (e₀ := e τ) (cast_nonneg _) fun e' he' ↦ ⟨h_exponent τ e' he', ?_⟩
      calc (D.weight τ : ℝ) / p ^ e' ≤ l (τ, ()) / (p ^ e' : ℕ) := by grw [hl.1 τ, cast_pow]
        _ ≤ j τ + 1 := by grw [h_floor τ e' he', ← floor_div_eq_div (K := ℝ), ← lt_floor_add_one]
    linarith [hl.2.2.2 p hk τ]
  have h_sum : ∑ τ : D.Φ, (3 * (D.logB + 2) + ((l (τ, ()) : ℝ) - D.weight τ) + D.partnerMinSum p τ - j τ) ≤
      ∑ τ : D.Φ, (padicValNat p (D.lossProduct (l (τ, ()))) : ℝ) :=
    sum_le_sum fun τ _ ↦ h_place τ
  have h_count : ∑ _τ : D.Φ, 3 * (D.logB + 2) = 3 * D.f * (D.logB + 2) := by
    simp [mul_left_comm, mul_assoc]
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, h_count] at h_sum
  linarith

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

/-- Left multiplication by the place of `-p ^ e` sends a place to its partner. The lemma
`partner_bijective` expressed the invertibility of this multiplication. -/
noncomputable def partnerEquiv (D : Data P) (p e : ℕ) : D.Φ ≃ D.Φ :=
  Equiv.mulLeft (P.placeOfInt D.towerExp (-p ^ e))

/-- At `τ`, the equivalence `partnerEquiv` evaluates to `P.partner D.towerExp p e τ`. -/
@[simp]
lemma partnerEquiv_apply (D : Data P) (p e : ℕ) (τ : D.Φ) :
    D.partnerEquiv p e τ = P.partner D.towerExp p e τ := rfl

/-- Let `p` be a prime greater than `k = D.k`, and let `l` satisfy the local sharpness conditions.
The couplings `z_τ ^ p * z_(-p τ)` at all places
`τ` are used `j τ = min ⌊(l_τ - n♯)₊ / p⌋ l_(-p τ)` times each. Together they have total degree at
most `l`. -/
lemma powerDegree_add_partnerDegree_le_of_k_lt (D : Data P) {p : ℕ} [Fact p.Prime]
    {l : D.Φ × Unit →₀ ℕ} (hl : D.SharpnessDegreeConditions l) (hk : D.k < p) {j : D.Φ → ℕ}
    (hj : ∀ τ : D.Φ, j τ = min ((l (τ, ()) - D.lossFactorCount) / p)
      (l (P.partner D.towerExp p 1 τ, ()))) :
    powerDegree p univ 1 j + partnerDegree (P.partner D.towerExp p) univ 1 j ≤ l := by
  classical
  -- At `t = -p τ` the two degrees add up to `p j_t + j_τ ≤ (l_t - n♯)₊ + min n♯ l_t = l_t`.
  rintro ⟨t, ⟨⟩⟩
  let τ := (D.partnerEquiv p 1).symm t
  have ht : P.partner D.towerExp p 1 τ = t := (D.partnerEquiv p 1).apply_symm_apply t
  rw [← ht]
  have h_power : p * j (P.partner D.towerExp p 1 τ) ≤
      l (P.partner D.towerExp p 1 τ, ()) - D.lossFactorCount := by grw [hj, min_le_left, mul_div_le]
  have h_partner : j τ ≤ min D.lossFactorCount (l (P.partner D.towerExp p 1 τ, ())) := by
    grw [hj, D.div_le_lossFactorCount hl hk (τ, ())]
  have h_inj {a b : D.Φ} : P.partner D.towerExp p 1 a = P.partner D.towerExp p 1 b ↔ a = b :=
    (D.partnerEquiv p 1).injective.eq_iff
  have h_end : partnerDegree (P.partner D.towerExp p) univ 1 j (P.partner D.towerExp p 1 τ, ()) =
      j τ := by
    simp [partnerDegree_apply, h_inj, filter_eq']
  rw [Finsupp.add_apply, powerDegree_apply_of_mem (mem_univ _), h_end, Pi.one_apply, pow_one]
  lia

/-- Let `D` be admissible data for the parameters `P`, `p` a prime that splits in `ℚ(√-d)`
(`d = P.d`), `w` vectors of `D.E` with multiplicities `c`, and suppose that the linear form of
`w i₀` has unit coefficients in `ℂ_p` at all places `τ ∈ D.Φ`. Then `v(l!) + val₁₂(l) ≤ S_p` for
every degree `l`, and `S_p = D.localPrimeSumTotal p` is zero. -/
lemma leastValLE_twelve_of_split (D : Data P) {p : ℕ} [Fact p.Prime] {l : D.Φ × Unit →₀ ℕ}
    [PadicPlace p] {J : Type} [Fintype J] {w : J → D.E} {c : J → ℕ}
    {i₀ : J} (h_unit : ∀ x : D.Φ × Unit, ‖(P.resolutionForms D.towerExp w i₀ x : ℂ_[p])‖ = 1)
    (h_split : chiK P.d p = 1) :
    P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 12 l
      (D.localPrimeSumTotal p - ∑ x : D.Φ × Unit, (padicValNat p (l x)! : ℝ)) := by
  have hS : D.localPrimeSumTotal p = 0 := by
    simp [localPrimeSumTotal, localPrimeSum, positivePartnerExponents_of_split h_split]
  have h_six : P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 6 l
      (0 - ∑ x : D.Φ × Unit, (padicValNat p (l x)! : ℝ)) := by
    simpa only [gammaPrime_of_split h_split, zero_mul] using
      P.cmCurve.leastValLE_of_unit_coefficients c h_unit l
  simpa only [hS, zero_add] using (leastValLE_zero (n := 6)).add h_six

/-- Let `D` be admissible data for the parameters `P` and `p` a prime above `k = D.k = r + 1 - m`
that is inert in `ℚ(√-d)`, `d = P.d`. Let `w` be a tight frame of length `M = D.M` with
multiplicities `c`, and let `l` satisfy the local sharpness conditions.
Then `v(l!) + val₁₂(l) ≤ S_p + 2 ∑ v(B_τ)`. -/
lemma leastValLE_twelve_of_lt (D : Data P) {p : ℕ} [hp : Fact p.Prime] {l : D.Φ × Unit →₀ ℕ}
    (hl : D.SharpnessDegreeConditions l) [PadicPlace p] {J : Type} [Fintype J] {w : J → D.E} {c : J → ℕ}
    (hw : IsTightFrame w c D.M) (h_inert : chiK P.d p = -1) (hk : D.k < p) :
    P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 12 l
      (D.localPrimeSumTotal p + 2 * ∑ x : D.Φ × Unit, (padicValNat p (D.lossProduct (l x)) : ℝ) -
        ∑ x : D.Φ × Unit, (padicValNat p (l x)! : ℝ)) := by
  have h13 : 13 ≤ p := P.thirteen_le_of_chiK_ne_one hp.out (by norm_num [h_inert])
  let j (τ : D.Φ) : ℕ := min ((l (τ, ()) - D.lossFactorCount) / p)
    (l (P.partner D.towerExp p 1 τ, ()))
  -- All places are coupled with `e_τ = 1`; this is allowed as `τ ↦ -p τ` is a bijection.
  have h_family : IsCouplingFamily (P.partner D.towerExp p) univ 1 := by
    refine ⟨fun _ _ ↦ odd_one, fun τ _ τ₁ _ e' he' h_odd h_end ↦ ?_⟩
    obtain rfl : e' = 1 := le_antisymm he' h_odd.pos
    exact ⟨(D.partnerEquiv p 1).injective h_end, rfl⟩
  let ν := powerDegree p univ 1 j + partnerDegree (P.partner D.towerExp p) univ 1 j
  let η := l - ν
  have h_decomp : l = ν + η :=
    (add_tsub_cancel_of_le (D.powerDegree_add_partnerDegree_le_of_k_lt (j := j) hl hk
      fun _ ↦ rfl)).symm
  obtain ⟨ϖ, h_root⟩ := P.cmCurve.exists_formalParamScale (p := p)
  obtain ⟨hϖ, h_lam_unit, h_normal⟩ := D.hasNormalForm_resolutionForms_atRoot hw h_inert h_root
  have h_couple : P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 6
      (powerDegree p univ 1 j + partnerDegree (P.partner D.towerExp p) univ 1 j)
        (-∑ τ : D.Φ, (j τ : ℝ)) :=
    (P.cmCurve.leastValLE_six_of_isCouplingFamily h_inert (by lia)
      (D.norm_resolutionForms_le_one hw) hϖ h_lam_unit h_normal h_family j).1
  -- The last six copies supply the remaining degree `η` at valuation at most `0`.
  have h_twelve : P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 12 l
      (-∑ τ : D.Φ, (j τ : ℝ)) := by
    simpa only [h_decomp, add_zero] using
      h_couple.add (D.leastValLE_six_zero_of_inert hw h_inert η)
  refine h_twelve.mono ?_
  have h_sum : ∑ τ : D.Φ, (padicValNat p (l (τ, ()))! : ℝ) - ∑ τ : D.Φ, (j τ : ℝ) ≤
      D.localPrimeSumTotal p + 2 * ∑ τ : D.Φ, (padicValNat p (D.lossProduct (l (τ, ()))) : ℝ) := by
    rw [localPrimeSumTotal, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_le_sum fun τ _ ↦ D.padicValNat_factorial_sub_min_le hl h_inert hk τ
  simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  linarith

/-- For primes `p ≠ d`, the Legendre symbol `chiK d p = (p / d)` is `-1` unless it is `1`. -/
lemma _root_.New.chiK_eq_neg_one_of_ne {d : ℕ} [Fact d.Prime] {p : ℕ} [Fact p.Prime]
    (h_ne : p ≠ d) (h_nonsplit : chiK d p ≠ 1) : chiK d p = -1 := by
  simpa [h_ne, h_nonsplit] using chiK_cases d p

/-- Let `D` be admissible data for the parameters `P`, `p` a prime with `2 < p ≤ k = D.k` that does
not split in `ℚ(√-d)`, `w` a tight frame of length `M = D.M` with multiplicities `c`, and `(τ, e τ)`
a near pair for each `τ ∈ Φ₀`: `e τ` lies in `I_p`, `e τ < l₀ / 2` with `l₀` the least power of `3`
above `27 * D.towerExp`, and `τ` and its partner `-p ^ e τ * τ` lie in the set `D.bPlaces` of places
of weight `b`. Let `ν'`, `ν''` be the degrees of the two factors of the couplings
`z_τ ^ p ^ e τ * z_(-p ^ e τ * τ)`, used `j τ` times. Let `val₆(ν)` be the least valuation of a
coefficient of total degree `ν = ν' + ν''` in a product of six copies of series `H Θ`, with `Θ` the
theta product along the forms `P.resolutionForms D.towerExp w` and `H` integral. Then
`v(ν'! ν''!) + val₆(ν) ≤ γ_p |ν| - |j|`. -/
lemma leastValLE_six_of_isNearPair (D : Data P) {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {J : Type} [Fintype J] {w : J → D.E} {c : J → ℕ} (hw : IsTightFrame w c D.M)
    (h_nonsplit : chiK P.d p ≠ 1) (hp2 : 2 < p) (hk : p ≤ D.k) {Φ₀ : Finset D.Φ} {e : D.Φ → ℕ}
    (he : ∀ τ ∈ Φ₀, D.IsNearPair p τ (e τ)) (j : D.Φ → ℕ) :
    P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 6
      (powerDegree p Φ₀ e j + partnerDegree (P.partner D.towerExp p) Φ₀ e j)
      (gammaPrime P.d p *
          (powerDegree p Φ₀ e j + partnerDegree (P.partner D.towerExp p) Φ₀ e j).degree -
        ∑ τ ∈ Φ₀, (j τ : ℝ) - ∑ x : D.Φ × Unit, (padicValNat p (powerDegree p Φ₀ e j x)! : ℝ) -
        ∑ x : D.Φ × Unit,
          (padicValNat p (partnerDegree (P.partner D.towerExp p) Φ₀ e j x)! : ℝ)) := by
  rcases Φ₀.eq_empty_or_nonempty with rfl | ⟨τ, hτ⟩
  · -- Without near pairs, in particular for `p = d`, the degree is `0`.
    simpa [powerDegree, partnerDegree] using leastValLE_zero
  have h_inert : chiK P.d p = -1 := (he τ hτ).inert
  obtain ⟨ϖ, h_root⟩ := P.cmCurve.exists_formalParamScale (p := p)
  obtain ⟨hϖ, h_lam_unit, h_normal⟩ := D.hasNormalForm_resolutionForms_atRoot hw h_inert h_root
  exact (P.cmCurve.leastValLE_six_of_isCouplingFamily h_inert hp2 (D.norm_resolutionForms_le_one hw)
    hϖ h_lam_unit h_normal (D.isCouplingFamily_of_isNearPair h_nonsplit hk he) j).2

/-- Let `D` be admissible data for the parameters `P`, with the CM field `E = D.E` and its places
`τ ∈ D.Φ`, and `p ≤ k = D.k` a prime that does not split in `ℚ(√-d)`, `d = P.d`, with `ℂ` read in
`ℂ_p` by the homomorphism `ιₚ` of `PadicPlace p`. Let `w` be a tight frame of length `M = D.M` with
multiplicities `c` such that the form of `w i₀` has unit coefficients, and let `l` satisfy the local sharpness
conditions. Then `v(l!) + val₁₂(l) ≤ S_p + ∑ v(B_τ)`. -/
lemma leastValLE_twelve_localPrimeSumTotal_of_le (D : Data P) {p : ℕ} [hp : Fact p.Prime]
    {l : D.Φ × Unit →₀ ℕ}
    (hl : D.SharpnessDegreeConditions l) [PadicPlace p] {J : Type} [Fintype J] {w : J → D.E} {c : J → ℕ}
    (hw : IsTightFrame w c D.M)
    {i₀ : J} (h_unit : ∀ x : D.Φ × Unit, ‖(P.resolutionForms D.towerExp w i₀ x : ℂ_[p])‖ = 1)
    (h_nonsplit : chiK P.d p ≠ 1) (hk : p ≤ D.k) :
    P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 12 l
      (D.localPrimeSumTotal p + ∑ x : D.Φ × Unit, (padicValNat p (D.lossProduct (l x)) : ℝ) -
        ∑ x : D.Φ × Unit, (padicValNat p (l x)! : ℝ)) := by
  classical
  have h13 : 13 ≤ p := P.thirteen_le_of_chiK_ne_one hp.out h_nonsplit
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
  set ν' : D.Φ × Unit →₀ ℕ := powerDegree p Φ₀ e j
  set ν'' : D.Φ × Unit →₀ ℕ := partnerDegree (P.partner D.towerExp p) Φ₀ e j
  let η := l - (ν' + ν'')
  have h_decomp : l = ν' + ν'' + η :=
    (add_tsub_cancel_of_le
      (D.powerDegree_add_partnerDegree_le_of_isNearPair hl h_nonsplit hk he hj_mem)).symm
  set γ : ℝ := gammaPrime P.d p
  let v (ν : D.Φ × Unit →₀ ℕ) : ℝ := ∑ x : D.Φ × Unit, (padicValNat p (ν x)! : ℝ)
  have h_couple : P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 6 (ν' + ν'')
      (γ * (ν' + ν'').degree - ∑ τ ∈ Φ₀, (j τ : ℝ) - v ν' - v ν'') :=
    D.leastValLE_six_of_isNearPair hw h_nonsplit (by lia) hk he j
  -- The last six copies supply the remaining degree `η` at the rate `γ`.
  have h_twelve : P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 12 l
      (γ * l.degree - ∑ τ : D.Φ, (j τ : ℝ) - v ν' - v ν'' - v η) := by
    have h_j : ∑ τ ∈ Φ₀, (j τ : ℝ) = ∑ τ : D.Φ, (j τ : ℝ) :=
      sum_subset (subset_univ _) fun τ _ hτ ↦ cast_eq_zero.2 (ite_eq_right hτ)
    rw [← h_j, h_decomp]
    refine (h_couple.add (P.cmCurve.leastValLE_of_unit_coefficients c h_unit η)).mono (le_of_eq ?_)
    rw [map_add _ _ η, cast_add]
    ring
  -- Replace `l!` by `ν'! ν''! η!`.
  have h_legendre : v l ≤ v ν' + v ν'' + v η + 3 * D.f * (D.logB + 2) :=
    D.sum_padicValNat_factorial_le_add hl (by lia) h_decomp
  have h_compare : γ * l.degree - ∑ τ : D.Φ, (j τ : ℝ) + 3 * D.f * (D.logB + 2) ≤
      D.localPrimeSumTotal p + ∑ x : D.Φ × Unit, (padicValNat p (D.lossProduct (l x)) : ℝ) := by
    simpa [Fintype.sum_prod_type] using
      D.gammaPrime_mul_degree_sub_le_localPrimeSumTotal_add hl hk h_exponent h_floor
  exact h_twelve.mono (by linarith)

/-- Let `w` be a tight frame of length `M = D.M` with multiplicities `c` such that the form of
`w i₀` has unit coefficients, and let `l` satisfy the local sharpness conditions. Then `v(l!) + val₁₂(l) ≤ S_p + 2 ∑ v(B_τ)`. -/
lemma leastValLE_twelve (D : Data P) {p : ℕ} [Fact p.Prime] {l : D.Φ × Unit →₀ ℕ}
    (hl : D.SharpnessDegreeConditions l) [PadicPlace p] {J : Type} [Fintype J] {w : J → D.E} {c : J → ℕ}
    (hw : IsTightFrame w c D.M)
    {i₀ : J} (h_unit : ∀ x : D.Φ × Unit, ‖(P.resolutionForms D.towerExp w i₀ x : ℂ_[p])‖ = 1) :
    P.cmCurve.LeastValLE (p := p) (P.resolutionForms D.towerExp w) c 12 l
      (D.localPrimeSumTotal p + 2 * ∑ x : D.Φ × Unit, (padicValNat p (D.lossProduct (l x)) : ℝ) -
        ∑ x : D.Φ × Unit, (padicValNat p (l x)! : ℝ)) := by
  have h_nonneg : 0 ≤ ∑ x : D.Φ × Unit, (padicValNat p (D.lossProduct (l x)) : ℝ) := by positivity
  by_cases h_split : chiK P.d p = 1
  · exact (D.leastValLE_twelve_of_split h_unit h_split).mono (by linarith)
  rcases lt_or_ge D.k p with hk | hk
  · -- As `d ≤ k`, a non-split prime `p > k` is inert.
    have hd : P.d < p := D.nat_le_of_hasLogBound.trans_lt hk
    exact D.leastValLE_twelve_of_lt hl hw (chiK_eq_neg_one_of_ne hd.ne' h_split) hk
  · exact (D.leastValLE_twelve_localPrimeSumTotal_of_le hl hw h_unit h_split hk).mono (by linarith)

end New.Data

end SharpnessCases
