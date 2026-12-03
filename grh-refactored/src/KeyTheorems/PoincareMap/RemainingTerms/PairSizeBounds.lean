module

public import KeyTheorems.PoincareMap.RemainingTerms.Count.Count
public import KeyTheorems.PoincareMap.Terms.Contributing.TermStructure
public import KeyTheorems.PoincareMap.RemainingTerms.Schur.Size.RemainingTermsSize

/-!
# Bounds for the sizes of pairs of remaining terms

The pair discriminant, the number of near pairs, and the Schur bound give estimates on the
sum of products of term sizes. Pairs with different links, or with a vanishing term
discriminant, contribute at most the bound from the identity second moment. For pairs
with equal links and nonzero discriminants the estimate uses the norm of the primes
at which the frames meet.

## Relation to the literature

Source: new. Part of the bound for the remaining terms of the Poincaré map estimate, shown for this
proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

open ENNReal Fin Finset Module

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

/-- The common lattice of a near pair (two near representative terms over one block whose `s`
agrees) has discriminant at least `1`. -/
lemma IsNearPairOverAgreeingBlock.one_le_pairDiscriminant {E : Type} [Field E] [CMType E]
    {𝔰 : Shape} {S : BesselSeriesData E 𝔰} [HasPrimitiveRoot5040 E] {c c' : S.Classes} {q : S.G E × S.G E}
    (hq : S.IsNearPairOverAgreeingBlock c c' q) : 1 ≤ S.pairDiscriminant c c' q.1 q.2 := by
  obtain ⟨⟨-, h_cell⟩, ⟨-, h_cell'⟩, s, h_agrees, h_over, h_over'⟩ := hq
  exact BesselSeriesData.one_le_pairDiscriminant h_agrees h_over h_over' h_cell h_cell'

/-- For a near pair `(γ, γ')`, the square of the discriminant of the common lattice is at most
`(2 / M) ^ (2 i f)` times the product of the two gauges, where `i` is the codimension in each link
(`PoincareMap.link`) of the intersection of the links, `M = S.M` is the congruence level and `f` is the
number of infinite places. -/
lemma IsNearPairOverAgreeingBlock.pairDiscriminant_sq_le {E : Type} [Field E] [CMType E]
    {𝔰 : Shape} {S : BesselSeriesData E 𝔰} [HasPrimitiveRoot5040 E]
    {c c' : S.Classes} {γ γ' : S.G E} (hq : S.IsNearPairOverAgreeingBlock c c' (γ, γ')) :
    S.pairDiscriminant c c' γ γ' ^ 2 ≤
      (2 / S.M) ^ (2 * S.linkCorank γ γ' * numInfPlaces E) *
        (S.congruenceScaledGauge (S.cellRank γ) c c' γ * S.congruenceScaledGauge (S.cellRank γ') c c' γ') := by
  obtain ⟨⟨-, h_cell⟩, ⟨-, h_cell'⟩, s, h_agrees, h_over, h_over'⟩ := hq
  simpa only [ite_self, Nat.cast_one, mul_one] using
    BesselSeriesData.pairDiscriminant_sq_le h_agrees (one_le_frameIntersectionPlaceNormProd s) h_over h_over' h_cell h_cell'

private lemma pow_mul_le_of_sq_le_inv_pow_mul {a d B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    {m : ℕ} (h_sq : d ^ 2 ≤ a⁻¹ ^ (2 * m) * (B * B)) : a ^ m * d ≤ B := by
  refine le_of_sq_le_sq ?_ hB
  calc (a ^ m * d) ^ 2 = d ^ 2 * (a ^ m) ^ 2 := by ring
    _ = d ^ 2 * a ^ (2 * m) := by rw [← pow_mul, Nat.mul_comm m 2]
    _ ≤ (a⁻¹ ^ (2 * m) * (B * B)) * a ^ (2 * m) :=
      mul_le_mul_of_nonneg_right h_sq (by positivity)
    _ = B ^ 2 := by
      rw [inv_pow]
      field_simp

/-- Let `S` be data of the filling theorem that satisfy the standing hypotheses `S.HasLevelAndSizeBounds`.
Let `(γ, γ')` be a near pair over the classes `c`, `c'`. Its common lattice has corank at most `n³`
and discriminant at most `S.discriminantBound = b ^ (n³ f)`. -/
lemma IsNearPairOverAgreeingBlock.corank_le_and_pairDiscriminant_le {E : Type} [Field E] [CMType E]
    {𝔰 : Shape} {S : BesselSeriesData E 𝔰} [HasPrimitiveRoot5040 E] [S.HasLevelAndSizeBounds]
    {c c' : S.Classes} {γ γ' : S.G E} (hq : S.IsNearPairOverAgreeingBlock c c' (γ, γ')) :
    𝔰.k - finrank E (commonLinkX₀Projection γ γ') ≤ 𝔰.n ^ 3 ∧
    S.pairDiscriminant c c' γ γ' ≤ S.discriminantBound := by
  -- With `i` the corank of the links and `d` the discriminant, the gain and the bound for the
  -- gauges give `(M / 2) ^ (i f) * d ≤ b ^ (n³ f)`, where `d ≥ 1` and `M / 2 ≥ b ^ 18`.
  set j : Fin (𝔰.ϱ + 2) := S.cellRank γ
  set j' : Fin (𝔰.ϱ + 2) := S.cellRank γ'
  set i : ℕ := S.linkCorank γ γ'
  set d : ℝ := S.pairDiscriminant c c' γ γ'
  have h_one_le_d : 1 ≤ d := hq.one_le_pairDiscriminant
  have h_gain : d ^ 2 ≤ (2 / S.M) ^ (2 * i * numInfPlaces E) *
      (S.congruenceScaledGauge j c c' γ * S.congruenceScaledGauge j' c c' γ') := hq.pairDiscriminant_sq_le
  obtain ⟨⟨⟨h_near, -⟩, h_cell⟩, ⟨⟨h_near', -⟩, h_cell'⟩, s, -, h_over, h_over'⟩ := hq
  have h_corank : 𝔰.k ≤ finrank E (commonLinkX₀Projection γ γ') + i + (j - 𝔰.ϱ) :=
    le_finrank_commonLinkX₀Projection_add h_cell γ'
  have h_gauge_pos' : 0 < S.congruenceScaledGauge j' c c' γ' := congruenceScaledGauge_pos h_over' h_cell'
  have h_bound : 0 ≤ S.discriminantBound :=
    h_gauge_pos'.le.trans (h_near'.congruenceScaledGauge_le h_over' h_cell')
  have hM : 2 ≤ S.M := two_le_M
  have hb₂ : 2 ≤ S.b := two_le_b
  have h_ratio : (2 / S.M : ℝ) ≤ (S.b ^ 18)⁻¹ := by
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    calc
      2 * S.b ^ 18 ≤ S.b ^ 19 := by grw [hb₂, ← pow_succ']
      _ ≤ (S.M : ℝ) := S.le_M
  have h_pow_mul_disc_le : S.b ^ (18 * i * numInfPlaces E) * d ≤ S.discriminantBound := by
    have h_sq :
        d ^ 2 ≤ (S.b ^ 18)⁻¹ ^ (2 * (i * numInfPlaces E)) *
          (S.discriminantBound * S.discriminantBound) := by
      rw [← Nat.mul_assoc]
      grw [h_gain, h_near.congruenceScaledGauge_le h_over h_cell,
        h_near'.congruenceScaledGauge_le h_over' h_cell', h_ratio]
    simpa only [← pow_mul, ← Nat.mul_assoc] using
      pow_mul_le_of_sq_le_inv_pow_mul (by positivity) h_bound h_sq
  refine ⟨?_,
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ S.one_le_b)).trans h_pow_mul_disc_le⟩
  have h_exp : 18 * i * numInfPlaces E ≤ 𝔰.n ^ 3 * numInfPlaces E :=
    (pow_le_pow_iff_right₀ (by linarith : 1 < S.b)).1
      ((le_mul_of_one_le_right (by positivity) h_one_le_d).trans h_pow_mul_disc_le)
  have h_codim : 18 * i ≤ 𝔰.n ^ 3 := Nat.le_of_mul_le_mul_right h_exp NeZero.one_le
  have h_rank_excess_le : j.val - 𝔰.ϱ ≤ 1 := by lia
  have h_cube : 𝔰.n ≤ 𝔰.n ^ 3 := Nat.le_self_pow three_ne_zero _
  have h_ϱ_large : 10 ^ 5 ≤ 𝔰.ϱ := S.ten_pow_five_le_varrho
  lia

/-- A near pair (two near representative terms over one block whose `s` agrees) lies in
`S.boundedDiscNearPairs l c c'`, the set of near pairs of corank `l` and bounded discriminant, for
`l` the corank of its common lattice. -/
lemma IsNearPairOverAgreeingBlock.mem_boundedDiscNearPairs {E : Type} [Field E] [CMType E]
    {𝔰 : Shape} {S : BesselSeriesData E 𝔰} [HasPrimitiveRoot5040 E] [S.HasLevelAndSizeBounds] {c c' : S.Classes}
    {γ γ' : S.G E} (hq : S.IsNearPairOverAgreeingBlock c c' (γ, γ')) :
    (γ, γ') ∈ S.boundedDiscNearPairs (𝔰.k - finrank E (commonLinkX₀Projection γ γ')) c c' :=
  have h_rank : finrank E (commonLinkX₀Projection γ γ') ≤ 𝔰.k :=
    (Submodule.finrank_le _).trans (by simp)
  ⟨hq, Nat.add_sub_cancel' h_rank, hq.corank_le_and_pairDiscriminant_le.right⟩

/-- Let `S` be data of the filling theorem that satisfy the standing hypotheses `S.HasLevelAndSizeBounds`.
Let `c`, `c'` be classes and `γ` a rational point of cell rank `j = S.cellRank γ` whose gauge
`G = S.congruenceScaledGauge j c c' γ` is positive. If the constant `S.cellRankSecondMoment j` is at most `D`,
then the square of the size `S.orbitBoundAtMaxGauge c c' γ` is at most `τ⁴ D / (n_p G ^ k)`. -/
lemma orbitBoundAtMaxGauge_sq_le {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}
    [S.HasLevelAndSizeBounds] {c c' : S.Classes} {γ : S.G E} {D : ℝ}
    (h_gauge_pos : 0 < S.congruenceScaledGauge (S.cellRank γ) c c' γ)
    (hD : S.cellRankSecondMoment (S.cellRank γ) ≤ D) :
    S.orbitBoundAtMaxGauge c c' γ ^ 2 ≤
      S.tailScale ^ 4 * D / (S.normalizedBesselOrderTimesClassCount * S.congruenceScaledGauge (S.cellRank γ) c c' γ ^ 𝔰.k) := by
  have h_normalizedBesselOrderTimesClassCount_pos : 0 < S.normalizedBesselOrderTimesClassCount := normalizedBesselOrderTimesClassCount_pos
  have h_moment_nonneg : 0 ≤ S.cellRankSecondMoment (S.cellRank γ) :=
    cellRankSecondMoment_nonneg _
  rw [orbitBoundAtMaxGauge, orbitBound, ← congruenceScaledGauge, mul_pow, Real.sq_sqrt (by positivity)]
  grw [hD]
  exact le_of_eq (by ring)

-- Keeps definitional checks from unfolding the finite sums.
/-- Let `S` be data of the filling theorem that satisfy the standing hypotheses `S.HasLevelAndSizeBounds`.
Let `(γ, γ')` be a near pair over the classes `c`, `c'` and `d` the discriminant of its common
lattice `S.pairLattice`. Let `η > 0`. If `(d η)²` is at most the product of the two gauges and the
constants `S.cellRankSecondMoment` of both cell ranks are at most `D`, then the product of the sizes
`S.orbitBoundAtMaxGauge` is at most `τ⁴ D η ^ (-k) d ^ (-k) / n_p`. -/
lemma IsNearPairOverAgreeingBlock.orbitBoundAtMaxGauge_mul_le {E : Type} [Field E] [CMType E]
    {𝔰 : Shape} {S : BesselSeriesData E 𝔰} [HasPrimitiveRoot5040 E] [S.HasLevelAndSizeBounds] {c c' : S.Classes}
    {γ γ' : S.G E} (hq : S.IsNearPairOverAgreeingBlock c c' (γ, γ')) {η D : ℝ} (hη : 0 < η)
    (h_gain : (S.pairDiscriminant c c' γ γ' * η) ^ 2 ≤
      S.congruenceScaledGauge (S.cellRank γ) c c' γ * S.congruenceScaledGauge (S.cellRank γ') c c' γ')
    (hD : S.cellRankSecondMoment (S.cellRank γ) ≤ D)
    (hD' : S.cellRankSecondMoment (S.cellRank γ') ≤ D) :
    S.orbitBoundAtMaxGauge c c' γ * S.orbitBoundAtMaxGauge c c' γ' ≤
      S.tailScale ^ 4 * D / η ^ 𝔰.k / S.normalizedBesselOrderTimesClassCount *
        (S.pairDiscriminant c c' γ γ' ^ 𝔰.k)⁻¹ := by
  set d : ℝ := S.pairDiscriminant c c' γ γ'
  set G : ℝ := S.congruenceScaledGauge (S.cellRank γ) c c' γ
  set G' : ℝ := S.congruenceScaledGauge (S.cellRank γ') c c' γ'
  have h_one_le_d : 1 ≤ d := hq.one_le_pairDiscriminant
  obtain ⟨⟨-, h_cell⟩, ⟨-, h_cell'⟩, s, -, h_over, h_over'⟩ := hq
  have hD₀ : 0 ≤ D := (cellRankSecondMoment_nonneg _).trans hD
  have h_normalizedBesselOrderTimesClassCount_pos : 0 < S.normalizedBesselOrderTimesClassCount := normalizedBesselOrderTimesClassCount_pos
  have hG : 0 < G := congruenceScaledGauge_pos h_over h_cell
  have hG' : 0 < G' := congruenceScaledGauge_pos h_over' h_cell'
  refine le_of_sq_le_sq ?_ (by positivity)
  calc
    _ = S.orbitBoundAtMaxGauge c c' γ ^ 2 * S.orbitBoundAtMaxGauge c c' γ' ^ 2 := mul_pow ..
    _ ≤ S.tailScale ^ 4 * D / (S.normalizedBesselOrderTimesClassCount * G ^ 𝔰.k) *
        (S.tailScale ^ 4 * D / (S.normalizedBesselOrderTimesClassCount * G' ^ 𝔰.k)) := by
      grw [orbitBoundAtMaxGauge_sq_le hG hD, orbitBoundAtMaxGauge_sq_le hG' hD']
    _ = (S.tailScale ^ 4 * D / S.normalizedBesselOrderTimesClassCount) ^ 2 / (G * G') ^ 𝔰.k := by ring
    _ ≤ (S.tailScale ^ 4 * D / S.normalizedBesselOrderTimesClassCount) ^ 2 / ((d * η) ^ 2) ^ 𝔰.k := by gcongr
    _ = _ := by ring

/-- Let `S` be data of the filling theorem that satisfy the standing hypotheses `S.HasLevelAndSizeBounds`.
Let `(γ, γ')` be a near pair over the classes `c`, `c'`, whose common lattice `S.pairLattice` has
corank `l = k - finrank E (commonLinkX₀Projection γ γ')` and discriminant `d = S.pairDiscriminant c c' γ γ'`.
Let `η > 0`. Suppose that `(d η)²` is at most the product of the two gauges, `D` bounds the
constants `S.cellRankSecondMoment` of both cell ranks, and `τ ^ (l + 6) D η ^ (-k) ≤ B`. Then the
product of the sizes `S.orbitBoundAtMaxGauge` is at most `B d ^ (-k) / (τ ^ (l + 2) n_p)`. -/
lemma IsNearPairOverAgreeingBlock.ofReal_orbitBoundAtMaxGauge_mul_le {E : Type} [Field E] [CMType E]
    {𝔰 : Shape} {S : BesselSeriesData E 𝔰} [HasPrimitiveRoot5040 E] [S.HasLevelAndSizeBounds] {c c' : S.Classes}
    {γ γ' : S.G E} (hq : S.IsNearPairOverAgreeingBlock c c' (γ, γ')) {η D B : ℝ} (hη : 0 < η)
    (h_gain : (S.pairDiscriminant c c' γ γ' * η) ^ 2 ≤
      S.congruenceScaledGauge (S.cellRank γ) c c' γ * S.congruenceScaledGauge (S.cellRank γ') c c' γ')
    (hD : S.cellRankSecondMoment (S.cellRank γ) ≤ D)
    (hD' : S.cellRankSecondMoment (S.cellRank γ') ≤ D)
    (h_budget : S.tailScale ^ (𝔰.k - finrank E (commonLinkX₀Projection γ γ') + 6) * D / η ^ 𝔰.k ≤ B) :
    ENNReal.ofReal (S.orbitBoundAtMaxGauge c c' γ * S.orbitBoundAtMaxGauge c c' γ') ≤
      .ofReal (B / (S.tailScale ^ (𝔰.k - finrank E (commonLinkX₀Projection γ γ') + 2) * S.normalizedBesselOrderTimesClassCount)) *
        .ofReal (S.pairDiscriminant c c' γ γ' ^ 𝔰.k)⁻¹ := by
  set l : ℕ := 𝔰.k - finrank E (commonLinkX₀Projection γ γ')
  have hτ : 0 < S.tailScale := zero_lt_one.trans_le one_le_tailScale
  have h_normalizedBesselOrderTimesClassCount_pos : 0 < S.normalizedBesselOrderTimesClassCount := normalizedBesselOrderTimesClassCount_pos
  have h_one_le_disc : 1 ≤ S.pairDiscriminant c c' γ γ' := hq.one_le_pairDiscriminant
  have h_const : S.tailScale ^ 4 * D / η ^ 𝔰.k / S.normalizedBesselOrderTimesClassCount ≤
      B / (S.tailScale ^ (l + 2) * S.normalizedBesselOrderTimesClassCount) :=
    calc
      _ = S.tailScale ^ (l + 6) * D / η ^ 𝔰.k / (S.tailScale ^ (l + 2) * S.normalizedBesselOrderTimesClassCount) := by
        field_simp
        ring
      _ ≤ _ := by gcongr
  grw [← ofReal_mul' (by positivity), hq.orbitBoundAtMaxGauge_mul_le hη h_gain hD hD', h_const]

/-- The number `n³ + 1` of possible coranks is at most `τ = S.tailScale`. -/
lemma cube_add_one_le_tailScale {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : BesselSeriesData E 𝔰)
    [S.HasLevelAndSizeBounds] : ((𝔰.n ^ 3 + 1 : ℕ) : ℝ) ≤ S.tailScale := by
  have hb : 2 ≤ S.b := two_le_b
  calc
    _ = (𝔰.n : ℝ) ^ 3 + 1 := by norm_cast
    _ ≤ S.b ^ 3 + S.b ^ 3 := by grw [S.succ_le_b, one_le_pow₀ (n := 3) S.one_le_b]
    _ ≤ S.b ^ 4 := by grw [← two_mul, hb, ← pow_succ']
    _ ≤ S.tailScale := pow_le_tailScale (le_mul_of_le_of_one_le (by lia) NeZero.one_le)

/-- Let `S` be data of the filling theorem that satisfy the standing hypotheses `S.HasLevelAndSizeBounds`.
For all classes `c`, `c'` let `P c c'` be a set of near pairs over `c`, `c'`. Suppose that for each
pair, with a common lattice of corank `l` and discriminant `d`, there are `η > 0` and `D` such that
`(d η)²` is at most the product of the two gauges, `D` bounds the constants `S.cellRankSecondMoment`
of both cell ranks, and `τ ^ (l + 6) D η ^ (-k) ≤ B`, where `τ = S.tailScale`, `k = 𝔰.k` and
`B ≥ 0`. Then the products of the sizes `S.orbitBoundAtMaxGauge` of the two terms add up to at most `τ B`. -/
lemma sum_orbitBoundAtMaxGauge_mul_le {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}
    [HasPrimitiveRoot5040 E] [S.HasLevelAndSizeBounds] (P : S.Classes → S.Classes → Set (S.G E × S.G E))
    (h_nearPair : ∀ c c' : S.Classes, ∀ q ∈ P c c', S.IsNearPairOverAgreeingBlock c c' q)
    {B : ℝ} (hB : 0 ≤ B)
    (h_gain : ∀ (c c' : S.Classes) (γ γ' : S.G E), (γ, γ') ∈ P c c' → ∃ η D : ℝ, 0 < η ∧
      (S.pairDiscriminant c c' γ γ' * η) ^ 2 ≤
        S.congruenceScaledGauge (S.cellRank γ) c c' γ * S.congruenceScaledGauge (S.cellRank γ') c c' γ' ∧
      S.cellRankSecondMoment (S.cellRank γ) ≤ D ∧
      S.cellRankSecondMoment (S.cellRank γ') ≤ D ∧
      S.tailScale ^ (𝔰.k - finrank E (commonLinkX₀Projection γ γ') + 6) * D / η ^ 𝔰.k ≤ B) :
    ∑ c : S.Classes, ∑ c' : S.Classes, ∑' q : P c c', ENNReal.ofReal
        (S.orbitBoundAtMaxGauge c c' (q : S.G E × S.G E).1 * S.orbitBoundAtMaxGauge c c' (q : S.G E × S.G E).2) ≤
      .ofReal (S.tailScale * B) := by
  -- Sort the pairs by the corank `l ≤ n³`. By the count each value of `l` contributes at most `B`.
  have hτ : 0 < S.tailScale := zero_lt_one.trans_le one_le_tailScale
  have h_normalizedBesselOrderTimesClassCount_pos : 0 < S.normalizedBesselOrderTimesClassCount := normalizedBesselOrderTimesClassCount_pos
  let weight (l : ℕ) (c c' : S.Classes) (q : S.G E × S.G E) : ℝ≥0∞ :=
    .ofReal (B / (S.tailScale ^ (l + 2) * S.normalizedBesselOrderTimesClassCount)) *
      .ofReal (S.pairDiscriminant c c' q.1 q.2 ^ 𝔰.k)⁻¹
  have h_pair (c c' : S.Classes) (q : S.G E × S.G E) (hq : q ∈ P c c') :
      ENNReal.ofReal (S.orbitBoundAtMaxGauge c c' q.1 * S.orbitBoundAtMaxGauge c c' q.2) ≤
        ∑ l ∈ range (𝔰.n ^ 3 + 1), (S.boundedDiscNearPairs l c c').indicator (weight l c c') q := by
    obtain ⟨η, D, hη, h_sq, hD, hD', h_budget⟩ := h_gain c c' q.1 q.2 hq
    have hq_near : S.IsNearPairOverAgreeingBlock c c' (q.1, q.2) := h_nearPair c c' q hq
    set l : ℕ := 𝔰.k - finrank E (commonLinkX₀Projection q.1 q.2)
    have hl : l ≤ 𝔰.n ^ 3 := hq_near.corank_le_and_pairDiscriminant_le.left
    calc
      _ ≤ weight l c c' q := hq_near.ofReal_orbitBoundAtMaxGauge_mul_le hη h_sq hD hD' h_budget
      _ = (S.boundedDiscNearPairs l c c').indicator (weight l c c') q :=
        (Set.indicator_of_mem hq_near.mem_boundedDiscNearPairs _).symm
      _ ≤ _ := single_le_sum (f := fun l ↦
        (S.boundedDiscNearPairs l c c').indicator (weight l c c') q)
        (fun _ _ ↦ zero_le) (mem_range_succ_iff.2 hl)
  have h_corank (l : ℕ) (hl : l ∈ range (𝔰.n ^ 3 + 1)) :
      ∑ c, ∑ c', ∑' q : S.boundedDiscNearPairs l c c', weight l c c' q ≤ .ofReal B := by
    simp only [weight, ENNReal.tsum_mul_left, ← mul_sum]
    calc
      _ ≤ ENNReal.ofReal (B / (S.tailScale ^ (l + 2) * S.normalizedBesselOrderTimesClassCount)) *
          .ofReal (S.tailScale ^ (l + 2) * S.normalizedBesselOrderTimesClassCount) := by
        grw [sum_pairDiscriminant_inv_le (mem_range_succ_iff.1 hl)]
      _ = .ofReal B := by rw [← ofReal_mul (by positivity), div_mul_cancel₀ _ (by positivity)]
  calc
    _ ≤ ∑ c, ∑ c', ∑ l ∈ range (𝔰.n ^ 3 + 1),
        ∑' q : S.boundedDiscNearPairs l c c', weight l c c' q := by
      gcongr with c _ c' _
      -- Bound each pair by its weights, then extend the sum from `P c c'` to all pairs.
      simp only [_root_.tsum_subtype]
      rw [← Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable]
      refine (ENNReal.tsum_le_tsum fun q : P c c' ↦ h_pair c c' q q.property).trans ?_
      exact tsum_comp_le_tsum_of_injective Subtype.val_injective fun q ↦
        ∑ l ∈ range (𝔰.n ^ 3 + 1), (S.boundedDiscNearPairs l c c').indicator (weight l c c') q
    _ = ∑ l ∈ range (𝔰.n ^ 3 + 1), ∑ c, ∑ c',
        ∑' q : S.boundedDiscNearPairs l c c', weight l c c' q := by
          simp only [sum_comm (t := range _)]
    _ ≤ ∑ _l ∈ range (𝔰.n ^ 3 + 1), .ofReal B := sum_le_sum h_corank
    _ = .ofReal ((𝔰.n ^ 3 + 1 : ℕ) * B) := by
      rw [Finset.sum_const, card_range, nsmul_eq_mul, ofReal_mul (Nat.cast_nonneg _),
        ofReal_natCast]
    _ ≤ .ofReal (S.tailScale * B) := by grw [S.cube_add_one_le_tailScale]

/-- Two terms lie in the same link class if `𝗀 = S.termDisc` vanishes for neither and their links
(`PoincareMap.link`) are equal. -/
def InSameLinkClass {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : BesselSeriesData E 𝔰)
    (γ γ' : S.G E) : Prop :=
  S.termDisc γ ≠ 0 ∧ S.termDisc γ' ≠ 0 ∧ link γ = link γ'

/-- Let `S` be data of the filling theorem that satisfy the standing hypotheses `S.HasLevelAndSizeBounds`.
The second moment `S.cellRankSecondMoment j` of every cell rank `j` is at most `S.mainSecondMoment`,
the second moment of the top cell rank `ϱ + 1`. -/
lemma cellRankSecondMoment_le_mainSecondMoment {E : Type} [Field E] [CMType E]
    {𝔰 : Shape} {S : BesselSeriesData E 𝔰} [S.HasLevelAndSizeBounds] (j : Fin (𝔰.ϱ + 2)) :
    S.cellRankSecondMoment j ≤ S.mainSecondMoment := by
  have h_id : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  have hτ : 1 ≤ S.tailScale := one_le_tailScale
  by_cases h_top : 𝔰.ϱ < (j : ℕ)
  · exact le_of_eq (S.cellRankSecondMoment_of_lt h_top)
  · rw [S.cellRankSecondMoment_of_le (le_of_not_gt h_top)]
    calc
      S.identitySecondMoment / S.tailScale ^ 16 ≤ S.identitySecondMoment :=
        div_le_self h_id (one_le_pow₀ hτ)
      _ ≤ S.tailScale ^ 44 * S.identitySecondMoment := le_mul_of_one_le_left h_id (one_le_pow₀ hτ)
      _ ≤ S.mainSecondMoment := tailScale_pow_mul_identitySecondMoment_le

/-- Let `E` be a CM field, and let `S` be data of the filling theorem over `E` that satisfy the
standing hypotheses `S.HasLevelAndSizeBounds`. For `i ≥ 1` and `l ≤ i + 1` we have `τ ^ (l + 6) 𝒟_main
(M / 2) ^ (-i f k) ≤ τ ^ (-10) 𝒟_id`. This serves pairs whose links intersect in codimension `i` and
whose common lattice has corank `l`. -/
lemma pow_mul_mainSecondMoment_div_le {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}
    [ok : S.HasLevelAndSizeBounds] {i l : ℕ} (hi : i ≠ 0) (hl : l ≤ i + 1) :
    S.tailScale ^ (l + 6) * S.mainSecondMoment / ((S.M / 2) ^ (i * numInfPlaces E)) ^ 𝔰.k ≤
      S.identitySecondMoment / S.tailScale ^ 10 := by
  -- Each unit of `i` gives the factor `x = τ (2 / M) ^ (k f) ≤ 1`; one such factor and the upper
  -- bound for `𝒟_main / 𝒟_id` give `τ ^ 7 x 𝒟_main ≤ τ ^ 8 (2 / b ^ 6) ^ (k f) 𝒟_id`.
  have hb : 2 ≤ S.b := two_le_b
  have hτ : 1 ≤ S.tailScale := one_le_tailScale
  have hM : 2 ≤ S.M := two_le_M
  have h_main : 0 ≤ S.mainSecondMoment := mainSecondMoment_nonneg
  have h_id : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  set m : ℕ := 𝔰.k * numInfPlaces E
  set x : ℝ := S.tailScale * (2 / S.M) ^ m with hx
  have h_ratio : 2 * S.b ≤ S.M :=
    calc
      2 * S.b ≤ S.b ^ 2 := by grw [hb, ← sq]
      _ ≤ S.b ^ 19 := pow_le_pow_right₀ S.one_le_b (by norm_num)
      _ ≤ (S.M : ℝ) := S.le_M
  have hx_le : x ≤ 1 :=
    calc x ≤ S.tailScale ^ 4 * (2 / S.M) ^ m := by grw [hx, ← le_self_pow₀ hτ four_ne_zero]
      _ = (2 * S.b / S.M) ^ m := by
        rw [tailScale_pow_four]
        ring
      _ ≤ 1 := pow_le_one₀ (by positivity) (div_le_one_of_le₀ h_ratio (by positivity))
  calc
    _ ≤ S.tailScale ^ (i + 1 + 6) * S.mainSecondMoment / ((S.M / 2) ^ (i * numInfPlaces E)) ^
      𝔰.k := by
      gcongr
    _ = S.tailScale ^ 7 * x ^ i * S.mainSecondMoment := by
      rw [hx, ← inv_div 2 (S.M : ℝ), inv_pow, inv_pow, div_inv_eq_mul]
      ring
    _ ≤ S.tailScale ^ 7 * x * ((S.M / S.b ^ 6) ^ m * S.identitySecondMoment) := by
      grw [pow_le_of_le_one (by positivity) hx_le hi, ok.mainSecondMoment_le]
    _ = (S.tailScale ^ 4) ^ 2 * (2 / S.b ^ 6) ^ m * S.identitySecondMoment := by
      simp only [hx, div_pow]
      field_simp
    _ ≤ (S.tailScale ^ 4) ^ 2 * (S.b / S.b ^ 6) ^ m * S.identitySecondMoment := by gcongr
    _ = S.identitySecondMoment / (S.tailScale ^ 4) ^ 3 := by
      rw [tailScale_pow_four, div_pow]
      field_simp
      ring
    _ ≤ S.identitySecondMoment / S.tailScale ^ 10 := by
      grw [← pow_mul, pow_le_pow_right₀ hτ (by norm_num : 10 ≤ 4 * 3)]

/-- **Remaining terms, pairs that do not lie in the same link class.** Let `E` be a CM field with a
primitive root of unity of order 5040, and let `S` be data of the filling theorem over `E` that
satisfy the standing hypotheses `S.HasLevelAndSizeBounds`. Sum over all classes `c`, `c'` and all near pairs
over them whose links (`PoincareMap.link`) differ or for one of which `𝗀 = S.termDisc` vanishes. The
products of the sizes of the two terms add up to at most `b ^ (-k f) 𝒟_id`. -/
theorem sum_orbitBoundAtMaxGauge_mul_not_inSameLinkClass_le {E : Type} [Field E] [CMType E]
    {𝔰 : Shape} {S : BesselSeriesData E 𝔰} [HasPrimitiveRoot5040 E] [S.HasLevelAndSizeBounds] :
    ∑ c : S.Classes, ∑ c' : S.Classes,
      ∑' q : {q : S.G E × S.G E |
        S.IsNearPairOverAgreeingBlock c c' q ∧ ¬S.InSameLinkClass q.1 q.2},
        ENNReal.ofReal
          (S.orbitBoundAtMaxGauge c c' (q : S.G E × S.G E).1 * S.orbitBoundAtMaxGauge c c' (q : S.G E × S.G E).2) ≤
      .ofReal (S.identitySecondMoment / S.b ^ (𝔰.k * numInfPlaces E)) := by
  -- Apply `sum_orbitBoundAtMaxGauge_mul_le` with `B = τ ^ (-10) 𝒟_id`, according to the corank of the links.
  have hM : 2 ≤ S.M := two_le_M
  have hτ : 1 ≤ S.tailScale := one_le_tailScale
  have h_id : 0 ≤ S.identitySecondMoment := identitySecondMoment_nonneg
  have h_const : S.tailScale * (S.identitySecondMoment / S.tailScale ^ 10) ≤
      S.identitySecondMoment / S.b ^ (𝔰.k * numInfPlaces E) :=
    calc
      _ = S.identitySecondMoment / S.tailScale ^ 9 := by field_simp
      _ ≤ S.identitySecondMoment / S.tailScale ^ 4 := by
        grw [pow_le_pow_right₀ hτ (by norm_num : 4 ≤ 9)]
      _ = _ := by rw [tailScale_pow_four]
  have hB : 0 ≤ S.identitySecondMoment / S.tailScale ^ 10 := by positivity
  refine (sum_orbitBoundAtMaxGauge_mul_le _ (fun c c' q hq ↦ hq.left) hB ?_).trans (ofReal_le_ofReal h_const)
  rintro c c' γ γ' ⟨hq, h_class : ¬S.InSameLinkClass γ γ'⟩
  set j : Fin (𝔰.ϱ + 2) := S.cellRank γ
  set j' : Fin (𝔰.ϱ + 2) := S.cellRank γ'
  set i : ℕ := S.linkCorank γ γ'
  have h_gain : S.pairDiscriminant c c' γ γ' ^ 2 ≤ (2 / S.M) ^ (2 * i * numInfPlaces E) *
      (S.congruenceScaledGauge j c c' γ * S.congruenceScaledGauge j' c c' γ') := hq.pairDiscriminant_sq_le
  obtain ⟨⟨-, h_cell : S.HasCellRank j γ⟩, ⟨-, h_cell' : S.HasCellRank j' γ'⟩, -⟩ := hq
  have h_corank : 𝔰.k ≤ finrank E (commonLinkX₀Projection γ γ') + i + (j - 𝔰.ϱ) :=
    le_finrank_commonLinkX₀Projection_add h_cell γ'
  rcases eq_or_ne i 0 with hi | hi
  · -- Equal links: `𝗀` vanishes for both terms, so both lie below the top cell rank, corank `0`.
    have h_link : link γ = link γ' := linkCorank_eq_zero_iff.1 hi
    have h_both : S.termDisc γ = 0 ↔ S.termDisc γ' = 0 :=
      termDisc_eq_zero_iff_of_link_eq h_cell h_cell' h_link
    have h_disc : S.termDisc γ = 0 :=
      by_contra fun h_ne ↦ h_class ⟨h_ne, mt h_both.2 h_ne, h_link⟩
    have h_low : ¬𝔰.ϱ < j := fun h_top ↦ h_cell.lt_iff_termDisc_ne_zero.1 h_top h_disc
    have h_low' : ¬𝔰.ϱ < j' := fun h_top ↦
      h_cell'.lt_iff_termDisc_ne_zero.1 h_top (h_both.1 h_disc)
    have h_full : 𝔰.k - finrank E (commonLinkX₀Projection γ γ') = 0 := by lia
    have h_one : (S.pairDiscriminant c c' γ γ' * 1) ^ 2 ≤
        S.congruenceScaledGauge j c c' γ * S.congruenceScaledGauge j' c c' γ' := by simpa [hi] using h_gain
    have h_moment : S.cellRankSecondMoment j = S.identitySecondMoment / S.tailScale ^ 16 :=
      ite_eq_right h_low
    have h_moment' : S.cellRankSecondMoment j' = S.identitySecondMoment / S.tailScale ^ 16 :=
      ite_eq_right h_low'
    refine ⟨1, S.identitySecondMoment / S.tailScale ^ 16, one_pos, h_one, h_moment.le, h_moment'.le,
      le_of_eq ?_⟩
    rw [h_full, one_pow, zero_add]
    field_simp
  · -- Different links: the gain is `(M / 2) ^ (i f)`, and the corank is at most `i + 1`.
    have h_corank_le : 𝔰.k - finrank E (commonLinkX₀Projection γ γ') ≤ i + 1 := by lia
    refine ⟨(S.M / 2) ^ (i * numInfPlaces E), S.mainSecondMoment, by positivity, ?_,
      cellRankSecondMoment_le_mainSecondMoment j, cellRankSecondMoment_le_mainSecondMoment j',
        pow_mul_mainSecondMoment_div_le hi h_corank_le⟩
    calc
      _ ≤ (2 / S.M) ^ (2 * i * numInfPlaces E) *
          (S.congruenceScaledGauge j c c' γ * S.congruenceScaledGauge j' c c' γ') *
          ((S.M / 2) ^ (i * numInfPlaces E)) ^ 2 := by grw [mul_pow, h_gain]
      _ = _ := by
        rw [← inv_div 2 (S.M : ℝ), inv_pow]
        field_simp
        ring

/-- **Remaining terms, pairs in the same link class.** Let `E` be a CM field with a primitive root
of unity of order 5040, and let `S` be data of the filling theorem over `E` that satisfy the
standing hypotheses `S.HasLevelAndSizeBounds`. Let `z ≠ 0`. Sum over all classes `c`, `c'` and all near pairs
over them with equal links (`PoincareMap.link`), with `𝗀 = S.termDisc ≠ 0` for both terms, and whose
reduction `s` has `z ≤ S.frameIntersectionPlaceNormProd s`. The products of the sizes `S.orbitBoundAtMaxGauge` of the two terms add up
to at most `(b ^ (2 f) / z) ^ k 𝒟_main`. -/
theorem sum_orbitBoundAtMaxGauge_mul_inSameLinkClass_le {E : Type} [Field E] [CMType E]
    {𝔰 : Shape} {S : BesselSeriesData E 𝔰} [HasPrimitiveRoot5040 E] [S.HasLevelAndSizeBounds] {z : ℕ} (hz : z ≠ 0) :
    ∑ c : S.Classes, ∑ c' : S.Classes,
      ∑' q : {q : S.G E × S.G E | S.IsNearPairOverAgreeingBlock c c' q ∧
        S.InSameLinkClass q.1 q.2 ∧ ∃ s : S.ResidueGL, z ≤ S.frameIntersectionPlaceNormProd s ∧ q.1 ∈ S.termsOver c s c'},
        ENNReal.ofReal
          (S.orbitBoundAtMaxGauge c c' (q : S.G E × S.G E).1 * S.orbitBoundAtMaxGauge c c' (q : S.G E × S.G E).2) ≤
      .ofReal ((S.b ^ (2 * numInfPlaces E) / z) ^ 𝔰.k * S.mainSecondMoment) := by
  have hτ : 1 ≤ S.tailScale := one_le_tailScale
  have h_main : 0 ≤ S.mainSecondMoment := mainSecondMoment_nonneg
  have h_const : S.tailScale * (S.tailScale ^ 7 * S.mainSecondMoment / z ^ 𝔰.k) =
      (S.b ^ (2 * numInfPlaces E) / z) ^ 𝔰.k * S.mainSecondMoment := by
    rw [div_pow, ← pow_mul, mul_assoc, mul_comm _ 𝔰.k, pow_mul', ← tailScale_pow_four]
    ring
  rw [← h_const]
  refine sum_orbitBoundAtMaxGauge_mul_le _ (fun c c' q hq ↦ hq.left) (by positivity) ?_
  rintro c c' γ γ' ⟨⟨⟨-, h_cell⟩, ⟨-, h_cell'⟩, s, h_agrees, h_over, h_over'⟩,
    ⟨h_disc, -, h_link⟩, s', h_meet, h_over_s'⟩
  obtain rfl : s' = s := eq_of_mem_termsOver h_over_s' h_over
  -- The links are equal and the cell rank is the top one: the gain is `z`, the corank `≤ 1`.
  have h_zero : S.linkCorank γ γ' = 0 := linkCorank_eq_zero_iff.2 h_link
  have h_top : 𝔰.ϱ < S.cellRank γ := h_cell.lt_iff_termDisc_ne_zero.2 h_disc
  have h_gain : (S.pairDiscriminant c c' γ γ' * z) ^ 2 ≤
      S.congruenceScaledGauge (S.cellRank γ) c c' γ * S.congruenceScaledGauge (S.cellRank γ') c c' γ' := by
    simpa [h_zero, h_top] using
      pairDiscriminant_sq_le h_agrees h_meet h_over h_over' h_cell h_cell'
  have h_corank : 𝔰.k - finrank E (commonLinkX₀Projection γ γ') ≤ 1 := by
    have h_rank : 𝔰.k ≤ finrank E (commonLinkX₀Projection γ γ') + S.linkCorank γ γ' +
        (S.cellRank γ - 𝔰.ϱ) := le_finrank_commonLinkX₀Projection_add h_cell γ'
    lia
  have h_pow : S.tailScale ^ (𝔰.k - finrank E (commonLinkX₀Projection γ γ') + 6) * S.mainSecondMoment /
      (z : ℝ) ^ 𝔰.k ≤ S.tailScale ^ 7 * S.mainSecondMoment / (z : ℝ) ^ 𝔰.k := by
    gcongr
    lia
  exact ⟨z, S.mainSecondMoment, by positivity, h_gain, cellRankSecondMoment_le_mainSecondMoment _,
    cellRankSecondMoment_le_mainSecondMoment _, h_pow⟩

end PoincareMap.BesselSeriesData
