module

public import New.NumberTheory.Levels.LevelN.Size
public import New.NumberTheory.Levels.LevelM.ChosenPlaces
public import New.NumberTheory.Twists.TameCharacters
public import AutomorphicTheory.AutomorphicForm.General.ClassCount

/-!
# Class counts for admissible data

The explicit genus bound gives a uniform exponential bound for the standard classes.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

section SizeEstimates

open Nat ArithmeticFunction Finset Real NumberField NeZero Subgroup

namespace New
end New
namespace UnitaryGroups.Space
open New

/-- For a CM field with `f` infinite places, a nonzero integer `d` in the different, and a rank
at most `r`, the number of classes at a level containing the principal subgroup of level `G` is
at most `c ^ (4 f r²) * G ^ (2 f r²)`, where `c = 1 + 2 (6 d (f r)²)³`.
The name `Data.card_stdClasses_le_shortBasis_mul_pow` referred to the short-basis count at the
actual rank and the power of the level from the congruence index. -/
lemma card_stdClasses_le_shortBasis_mul_pow {E : Type} [Field E] [CMType E]
    {d : ℕ} [NeZero d] (hd : (d : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E))
    {n : Type} [Fintype n] [DecidableEq n] {K : Subgroup (Gf E n)} (G r : ℕ) [NeZero G]
    (hn : Fintype.card n ≤ r) (hK : principalLevel n (G : 𝓞 E) ≤ K) :
    let f := Core.numInfPlaces E
    let c := 1 + 2 * (6 * d * (f * r) ^ 2) ^ 3
    Nat.card (StdClasses K) ≤ c ^ (4 * f * r ^ 2) * G ^ (2 * f * r ^ 2) := by
  have : Fact ((G : 𝓞 E) ≠ 0) := ⟨NeZero.out⟩
  have h_index_ne : (principalLevel n (G : 𝓞 E)).relIndex (stdLevel E n) ≠ 0 :=
    relIndex_ne_zero_of_isLevel _
  have : (K.subgroupOf (stdLevel E n)).FiniteIndex :=
    ⟨fun h_zero ↦ h_index_ne (relIndex_eq_zero_of_le_left hK h_zero)⟩
  have h_index : K.relIndex (stdLevel E n) ≤ G ^ (2 * Core.numInfPlaces E * Fintype.card n ^ 2) := calc
    _ ≤ (principalLevel n (G : 𝓞 E)).relIndex (stdLevel E n) :=
      relIndex_le_of_le_left hK h_index_ne
    _ ≤ Ideal.absNorm (Ideal.span {(G : 𝓞 E)}) ^ Fintype.card n ^ 2 :=
      relIndex_principalLevel_le NeZero.out
    _ = G ^ (2 * Core.numInfPlaces E * Fintype.card n ^ 2) := by
      rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, finrank_eq_two_mul_card_infinitePlace,
        ← pow_mul]
  have h_card : Nat.card (StdClasses K) ≤
      (1 + 2 * shortBasisConst E n d ^ 3) ^ (4 * Core.numInfPlaces E * Fintype.card n ^ 2) *
        G ^ (2 * Core.numInfPlaces E * Fintype.card n ^ 2) := calc
    Nat.card (StdClasses K)
    _ ≤ Nat.card (StdClasses (stdLevel E n)) * K.relIndex (stdLevel E n) := by
      -- A class at level K is represented by a maximal-level representative times an index coset.
      grw [card_le_card_of_surjective _ (surjective_doubleCoset_mk_mul _ (stdLevel E n) K),
        card_prod, ← index, ← relIndex]
    _ ≤ _ := mul_le_mul' (card_stdClasses_le hd) h_index
  refine h_card.trans ?_
  simp only [shortBasisConst]
  gcongr <;> exact NeZero.one_le

/-- The count of short-basis classes and the congruence index give separate
bounds for the constant term and the logarithmic term in the exponent. -/
lemma card_stdClasses_le_exp_add_log_of_shortBasis
    {E : Type} [Field E] [CMType E]
    {d : ℕ} [NeZero d] (hd : (d : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E))
    {n : Type} [Fintype n] [DecidableEq n] {K : Subgroup (Gf E n)} (G r : ℕ) [NeZero G]
    (hn : Fintype.card n ≤ r) (hK : principalLevel n (G : 𝓞 E) ≤ K)
    {B₀ B₁ : ℝ}
    (h_basis : let f := Core.numInfPlaces E
      let c : ℕ := 1 + 2 * (6 * d * (f * r) ^ 2) ^ 3
      (4 * f * r ^ 2 : ℕ) * Real.log c ≤ B₀)
    (h_index : (2 * Core.numInfPlaces E * r ^ 2 : ℕ) ≤ B₁) :
    Nat.card (StdClasses K) ≤ exp (B₀ + B₁ * Real.log G) := by
  let f := Core.numInfPlaces E
  let c := 1 + 2 * (6 * d * (f * r) ^ 2) ^ 3
  have h_bound : Nat.card (StdClasses K) ≤ c ^ (4 * f * r ^ 2) * G ^ (2 * f * r ^ 2) :=
    card_stdClasses_le_shortBasis_mul_pow hd G r hn hK
  have hG : (1 : ℝ) ≤ G := by exact_mod_cast (NeZero.one_le : 1 ≤ G)
  calc
    (Nat.card (StdClasses K) : ℝ) ≤ c ^ (4 * f * r ^ 2) * G ^ (2 * f * r ^ 2) := by
      exact_mod_cast h_bound
    _ = exp ((4 * f * r ^ 2 : ℕ) * Real.log c + (2 * f * r ^ 2 : ℕ) * Real.log G) := by
      rw [exp_add, exp_nat_mul, exp_nat_mul, exp_log (by positivity),
        exp_log (cast_pos.2 (NeZero.pos G))]
    _ ≤ exp (B₀ + B₁ * Real.log G) :=
      exp_le_exp.2 (add_le_add h_basis (mul_le_mul_of_nonneg_right h_index (Real.log_nonneg hG)))

/-- The product of two generators gives a level bound at the product of their norms. -/
lemma card_stdClasses_le_exp_of_principalLevel_mul
    {E : Type} [Field E] [CMType E] {d : ℕ} [NeZero d]
    (hd : (d : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E))
    {n : Type} [Fintype n] [DecidableEq n] {K : Subgroup (Gf E n)}
    {a b : 𝓞 E} {M N r : ℕ} [NeZero M] [NeZero N]
    (ha : a * star a = (M : 𝓞 E)) (hb : b * star b = (N : 𝓞 E))
    (hn : Fintype.card n ≤ r) (hK : principalLevel n (a * b) ≤ K)
    {B₀ B₁ B : ℝ}
    (h_basis : let f := Core.numInfPlaces E
      let c : ℕ := 1 + 2 * (6 * d * (f * r) ^ 2) ^ 3
      (4 * f * r ^ 2 : ℕ) * Real.log c ≤ B₀)
    (h_index : (2 * Core.numInfPlaces E * r ^ 2 : ℕ) ≤ B₁)
    (h_budget : B₀ + B₁ * Real.log ↑(M * N) ≤ B) :
    Nat.card (StdClasses K) ≤ exp B := by
  have h_dvd : a * b ∣ (↑(M * N) : 𝓞 E) := by
    rw [Nat.cast_mul, ← ha, ← hb]
    exact mul_dvd_mul (dvd_mul_right a (star a)) (dvd_mul_right b (star b))
  exact (card_stdClasses_le_exp_add_log_of_shortBasis hd (M * N) r hn
    ((principalLevel_le_of_dvd h_dvd).trans hK) h_basis h_index).trans (exp_le_exp.2 h_budget)

end UnitaryGroups.Space
namespace New
end New

/-! ## Standard data -/

namespace New.Data

open Space

variable {P : Parameters} (D : Data P)

/-- The admissible data `D` give a CM field `E = D.E`, the length `x = D.x` of the prime sum, the
number `m = D.m` of lifts and the rank `n_m = D.n D.m` of the last lift. Let `G ≥ 1` be an integer,
`n` an index set of size at most `2 n_m`, and `G_f` the finite adelic unitary group over `E` of the
form `∑_{i ∈ n} z_i \bar z_i`. If a subgroup `K` of `G_f` contains the principal congruence subgroup
of level `G`, then there are at most `exp (x ^ 29 (1 + log G))` double cosets `Γ \ G_f / K`. -/
lemma card_stdClasses_le_exp_mul_log {n : Type} [Fintype n] [DecidableEq n]
    {K : Subgroup (Gf D.E n)} (G : ℕ) [NeZero G] (hn : Fintype.card n ≤ 2 * D.n D.m)
    (hK : principalLevel n (G : 𝓞 D.E) ≤ K) :
    Nat.card (StdClasses K) ≤ exp (D.x ^ 29 * (1 + Real.log G)) := by
  let f : ℕ := Core.numInfPlaces D.E
  let r : ℕ := 2 * D.n D.m
  let c : ℕ := 1 + 2 * (6 * (P.q₁ D.towerExp * P.d) * (f * r) ^ 2) ^ 3
  have h_log_c : ((4 * f * r ^ 2 : ℕ) : ℝ) * Real.log c ≤ D.x ^ 29 := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    simpa only [r, c, f, cast_mul, cast_ofNat] using D.le_of_hasLogBound
  have h_exponent : 2 * f * (r : ℝ) ^ 2 ≤ D.x ^ 29 := by
    simpa only [r, f, cast_mul, cast_ofNat] using D.le_of_hasLogBound
  simpa only [mul_add, mul_one] using Space.card_stdClasses_le_exp_add_log_of_shortBasis
    (B₀ := D.x ^ 29) (B₁ := D.x ^ 29) P.conductor_mem_differentIdeal G r hn hK
    h_log_c
    (by push_cast; exact h_exponent)

/-- The admissible data `D` give a CM field `E = D.E`, the length `x = D.x` of the prime sum, the
level primes with product `M = D.M`, a further prime level `N = D.N`, and integers `D.piM`, `D.piN`
of `E` whose products with their conjugates are `M` and `N`. Let `n` be an index set with at most
`n_m = D.n D.m` elements and `G_f` the finite adelic unitary group over `E` of the form
`∑_{i ∈ n} z_i \bar z_i`, with group `Γ` of rational points. If a subgroup `K` of `G_f` contains the
principal congruence subgroup of level `D.piM * D.piN`, then there are at most `exp (x ^ 30)` double
cosets `Γ \ G_f / K`. -/
lemma card_stdClasses_le_exp {n : Type} [Fintype n] [DecidableEq n] {K : Subgroup (Gf D.E n)}
    (hK : principalLevel n (D.piM * D.piN) ≤ K) (hn : Fintype.card n ≤ D.n D.m) :
    Nat.card (StdClasses K) ≤ exp (D.x ^ 30) := by
  let f : ℕ := Core.numInfPlaces D.E
  let r : ℕ := 2 * D.n D.m
  let c : ℕ := 1 + 2 * (6 * (P.q₁ D.towerExp * P.d) * (f * r) ^ 2) ^ 3
  have h_log_c : ((4 * f * r ^ 2 : ℕ) : ℝ) * Real.log c ≤ D.x ^ 29 := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    simpa only [r, c, f, cast_mul, cast_ofNat] using D.le_of_hasLogBound
  have h_exponent : 2 * f * (r : ℝ) ^ 2 ≤ D.x ^ 29 := by
    simpa only [r, f, cast_mul, cast_ofNat] using D.le_of_hasLogBound
  have h_budget : D.x ^ 29 * (1 + .log ↑(D.M * D.N)) ≤ D.x ^ 30 := by
    simpa using D.le_of_hasLogBound
  exact Space.card_stdClasses_le_exp_of_principalLevel_mul
    (M := D.M) (N := D.N) (r := r) (B₀ := D.x ^ 29) (B₁ := D.x ^ 29)
    P.conductor_mem_differentIdeal D.piM_mul_star D.piN_mul_star (hn.trans (by dsimp [r]; omega)) hK
    h_log_c (by push_cast; exact h_exponent) (by simpa only [mul_add, mul_one] using h_budget)

end New.Data

end SizeEstimates

end
