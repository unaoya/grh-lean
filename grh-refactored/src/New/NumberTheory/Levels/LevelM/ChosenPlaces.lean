module

public import NumberTheory.ClassField.HeckeCharacter.Basic
public import NumberTheory.NumberFields.General.NumberTheory.LevelGeneratorPlaces
public import NumberTheory.CyclotomicTower.NumberTheory.Field.WeilData
public import New.Setting.Sizes.Magnitudes
public import New.Setting.Sizes.Field

/-!
# Chosen places, characters of given weight and sizes of the different

Fix admissible data `D` (`New.Data`) with primes p₀, p₁ (p_i is `D.levelPrime i`) and an integer
`D.piMBar` of K of norm p₀p₁. The chosen places are the finite places of E that divide the complex
conjugate of `D.piMBar`.

The file defines residue characters at the chosen places, characters of U(1)(𝔸) of given weight and
chosen-place data. It also bounds the generator of the different
of E and the root discriminant at the infinite places between `x ^ 10` and `x ^ 12`, where `log x`
is `D.logX`.

## Main definitions and results

* `New.Data.IsChosen`, `New.Data.ChosenPlace`: the chosen places, and those above p_i. Each lies
  above p₀ or p₁ (`New.Data.isChosen_iff`). A place above p_i has norm p_i
  (`New.Data.q_eq_levelPrime`).
* `New.Data.chiMLocal`: residue characters of order q₂ at the chosen places, trivial elsewhere. At a
  chosen place it is the q₂-th power of a character `NumberFields.FinPlace.residueCharOfOrder` of order q₂².
* `New.Data.chiZero`, `New.Data.chiM`: characters of U(1)(𝔸) of weight -w₀ and trivial tame part,
  and of weight 0 and tame part `New.Data.chiMLocal`. By
  `ClassField.AutChar.exists_hasWeight_of_prod_eq_one` they exist because the formula of
  `ClassField.AutChar.HasWeight` gives 1 on the integral rational points of U(1), which are q₁-th roots of
  unity (`New.Data.exists_char_hasWeight`).
* `New.Data.hasLogBound_deltaE`: at every infinite place the generator `CyclotomicTower.Parameters.deltaE` of
  the different has absolute value in `[x ^ 10, x ^ 12]`.
* `New.Data.rootDisc_mem_Icc`, `New.Data.hasLogBound_rootDisc`: so does the root discriminant
  `New.Data.rootDisc`, their geometric mean. The class `D.HasLogBound u F l` says `|F| ≤ exp l` for
  `u = true` and `exp l ≤ F` for `u = false`; so `(if u then 12 else 10) * log x` gives both bounds
  at once.

Notions from other files:
* `New.Data.E`: The field E = K(ζ), ζ a primitive root of unity of order q₁, a multiple of q₀ that
  depends on the exponent s = `D.towerExp` of the data; `New.Data.Φ` is the type of its infinite
  places.
* `ClassField.AutChar`: The group of continuous circle-valued characters of U(1)(𝔸), the norm-one adeles of
  the CM field E, trivial on elements coming from E.
* `ClassField.AutChar.HasWeight`: μ has weight e and tame part ψ: almost all residue characters ψ_w are
  trivial, and μ(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w) whenever u has integral finite part.
* `CyclotomicTower.Parameters.q₂`: The natural number q₂ = (q₀d)^(s+6); q₂² divides p_i - 1.
* `New.Data.liftWeight`: The number w_j(σ) = κ(σ) + (j + 1/2) Δ, with κ = `New.Data.weight`, the gap
  Δ = `New.Data.gap` and Δ/2 = `New.Data.halfGap`.
-/

open New Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

/-! ## Characters of prime residue fields -/

namespace IsCyclic

variable {G : Type*} [Group G] [Finite G] {g : G}

/-- A generator of a group generates every element by a nonnegative power.
Formerly `New.Data.exists_chosenResidueGenerator_pow`. -/
lemma exists_pow_eq_of_generator (h_gen : ∀ u : G, u ∈ Subgroup.zpowers g) (u : G) :
    ∃ j : ℕ, g ^ j = u :=
  (Submonoid.mem_powers_iff ..).1 (mem_powers_iff_mem_zpowers.2 (h_gen u))

open scoped Classical in
/-- The least nonnegative exponent of the generator giving the group element.
Formerly `New.Data.chosenResidueDiscreteLog`. -/
def leastGeneratorExponent (h_gen : ∀ u : G, u ∈ Subgroup.zpowers g) (u : G) : ℕ :=
  Nat.find (exists_pow_eq_of_generator h_gen u)

open scoped Classical in
/-- The least exponent gives the required group element.
Formerly `New.Data.chosenResidueDiscreteLog_spec`. -/
lemma pow_leastGeneratorExponent (h_gen : ∀ u : G, u ∈ Subgroup.zpowers g) (u : G) :
    g ^ leastGeneratorExponent h_gen u = u :=
  Nat.find_spec (exists_pow_eq_of_generator h_gen u)

end IsCyclic

namespace MonoidHom

open IsCyclic

variable {G H : Type*} [Group G] [Finite G] [CommGroup H] {g : G} {root : H}

/-- Send powers of a generator to powers of an element whose order divides the generator's.
Formerly `New.Data.chosenResidueUnitChar`. -/
def ofGeneratorAndRoot (h_gen : ∀ u : G, u ∈ Subgroup.zpowers g)
    (h_order : orderOf root ∣ orderOf g) : G →* H where
  toFun u := root ^ leastGeneratorExponent h_gen u
  map_one' := orderOf_dvd_iff_pow_eq_one.mp
    (h_order.trans (orderOf_dvd_iff_pow_eq_one.mpr (pow_leastGeneratorExponent h_gen 1)))
  map_mul' u v := by
    rw [← pow_add, pow_eq_pow_iff_modEq]
    apply Nat.ModEq.of_dvd h_order
    rw [← pow_eq_pow_iff_modEq, pow_add, pow_leastGeneratorExponent,
      pow_leastGeneratorExponent, pow_leastGeneratorExponent]

/-- The image of a unit is the root raised to the unit's least exponent.
Formerly `New.Data.chosenResidueUnitChar_apply`. -/
lemma ofGeneratorAndRoot_apply (h_gen : ∀ u : G, u ∈ Subgroup.zpowers g)
    (h_order : orderOf root ∣ orderOf g) (u : G) :
    ofGeneratorAndRoot h_gen h_order u = root ^ leastGeneratorExponent h_gen u :=
  rfl

/-- The character sends the given generator to the given root.
Formerly `New.Data.chosenResidueUnitChar_apply_generator`. -/
lemma ofGeneratorAndRoot_apply_generator (h_gen : ∀ u : G, u ∈ Subgroup.zpowers g)
    (h_order : orderOf root ∣ orderOf g) :
    ofGeneratorAndRoot h_gen h_order g = root := by
  rw [ofGeneratorAndRoot_apply]
  calc
    _ = root ^ (1 : ℕ) := by
      rw [pow_eq_pow_iff_modEq]
      apply Nat.ModEq.of_dvd h_order
      rw [← pow_eq_pow_iff_modEq, pow_one]
      exact pow_leastGeneratorExponent h_gen _
    _ = _ := pow_one _

/-- The generator-to-root homomorphism has the order of the root. -/
lemma orderOf_ofGeneratorAndRoot (h_gen : ∀ u : G, u ∈ Subgroup.zpowers g)
    (h_order : orderOf root ∣ orderOf g) :
    orderOf (ofGeneratorAndRoot h_gen h_order) = orderOf root := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_iff_pow_eq_one.mpr
    apply MonoidHom.ext
    intro u
    rw [MonoidHom.pow_apply, MonoidHom.one_apply, ofGeneratorAndRoot_apply]
    rw [← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  · apply orderOf_dvd_iff_pow_eq_one.mpr
    simpa only [MonoidHom.pow_apply, MonoidHom.one_apply, ofGeneratorAndRoot_apply_generator]
      using DFunLike.congr_fun (pow_orderOf_eq_one (ofGeneratorAndRoot h_gen h_order)) g

end MonoidHom

namespace Complex

/-- The unit `exp (2πi/n)`. Formerly `New.Data.chosenResidueComplexRoot`. -/
def primitiveRootUnit (n : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℕ))) (Complex.exp_ne_zero _)

/-- The unit has order `n`. Formerly `New.Data.orderOf_chosenResidueComplexRoot`. -/
lemma orderOf_primitiveRootUnit (n : ℕ) [NeZero n] : orderOf (primitiveRootUnit n) = n := by
  rw [← orderOf_units]
  exact IsPrimitiveRoot.iff_orderOf.1 (Complex.isPrimitiveRoot_exp _ (NeZero.ne _))

end Complex

namespace NumberFields.FinPlace

open Ideal NumberField MulChar

variable {E : Type*} [Field E]

open scoped Classical in
/-- Index of the first level prime in the place, defaulting to the second.
Formerly `New.Data.chosenLevelPrimeIndex`. -/
def firstLevelPrimeIndex (w : FinPlace E) (prime : Fin 2 → ℕ) : Fin 2 :=
  if (prime 0 : 𝓞 E) ∈ w.asIdeal then 0 else 1

/-- If the product of the two primes is in the place, so is the selected prime.
Formerly `New.Data.chosenLevelPrimeIndex_spec`. -/
lemma firstLevelPrimeIndex_spec (w : FinPlace E) (prime : Fin 2 → ℕ)
    (h_mem : (prime 0 : 𝓞 E) * (prime 1 : 𝓞 E) ∈ w.asIdeal) :
    (prime (w.firstLevelPrimeIndex prime) : 𝓞 E) ∈ w.asIdeal := by
  unfold firstLevelPrimeIndex
  split_ifs with h
  · exact h
  · exact (w.isPrime.mem_or_mem h_mem).resolve_left h

/-- A place dividing a level generator lies above its selected level prime
when the conjugate product factors as the product of the two level primes.
Formerly `New.Data.isChosen_iff` and `New.Data.chiMLocal` used the standard
level generator for this deduction. -/
lemma firstLevelPrimeIndex_mem_of_divides [CMType E]
    (w : FinPlace E) {a : 𝓞 E} (prime : Fin 2 → ℕ)
    (h_prod : a * star a = (prime 0 * prime 1 : ℕ)) (hw : w.Divides a) :
    (prime (w.firstLevelPrimeIndex prime) : 𝓞 E) ∈ w.asIdeal := by
  apply w.firstLevelPrimeIndex_spec
  rw [← Nat.cast_mul, ← h_prod]
  exact mul_mem_right _ _ hw

/-- A nonzero integer is divisible by only finitely many finite places.
Formerly `New.Data.finite_isChosen` applied this to the level generator. -/
lemma finite_divisors [NumberField E] {a : 𝓞 E} (ha : a ≠ 0) :
    {w : FinPlace E | w.Divides a}.Finite := by
  simpa only [Divides, dvd_span_singleton] using
    Ideal.finite_factors (Ideal.span_singleton_eq_bot.ne.mpr ha)

variable [NumberField E] (w : FinPlace E) {p : ℕ} (hp : p.Prime) (h_q : w.q = p)

/-- A residue field of prime cardinality is the corresponding prime field.
Formerly `New.Data.levelPrimeResidueEquiv`. -/
def primeResidueEquiv : ZMod p ≃+* ResField w :=
  let := Fintype.ofFinite (ResField w)
  ZMod.ringEquivOfPrime _ hp (by rw [← Nat.card_eq_fintype_card, card_ResField, h_q])

include hp h_q in
/-- The residue field has a unit generator represented by a natural residue.
Formerly `New.Data.exists_chosenResidueNaturalGenerator`. -/
lemma exists_residueNaturalGenerator :
    ∃ n : ℕ, n < p ∧ ∃ hn : (n : ResField w) ≠ 0,
      ∀ u : (ResField w)ˣ, u ∈ Subgroup.zpowers (Units.mk0 (n : ResField w) hn) := by
  let : Fact p.Prime := ⟨hp⟩
  let e := w.primeResidueEquiv hp h_q
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ResField w)ˣ)
  let r := e.symm (g : ResField w)
  have hn : (r.val : ResField w) = (g : ResField w) := by
    rw [← map_natCast e, ZMod.natCast_zmod_val]
    exact e.apply_symm_apply _
  refine ⟨r.val, r.val_lt, hn.trans_ne g.ne_zero, ?_⟩
  have h_eq : Units.mk0 (r.val : ResField w) (hn.trans_ne g.ne_zero) = g := Units.ext hn
  simpa only [h_eq] using hg

open scoped Classical in
/-- The first natural residue generating the units.
Formerly `New.Data.chosenResidueGenerator`. -/
def residueNaturalGenerator : (ResField w)ˣ :=
  let h := w.exists_residueNaturalGenerator hp h_q
  Units.mk0 (Nat.find h : ResField w) ((Nat.find_spec h).2.elim fun hn _ ↦ hn)

open scoped Classical in
/-- The first generating residue generates every unit.
Formerly `New.Data.chosenResidueGenerator_spec`. -/
lemma residueNaturalGenerator_spec (u : (ResField w)ˣ) :
    u ∈ Subgroup.zpowers (w.residueNaturalGenerator hp h_q) :=
  (Nat.find_spec (w.exists_residueNaturalGenerator hp h_q)).2.elim fun _ hu ↦ hu u

/-- The first generating residue has order `p - 1`, so the specified root order divides it.
Formerly `New.Data.orderOf_chosenResidueComplexRoot_dvd`. -/
lemma orderOf_primitiveRootUnit_dvd_orderOf_residueNaturalGenerator {n : ℕ} [NeZero n]
    (h_dvd : n ∣ p - 1) :
    orderOf (Complex.primitiveRootUnit n) ∣ orderOf (w.residueNaturalGenerator hp h_q) := by
  rw [Complex.orderOf_primitiveRootUnit,
    orderOf_eq_card_of_forall_mem_zpowers (w.residueNaturalGenerator_spec hp h_q),
    Nat.card_units, card_ResField, h_q]
  exact h_dvd

/-- The residue character sending the first generating residue to `exp (2πi/n)`.
Formerly `New.Data.chiMLocalRoot`. -/
def residueCharOfOrder {n : ℕ} (h_dvd : n ∣ p - 1) : MulChar (ResField w) ℂ :=
  letI : NeZero n := ⟨(Nat.pos_of_dvd_of_pos h_dvd (Nat.sub_pos_of_lt hp.one_lt)).ne'⟩
  MulChar.ofUnitHom (MonoidHom.ofGeneratorAndRoot (w.residueNaturalGenerator_spec hp h_q)
    (w.orderOf_primitiveRootUnit_dvd_orderOf_residueNaturalGenerator hp h_q h_dvd))

/-- The residue character has the prescribed order.
Formerly `New.Data.orderOf_chiMLocalRoot`. -/
lemma orderOf_residueCharOfOrder {n : ℕ} (h_dvd : n ∣ p - 1) :
    orderOf (w.residueCharOfOrder hp h_q h_dvd) = n := by
  let : NeZero n := ⟨(Nat.pos_of_dvd_of_pos h_dvd (Nat.sub_pos_of_lt hp.one_lt)).ne'⟩
  unfold residueCharOfOrder
  exact (MulEquiv.orderOf_eq MulChar.mulEquivToUnitHom.symm _).trans
    ((MonoidHom.orderOf_ofGeneratorAndRoot _ _).trans (Complex.orderOf_primitiveRootUnit n))

section ChosenResidueChar

variable {w}
variable {generator : 𝓞 E} {prime : Fin 2 → ℕ} {order : ℕ}
  {h_prime : ∀ i, Nat.Prime (prime i)}
  {h_residue : w.Divides generator → w.q = prime (w.firstLevelPrimeIndex prime)}
  {h_dvd : ∀ i, order ^ 2 ∣ prime i - 1}

open scoped Classical in
/-- The residue character is the order-th power of the root character on the
divisors of an integer and is trivial at the other places. -/
def residueCharOnDivisors (w : FinPlace E) (generator : 𝓞 E) (prime : Fin 2 → ℕ) (order : ℕ)
    (h_prime : ∀ i, Nat.Prime (prime i))
    (h_residue : w.Divides generator → w.q = prime (w.firstLevelPrimeIndex prime))
    (h_dvd : ∀ i, order ^ 2 ∣ prime i - 1) : MulChar (ResField w) ℂ :=
  if h : w.Divides generator then
    w.residueCharOfOrder (h_prime _) (h_residue h) (h_dvd _) ^ order
  else 1

/-- Outside the divisors of the generator, the residue character is trivial.
Formerly `New.Data.chiMLocal_eq_one_of_not_isChosen` used the standard level generator. -/
lemma residueCharOnDivisors_eq_one_of_not_divides (hw : ¬w.Divides generator) :
    w.residueCharOnDivisors generator prime order h_prime h_residue h_dvd = 1 := by
  rw [residueCharOnDivisors, dite_eq_right hw]

/-- At a divisor, the powered residue character has the required order.
Formerly `New.Data.orderOf_chiMLocal`. -/
lemma orderOf_residueCharOnDivisors [NeZero order] (hw : w.Divides generator) :
    orderOf (w.residueCharOnDivisors generator prime order h_prime h_residue h_dvd) = order := by
  rw [residueCharOnDivisors, dite_eq_left hw, orderOf_pow' _ (NeZero.ne _),
    orderOf_residueCharOfOrder, sq, Nat.gcd_mul_left_left, Nat.mul_div_cancel _ (NeZero.pos _)]

/-- Twisting by a power of the residue character leaves a character killed by the
same order when the other character at the place is trivial.
Formerly `New.Data.chiMLocal_zpow_mul_pow_eq_one`. -/
lemma residueCharOnDivisors_zpow_mul_pow_eq_one [NeZero order] {ψ : MulChar (ResField w) ℂ}
    (j : ℤ) (hψ : ψ = 1) :
    ((w.residueCharOnDivisors generator prime order h_prime h_residue h_dvd) ^ j * ψ) ^ order = 1 := by
  by_cases hw : w.Divides generator
  · have h_pow : (w.residueCharOnDivisors generator prime order h_prime h_residue h_dvd) ^
        order = 1 := by
      apply orderOf_dvd_iff_pow_eq_one.mp
      rw [orderOf_residueCharOnDivisors hw]
    rw [hψ, mul_one, ← zpow_natCast, ← zpow_mul, mul_comm j, zpow_mul, zpow_natCast, h_pow, one_zpow]
  · rw [residueCharOnDivisors_eq_one_of_not_divides hw, hψ, one_zpow, mul_one, one_pow]

end ChosenResidueChar

end NumberFields.FinPlace

/-! ## Characters of specified weight in a cyclotomic tower -/

namespace CyclotomicTower.Parameters

open NumberField Finset MulChar AutChar

variable {P : Parameters} {s : ℕ}

/-- An integral norm-one element equals the indicated power of the tower's root of unity.
Formerly `New.Data.zetaExponent_integral_spec`. -/
lemma zetaExponent_integral_unitary {γ : unitary (P.E s)} (hγ : IsIntegral ℤ (γ : P.E s)) :
    P.ζ s ^ P.zetaExponent s γ = γ := by
  have h_order : IsOfFinOrder (γ : P.E s) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, NeZero.pos _, pow_torsionOrder_eq_one γ hγ⟩
  exact (zetaExponent_spec h_order).2

/-- A family of weights congruent modulo the order of ζ gives a trivial product on
each power of ζ. Formerly `New.Data.prod_phi_zeta_pow_pow_liftWeight_zero_eq_one`. -/
lemma prod_phi_zeta_pow_eq_one_of_modEq (weight : InfinitePlace (P.E s) → ℕ) {offset : ℕ}
    (h_weight : ∀ v, weight v ≡ offset [MOD P.q₁ s]) (k : ℕ) :
    ∏ v : InfinitePlace (P.E s), NumberFields.Φ v (P.ζ s ^ k) ^ weight v = 1 := by
  have h_pow : (P.ζ s ^ k) ^ P.q₁ s = 1 := by
    rw [pow_right_comm, isPrimitiveRoot_zeta.pow_eq_one, one_pow]
  calc _ = ∏ v : InfinitePlace (P.E s), NumberFields.Φ v ((P.ζ s ^ k) ^ offset) :=
        prod_congr rfl fun v _ ↦ by rw [← map_pow, pow_eq_pow_of_modEq (h_weight v) h_pow]
    _ = Algebra.norm P.K ((P.ζ s ^ k) ^ offset) := prod_phi_eq_norm
    _ = 1 := by simp [norm_zeta_eq_one]

/-- Congruent weights and tame characters that are powers by a multiple of the torsion
order give an adelic character. At the finite places we prove that the reductions of
integral norm-one elements are killed by the prescribed power. This generalizes
`New.Data.exists_char_hasWeight` and its residue-torsion calculation. -/
lemma exists_hasWeight_of_congruent_weights_and_tame_powers
    (weight : InfinitePlace (P.E s) → ℕ) (tame : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ)
    (S : Finset (FinPlace (P.E s))) (h_support : ∀ w ∉ S, tame w = 1)
    {offset rootPower : ℕ}
    (h_weight : ∀ v, weight v ≡ offset [MOD P.q₁ s]) (h_div : P.q₁ s ∣ rootPower)
    (h_root : ∀ w ∈ S, ∃ ρ : MulChar (ResField w) ℂ, tame w = ρ ^ rootPower) (a n : ℕ) :
    ∃ μ : AutChar (P.E s),
      HasWeight μ (fun v : InfinitePlace (P.E s) ↦ -a * weight v) (tame ^ n) := by
  refine exists_hasWeight_of_prod_eq_one (S := S)
    (fun w hw ↦ by simp [Pi.pow_apply, h_support w hw]) fun γ hγ ↦ ?_
  let k := P.zetaExponent s γ
  have hk : P.ζ s ^ k = γ := zetaExponent_integral_unitary (algebraMap_mem_Ô.1 hγ)
  have hγ_pow : (γ : P.E s) ^ P.q₁ s = 1 := by
    rw [← hk, pow_right_comm, isPrimitiveRoot_zeta.pow_eq_one, one_pow]
  have h_inf : ∏ v : InfinitePlace (P.E s), NumberFields.Φ v (γ : P.E s) ^
      (-a * weight v : ℤ) = 1 := by
    simp_rw [mul_comm (-a : ℤ), zpow_mul, zpow_natCast, prod_zpow, ← hk,
      prod_phi_zeta_pow_eq_one_of_modEq weight h_weight, one_zpow]
  rw [h_inf, one_mul]
  refine prod_eq_one fun w hw ↦ ?_
  set x : ResField w := reduceAt w ⟨algebraMap (P.E s) (𝔸f (P.E s)) γ, hγ⟩ with x_def
  have hx : x ^ P.q₁ s = 1 := by simp [x_def, ← map_pow, hγ_pow, ← OneMemClass.one_def]
  have hx_pow : x ^ rootPower = 1 := by
    obtain ⟨c, hc⟩ := h_div
    rw [hc, pow_mul, hx, one_pow]
  obtain ⟨ρ, hρ⟩ := h_root w hw
  obtain ⟨u, hu⟩ : IsUnit x := .of_pow_eq_one hx (NeZero.ne _)
  have h_tame : tame w x = 1 := by
    rw [← hu, hρ, pow_apply_coe, hu, ← map_pow, hx_pow, map_one]
  rw [← hu, Pi.pow_apply, pow_apply_coe, hu, h_tame, one_pow]

end CyclotomicTower.Parameters

namespace NumberFields

open NumberField in
/-- The product of a conjugated integer and its conjugate keeps its natural
number value after extension of CM fields.
Formerly `New.Data.piM_mul_star` used the quadratic field and the cyclotomic tower. -/
lemma star_algebraMap_mul_algebraMap_eq_natCast
    {K E : Type} [Field K] [Field E] [NumberField K] [NumberField E]
    [IsCMField K] [IsCMField E] [Algebra K E]
    {a : 𝓞 K} {N : ℕ} (h_norm : a * star a = (N : 𝓞 K)) :
    star (algebraMap (𝓞 K) (𝓞 E) a) * algebraMap (𝓞 K) (𝓞 E) a = (N : 𝓞 E) := by
  have h_conj : algebraMap (𝓞 K) (𝓞 E) (star a) = star (algebraMap (𝓞 K) (𝓞 E) a) :=
    RingOfIntegers.ext (map_star_CM (algebraMap K E) (a : K))
  rw [← h_conj, ← map_mul, mul_comm, h_norm, map_natCast]

/-- An element whose product with its conjugate is a nonzero natural number is nonzero.
Formerly `New.Data.piMBar_ne_zero` used the product of the standard level primes. -/
lemma ne_zero_of_mul_star_eq_natCast
    {R : Type*} [Semiring R] [CharZero R] [Star R]
    {a : R} {N : ℕ} [NeZero N] (h_norm : a * star a = (N : R)) : a ≠ 0 :=
  left_ne_zero_of_mul (h_norm.trans_ne (Nat.cast_ne_zero.mpr (NeZero.ne N)))

open NumberField in
/-- An integer with nonzero natural norm has a finite set of finite-place divisors.
Formerly `New.Data.finite_isChosen` used the standard level generator. -/
lemma FinPlace.finite_divisors_of_mul_star_eq_natCast
    {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {a : 𝓞 E} {N : ℕ} [NeZero N] (h_norm : a * star a = (N : 𝓞 E)) :
    {w : FinPlace E | w.Divides a}.Finite :=
  finite_divisors (ne_zero_of_mul_star_eq_natCast h_norm)

/-- The conjugate product of a level generator factors at either of two distinct
primes, with the other prime coprime to it.
Formerly `New.Data.piM_mul_star_eq_levelPrime_mul_coprime`. -/
lemma mul_star_eq_prime_mul_coprime {R : Type*} [Semiring R] [Star R]
    {a : R} {prime : Fin 2 → ℕ}
    (h_product : a * star a = ((prime 0 * prime 1 : ℕ) : R))
    (h_prime : ∀ i, Nat.Prime (prime i)) (h_injective : Function.Injective prime) (i : Fin 2) :
    let c := prime i.rev
    a * star a = (prime i : R) * c ∧ (prime i).Coprime c := by
  have hi : i ≠ i.rev := by fin_cases i <;> decide
  have h_coprime : (prime i).Coprime (prime i.rev) :=
    (Nat.coprime_primes (h_prime i) (h_prime i.rev)).2 (h_injective.ne hi)
  have h_factors : prime 0 * prime 1 = prime i * prime i.rev := by
    fin_cases i <;> simp [mul_comm]
  exact ⟨by rw [h_product, h_factors, Nat.cast_mul], h_coprime⟩

end NumberFields

/-! ## Chosen places and characters of given weight -/

namespace New.Data

open Ideal NumberField Finset MulChar Parameters NeZero AutChar Nat

attribute [local instance low] Fintype.ofFinite

variable {P : Parameters} (D : Data P) {i : Fin 2} {w : FinPlace D.E}

/-- The complex conjugate of the integer `D.piMBar` of K, of norm p₀p₁, as an integer of E; the
chosen places are its prime divisors. -/
abbrev piM : 𝓞 D.E := star (algebraMap (𝓞 P.K) (𝓞 D.E) D.piMBar)

/-- The finite place w of E is chosen: it divides the complex conjugate of the integer `D.piMBar` of
K, of norm p₀p₁. -/
abbrev IsChosen (w : FinPlace D.E) : Prop := FinPlace.Divides w D.piM

/-! ### The chosen places -/

/-- The chosen places above the prime p_i = `D.levelPrime i`: the finite places w of E that are
chosen, that is, divide the complex conjugate of `D.piMBar` (`New.Data.IsChosen`, written out), and
divide p_i. -/
protected abbrev ChosenPlace (i : Fin 2) : Type :=
  FinPlace.AbovePrimeDividing D.piM (D.levelPrime i)

/-- The product of `D.piM` and its complex conjugate is `D.M = p₀ p₁` in 𝓞_E. -/
lemma piM_mul_star : D.piM * star D.piM = D.M := by
  simpa only [piM, star_star] using
    NumberFields.star_algebraMap_mul_algebraMap_eq_natCast (E := D.E) (a := D.piMBar) (N := D.M)
      (by simpa only [M, Nat.cast_mul] using D.piMBar_mul_star)

@[simp]
lemma piMBar_ne_zero : D.piMBar ≠ 0 :=
  NumberFields.ne_zero_of_mul_star_eq_natCast (N := D.M)
    (by simpa only [M, Nat.cast_mul] using D.piMBar_mul_star)

lemma piM_ne_zero : D.piM ≠ 0 :=
  NumberFields.ne_zero_of_mul_star_eq_natCast D.piM_mul_star

/-- A finite place w of E whose prime ideal contains `D.piM` (`D.IsChosen w`) lies above p₀ or p₁.
So the set of such places is the union over i = 0, 1 of the places that contain both `D.piM` and p_i
(`D.ChosenPlace i`). -/
lemma isChosen_iff : D.IsChosen w ↔ ∃ i : Fin 2, D.IsChosen w ∧ ↑(D.levelPrime i) ∈ w.asIdeal :=
  ⟨fun hw ↦ ⟨w.firstLevelPrimeIndex D.levelPrime, hw,
    w.firstLevelPrimeIndex_mem_of_divides D.levelPrime D.piM_mul_star hw⟩,
    fun ⟨_, hw, _⟩ ↦ hw⟩

/-- If a finite place w of E lies above the prime p_i = `D.levelPrime i` of the data, then its
absolute norm `w.q`, the number of elements of the residue field, equals p_i; that is, w has residue
degree one. -/
lemma q_eq_levelPrime (hw : ↑(D.levelPrime i) ∈ w.asIdeal) : w.q = D.levelPrime i :=
  q_eq_of_modEq_one (D.levelPrime_modEq_one i) hw

lemma finite_isChosen : {w : FinPlace D.E | D.IsChosen w}.Finite :=
  FinPlace.finite_divisors_of_mul_star_eq_natCast D.piM_mul_star

/-! ### The residue characters ω -/

/-- The standard residue characters are the q₂-th powers on the divisors of π_M. -/
def chiMLocal (w : FinPlace D.E) : MulChar (ResField w) ℂ :=
  w.residueCharOnDivisors D.piM D.levelPrime (P.q₂ D.towerExp) D.levelPrime_prime
    (fun hw ↦ D.q_eq_levelPrime (w.firstLevelPrimeIndex_mem_of_divides D.levelPrime D.piM_mul_star hw))
    D.dvd_levelPrime_sub_one

@[simp]
lemma chiMLocal_eq_one_of_not_isChosen (hw : ¬D.IsChosen w) : D.chiMLocal w = 1 :=
  FinPlace.residueCharOnDivisors_eq_one_of_not_divides hw

/-! ### The characters `chiZero` and `chiM`, and pairs -/

/-- For all natural numbers a and n there is a character μ of U(1)(𝔸), the norm-one adeles of E,
trivial on the elements coming from E, of weight v ↦ -a·w₀(v) and tame part (ω_w^n)_w: for u with
integral finite part, μ(u) = ∏_v u_v^{-a·w₀(v)} · ∏_w ω_w(u mod w)^n, over the infinite places v and
the finite places w. Here w₀(v) = `D.liftWeight 0 v` is the natural number `D.weight v + D.r ^ 8`,
and ω_w = `D.chiMLocal w` is a character of the residue field at w, of order q₂ if w divides `D.piM`
and trivial otherwise. -/
lemma exists_char_hasWeight (a n : ℕ) :
    ∃ μ : AutChar D.E, HasWeight μ (fun v : InfinitePlace D.E ↦ -a * D.liftWeight 0 v)
      (D.chiMLocal ^ n) := by
  have h_weight (v : D.Φ) : D.liftWeight 0 v ≡ D.halfGap [MOD D.q₁] := by
    simpa [liftWeight_eq] using (D.q₁_dvd_weight v).modEq_zero_nat.add_right D.halfGap
  have h_div : D.q₁ ∣ P.q₂ D.towerExp := (dvd_mul_right _ P.d).trans q₁_mul_d_dvd_q₂
  refine exists_hasWeight_of_congruent_weights_and_tame_powers
    (D.liftWeight 0) D.chiMLocal D.finite_isChosen.toFinset
    (fun w hw ↦ D.chiMLocal_eq_one_of_not_isChosen (by simpa using hw))
    h_weight h_div ?_ a n
  intro w hw
  rw [chiMLocal, FinPlace.residueCharOnDivisors,
    dite_eq_left (show D.IsChosen w by simpa using hw)]
  exact ⟨_, rfl⟩

/-- A fixed character of U(1)(𝔸), trivial on rational points, of weight −w₀ (`New.Data.liftWeight`
at j = 0) and trivial tame part. -/
def chiZero : AutChar D.E := (D.exists_char_hasWeight 1 0).choose

/-- A fixed character of U(1)(𝔸), trivial on rational points, of weight 0 and tame part ω
(`New.Data.chiMLocal`). -/
def chiM : AutChar D.E := (D.exists_char_hasWeight 0 1).choose

lemma chiZero_hasWeight :
    D.chiZero.HasWeight (fun v : InfinitePlace D.E ↦ -D.liftWeight 0 v) 1 := by
  simpa [chiZero] using (D.exists_char_hasWeight 1 0).choose_spec

lemma chiM_hasWeight : D.chiM.HasWeight 0 D.chiMLocal := by
  simpa [chiM, Pi.zero_def] using (D.exists_char_hasWeight 0 1).choose_spec

end New.Data

end
