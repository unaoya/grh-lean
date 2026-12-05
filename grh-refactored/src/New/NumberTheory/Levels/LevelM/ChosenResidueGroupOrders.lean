module

public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import NumberTheory.CyclotomicTower.NumberTheory.Field.WeilData
public import New.NumberTheory.Levels.LevelM.ChosenPlaceFamily

/-!
# Chosen places and the product of residue group orders

The chosen places above each of the two primes have the same cardinality as the
infinite places. Their residue groups give the order bound used at the principal level.
-/

open New Analysis ClassField NumberField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace NumberFields

open Finset Fintype Function Embedding

variable {E : Type*} [Field E] [CMType E] {ι : Type*}

/-- The product of the orders of the general linear groups over the residue fields of
the indexed places. This is the cardinality used by the former `New.Data.chosenGroupOrder`. -/
def residueLinearGroupOrder (places : ι → FinPlace E) (rank : ℕ) : ℕ :=
  Nat.card (∀ i : ι, GL (Fin rank) (ResField (places i)))

instance [Finite ι] (places : ι → FinPlace E) (rank : ℕ) :
    NeZero (residueLinearGroupOrder places rank) where
  out := Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩

/-- Products of residue groups of smaller rank embed by adjoining an identity block.
Formerly `New.Data.card_GL_dvd_chosenGroupOrder` used the standard chosen places and rank. -/
lemma card_GL_dvd_residueLinearGroupOrder [Finite ι] (places : ι → FinPlace E)
    {n : Type*} [Fintype n] [DecidableEq n] {rank : ℕ} (hn : Fintype.card n ≤ rank) :
    Nat.card (∀ i : ι, GL n (ResField (places i))) ∣ residueLinearGroupOrder places rank := by
  obtain ⟨u⟩ : Nonempty (n ↪ Fin rank) := nonempty_of_card_le (by simpa using hn)
  exact Subgroup.card_dvd_of_injective (.piMap fun _ ↦ extendGL u)
    (.piMap fun _ ↦ extendGL_injective u)

namespace FinPlace

open Ideal

/-- The family of places above either prime dividing the norm of `a` has range
exactly the places dividing `a`. Formerly `New.Data.range_chosenPlace`. -/
lemma range_ofAbovePrimeDividing {a : 𝓞 E} {p : Fin 2 → ℕ}
    (h_norm : a * star a = (p 0 * p 1 : ℕ)) :
    Set.range (ofAbovePrimeDividing a p) = {w : FinPlace E | a ∈ w.asIdeal} := by
  ext w
  refine ⟨fun ⟨⟨i, u, hu, _⟩, h⟩ ↦ ?_, fun hw ↦ ?_⟩
  · exact h ▸ hu
  · exact ⟨⟨w.firstLevelPrimeIndex p, w, hw, w.firstLevelPrimeIndex_mem_of_divides p h_norm hw⟩, rfl⟩

end FinPlace

/-- A power of a residue character supported on selected places is nontrivial
exactly at a selected place where the common order does not divide the exponent. -/
lemma residueChar_zpow_ne_one_iff_not_dvd (χ : ∀ w : FinPlace E, MulChar (ResField w) ℂ)
    (chosen : FinPlace E → Prop) {order : ℕ}
    (h_order : ∀ {w}, chosen w → orderOf (χ w) = order)
    (h_trivial : ∀ w, ¬chosen w → χ w = 1) (n : ℤ) (w : FinPlace E) :
    (χ ^ n) w ≠ 1 ↔ chosen w ∧ ¬order ∣ n.natAbs := by
  by_cases h : chosen w
  · change χ w ^ n ≠ 1 ↔ chosen w ∧ ¬order ∣ n.natAbs
    simp only [h, true_and]
    rw [Ne, ← orderOf_dvd_iff_zpow_eq_one, h_order h, Int.natCast_dvd]
  · simp [h, h_trivial w h]

/-- A nonzero power below the given order detects precisely the places where the
residue character has that order. Formerly `New.Data.chiMLocal_zpow_ne_one_iff_isChosen`. -/
lemma residueChar_zpow_ne_one_iff (χ : ∀ w : FinPlace E, MulChar (ResField w) ℂ)
    (chosen : FinPlace E → Prop) {threshold bound order : ℕ}
    (h_order : ∀ {w}, chosen w → orderOf (χ w) = order)
    (h_trivial : ∀ w, ¬chosen w → χ w = 1) (h_dvd : bound ∣ order)
    (h_bound : threshold < bound) (n : ℤ) (hn_ne : n ≠ 0)
    (hn_le : n.natAbs ≤ threshold) (w : FinPlace E) :
    (χ ^ n) w ≠ 1 ↔ chosen w := by
  have h_not : ¬order ∣ n.natAbs := fun hn ↦
    Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.2 hn_ne) (hn_le.trans_lt h_bound) (h_dvd.trans hn)
  rw [residueChar_zpow_ne_one_iff_not_dvd χ chosen h_order h_trivial, and_iff_left h_not]

end NumberFields

namespace CyclotomicTower.Parameters

open Real Finset Fintype Function

variable {P : Parameters} {s : ℕ} {a : 𝓞 (P.E s)}

/-- A bijection between infinite places and the places above a split prime that
divide `a`. This uses the choice already present in `New.Data.chosenEquiv`. -/
def infinitePlaceEquivAbovePrimeDividing {p : ℕ} [Fact p.Prime] {c : ℕ}
    (h_split : p ≡ 1 [MOD P.q₁ s * P.d])
    (h_norm : a * star a = p * c ∧ p.Coprime c) :
    P.Φ s ≃ FinPlace.AbovePrimeDividing a p :=
  (nonempty_infinitePlace_equiv_finPlace h_split h_norm.1 h_norm.2).some

/-- The number of the selected places above a split prime is the number of infinite
places. Formerly `New.Data.card_chosenPlace`. -/
lemma card_abovePrimeDividing {p : ℕ} [Fact p.Prime] {c : ℕ}
    (h_split : p ≡ 1 [MOD P.q₁ s * P.d])
    (h_norm : a * star a = p * c ∧ p.Coprime c) :
    Fintype.card (FinPlace.AbovePrimeDividing a p) = Core.numInfPlaces (P.E s) :=
  (card_congr (infinitePlaceEquivAbovePrimeDividing h_split h_norm)).symm

/-- One of a pair of conjugate places above a split prime divides the generator.
Formerly `New.Data.isChosen_star_iff`. -/
lemma divides_star_iff {p : ℕ} [Fact p.Prime] {c : ℕ}
    (h_split : p ≡ 1 [MOD P.q₁ s * P.d])
    (h_norm : a * star a = p * c) (h_coprime : p.Coprime c)
    {w : FinPlace (P.E s)} (hw : (p : 𝓞 (P.E s)) ∈ w.asIdeal) :
    a ∈ (star w).asIdeal ↔ a ∉ w.asIdeal := by
  rw [mem_star_place, star_mem_iff_notMem h_split hw h_norm h_coprime]

/-- The residue linear group at a place over a split prime has the order of the
linear group over the field of prime order. Formerly `New.Data.card_GL_resField_eq_card_GL_zmod`. -/
lemma card_GL_resField_eq_card_GL_zmod_of_split {p : ℕ} [Fact p.Prime]
    (h_split : p ≡ 1 [MOD P.q₁ s * P.d]) {w : FinPlace (P.E s)}
    (hw : (p : 𝓞 (P.E s)) ∈ w.asIdeal) (rank : ℕ) :
    Nat.card (GL (Fin rank) (ResField w)) = Nat.card (GL (Fin rank) (ZMod p)) := by
  let := Fintype.ofFinite (ResField w)
  let e := ZMod.ringEquivOfPrime (ResField w) (Fact.out : p.Prime) (by
    rw [← Nat.card_eq_fintype_card, card_ResField, q_eq_of_modEq_one h_split hw])
  exact Nat.card_congr (Units.mapEquiv e.symm.mapMatrix.toMulEquiv).toEquiv

section TwoPrimes

variable {p : Fin 2 → ℕ} [∀ i, Fact (p i).Prime]
  (h_split : ∀ i, p i ≡ 1 [MOD P.q₁ s * P.d])
  (h_norm : ∀ i, a * star a = p i * p i.rev ∧ (p i).Coprime (p i.rev))

include h_split h_norm in
/-- A conjugate pair above one of the two split primes contains exactly one
place dividing the generator. -/
lemma divides_star_iff_ofAbovePrimeDividing {i : Fin 2} {w : FinPlace (P.E s)}
    (hw : (p i : 𝓞 (P.E s)) ∈ w.asIdeal) :
    a ∈ (star w).asIdeal ↔ a ∉ w.asIdeal :=
  divides_star_iff (h_split i) (h_norm i).1 (h_norm i).2 hw

include h_split h_norm in
/-- At any place dividing the generator, its valuation is that of a uniformiser.
Formerly `New.Data.intValuation_piM`. -/
lemma intValuation_eq_exp_neg_one_of_mem {w : FinPlace (P.E s)} (hw : a ∈ w.asIdeal) :
    w.intValuation a = WithZero.exp (-1) := by
  have h_prod : a * star a = (p 0 * p 1 : ℕ) := by
    have h_rev : (0 : Fin 2).rev = 1 := by decide
    simpa only [Nat.cast_mul, h_rev] using (h_norm (0 : Fin 2)).1
  have h_range : w ∈ Set.range (FinPlace.ofAbovePrimeDividing a p) := by
    rw [FinPlace.range_ofAbovePrimeDividing h_prod]
    exact hw
  obtain ⟨⟨i, u, hu, hp⟩, rfl⟩ := h_range
  exact intValuation_eq_of_mul_star (h_split i) hp (h_norm i).1 (h_norm i).2 hu

include h_split h_norm in
/-- A place dividing the generator cannot have a conjugate that also divides it.
Formerly `New.Data.IsChosen.not_star`. -/
lemma not_mem_star_of_mem {w : FinPlace (P.E s)} (hw : a ∈ w.asIdeal) :
    a ∉ (star w).asIdeal := by
  have h_prod : a * star a = (p 0 * p 1 : ℕ) := by
    have h_rev : (0 : Fin 2).rev = 1 := by decide
    simpa only [Nat.cast_mul, h_rev] using (h_norm (0 : Fin 2)).1
  have h_range : w ∈ Set.range (FinPlace.ofAbovePrimeDividing a p) := by
    rw [FinPlace.range_ofAbovePrimeDividing h_prod]
    exact hw
  obtain ⟨⟨i, u, hu, hp⟩, rfl⟩ := h_range
  exact fun h_star ↦ (divides_star_iff (h_split i) (h_norm i).1 (h_norm i).2 hp).1 h_star hu

include h_split h_norm in
/-- The family of chosen places contains each place only once and contains no
conjugate pair. Formerly `New.Data.isConjApart_chosenPlace`. -/
lemma isConjApart_ofAbovePrimeDividing (h_injective : Injective p) :
    IsConjApart (FinPlace.ofAbovePrimeDividing a p) where
  injective := by
    rintro ⟨i, w, _, hw⟩ ⟨j, u, _, hu⟩ (rfl : w = u)
    obtain rfl : i = j :=
      h_injective ((q_eq_of_modEq_one (h_split i) hw).symm.trans (q_eq_of_modEq_one (h_split j) hu))
    rfl
  star_ne := by
    rintro ⟨i, w, hw, hp⟩ ⟨j, u, hu, _⟩ (rfl : star w = u)
    exact (divides_star_iff (h_split i) (h_norm i).1 (h_norm i).2 hp).1 hu hw

include h_split h_norm in
/-- The product of the norms of the selected places is the norm of the generator
raised to the number of infinite places. Formerly `New.Data.prod_q_chosenPlace`. -/
lemma prod_q_ofAbovePrimeDividing : ∏ x : (i : Fin 2) × FinPlace.AbovePrimeDividing a (p i),
    (FinPlace.ofAbovePrimeDividing a p x).q = (p 0 * p 1) ^ Core.numInfPlaces (P.E s) := by
  have h_q (i : Fin 2) (w : FinPlace.AbovePrimeDividing a (p i)) :
      w.val.q = p i := q_eq_of_modEq_one (h_split i) w.property.right
  have h_card (i : Fin 2) :
      Fintype.card (FinPlace.AbovePrimeDividing a (p i)) = Core.numInfPlaces (P.E s) :=
    card_abovePrimeDividing (h_split i) (h_norm i)
  simp [FinPlace.ofAbovePrimeDividing, Fintype.prod_sigma, h_q, h_card, mul_pow]

include h_split h_norm in
/-- Multiply the prime-field orders for the two completely split primes, each
with exponent the number of infinite places. Formerly `New.Data.card_pi_GL_chosenPlace`. -/
lemma residueLinearGroupOrder_eq_prod (rank : ℕ) :
    residueLinearGroupOrder (FinPlace.ofAbovePrimeDividing a p) rank =
      ∏ i : Fin 2, Nat.card (GL (Fin rank) (ZMod (p i))) ^ Core.numInfPlaces (P.E s) := by
  calc residueLinearGroupOrder (FinPlace.ofAbovePrimeDividing a p) rank
    _ = ∏ i : Fin 2, ∏ w : FinPlace.AbovePrimeDividing a (p i), Nat.card (GL (Fin rank) (ResField w.val)) :=
      Nat.card_pi.trans (Fintype.prod_sigma _)
    _ = _ := by
      have h_group (i : Fin 2) (w : FinPlace.AbovePrimeDividing a (p i)) :=
        card_GL_resField_eq_card_GL_zmod_of_split (h_split i) w.property.right rank
      have h_card (i : Fin 2) :=
        card_abovePrimeDividing (h_split i) (h_norm i)
      simp only [h_group, prod_const, card_univ, h_card]

include h_split h_norm in
/-- Bound the residue linear group order by a power of the product of the two split primes. -/
lemma residueLinearGroupOrder_le_pow (rank : ℕ) :
    residueLinearGroupOrder (FinPlace.ofAbovePrimeDividing a p) rank ≤
      (p 0 * p 1) ^ (rank ^ 2 * Core.numInfPlaces (P.E s)) := by
  calc _ = ∏ i : Fin 2, Nat.card (GL (Fin rank) (ZMod (p i))) ^ Core.numInfPlaces (P.E s) :=
        residueLinearGroupOrder_eq_prod h_split h_norm rank
    _ ≤ ∏ i : Fin 2, (p i ^ rank ^ 2) ^ Core.numInfPlaces (P.E s) := by
        gcongr with i
        simpa using card_GL_le (n := Fin rank) (ZMod (p i))
    _ = _ := by simp only [← pow_mul, Fin.prod_univ_two, mul_pow (p 0)]

include h_split h_norm in
/-- Bound the logarithm of the product of the residue group orders by a supplied
bound on the power of the norm of the generator. Formerly `New.Data.log_chosenGroupOrder_le`. -/
lemma log_residueLinearGroupOrder_le (rank : ℕ) {B : ℝ}
    (h_bound : (rank : ℝ) ^ 2 * Core.numInfPlaces (P.E s) * log (p 0 * p 1 : ℕ) ≤ B) :
    log (residueLinearGroupOrder (FinPlace.ofAbovePrimeDividing a p) rank) ≤ B := by
  calc log (residueLinearGroupOrder (FinPlace.ofAbovePrimeDividing a p) rank)
    _ ≤ log ((p 0 * p 1) ^ (rank ^ 2 * Core.numInfPlaces (P.E s)) : ℕ) :=
      log_le_log (Nat.cast_pos.2 (NeZero.pos _)) (Nat.cast_le.2 (residueLinearGroupOrder_le_pow h_split h_norm rank))
    _ = (rank : ℝ) ^ 2 * Core.numInfPlaces (P.E s) * log (p 0 * p 1 : ℕ) := by simp
    _ ≤ B := h_bound

end TwoPrimes

/-- For two distinct split primes whose product is the norm of the generator, the
logarithm of the residue linear group order is at most the logarithm of that
product multiplied by the number of infinite places and the square of the rank.
Formerly `New.Data.instHasLogUpperLogCastRealChosenGroupOrderHMulOfNatLogX`
supplied the split primes of the standard level. -/
lemma log_residueLinearGroupOrder_le_of_levelProduct
    {P : Parameters} {s : ℕ} {a : 𝓞 (P.E s)} {p : Fin 2 → ℕ}
    (h_prime : ∀ i, (p i).Prime) (h_injective : Function.Injective p)
    (h_split : ∀ i, p i ≡ 1 [MOD P.q₁ s * P.d])
    (h_product : a * star a = (p 0 * p 1 : ℕ)) (rank : ℕ) :
    log (residueLinearGroupOrder (FinPlace.ofAbovePrimeDividing a p) rank) ≤
      (rank : ℝ) ^ 2 * Core.numInfPlaces (P.E s) * log (p 0 * p 1 : ℕ) := by
  let _ (i : Fin 2) : Fact (p i).Prime := ⟨h_prime i⟩
  exact log_residueLinearGroupOrder_le h_split
    (NumberFields.mul_star_eq_prime_mul_coprime h_product h_prime h_injective) rank le_rfl

end CyclotomicTower.Parameters

namespace New.Data

open Parameters Real Finset Subgroup Fintype Function Embedding

variable {P : Parameters} {D : Data P} (i : Fin 2) {w : FinPlace D.E} {n : Type} [Fintype n]
  [DecidableEq n]

/-- A chosen bijection from the infinite places of E to the chosen places above p_i. -/
def chosenEquiv : D.Φ ≃ D.ChosenPlace i :=
  infinitePlaceEquivAbovePrimeDividing (D.levelPrime_modEq_one i)
    (NumberFields.mul_star_eq_prime_mul_coprime D.piM_mul_star D.levelPrime_prime
      D.levelPrime_injective i)

lemma card_chosenPlace : Fintype.card (D.ChosenPlace i) = D.f :=
  card_abovePrimeDividing (D.levelPrime_modEq_one i)
    (NumberFields.mul_star_eq_prime_mul_coprime D.piM_mul_star D.levelPrime_prime
      D.levelPrime_injective i)

/-- The integer `D.piM`, whose prime divisors are the chosen places, is a uniformiser at each place
that divides it. -/
lemma intValuation_piM (hπ_mem : D.piM ∈ w.asIdeal) :
    w.intValuation D.piM = WithZero.exp (-1) :=
  intValuation_eq_exp_neg_one_of_mem D.levelPrime_modEq_one
    (NumberFields.mul_star_eq_prime_mul_coprime D.piM_mul_star
      D.levelPrime_prime D.levelPrime_injective) hπ_mem

/-- The product, over the chosen places above `D.levelPrime 0` and `D.levelPrime 1`, of the orders
of the groups `GL (r t)` over the residue fields, for the rank r = `D.r` and t = `D.t` = 5 r. It is
a common multiple of the orders of the stabilisers in
`New.Data.card_classAut_dvd_chosenGroupOrder`. -/
def chosenGroupOrder : ℕ :=
  residueLinearGroupOrder (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) (D.r * D.t)
  deriving NeZero

/-- The norms `w.q` of the chosen places `w` above p₀ and p₁ have product M^f, where
M = `D.M` = p₀ p₁ and f = `D.f` is the number of infinite places of E. -/
lemma prod_q_chosenPlace : ∏ x : (i : Fin 2) × D.ChosenPlace i,
  ((FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) x).q = D.M ^ D.f :=
  prod_q_ofAbovePrimeDividing D.levelPrime_modEq_one (NumberFields.mul_star_eq_prime_mul_coprime D.piM_mul_star
    D.levelPrime_prime D.levelPrime_injective)

/-- Of a place `w` above the prime `D.levelPrime i` and its conjugate, exactly one is chosen. -/
lemma isChosen_star_iff {i : Fin 2} {w : FinPlace D.E} (hw : ↑(D.levelPrime i) ∈ w.asIdeal) :
    D.IsChosen (star w) ↔ ¬D.IsChosen w :=
  divides_star_iff_ofAbovePrimeDividing D.levelPrime_modEq_one
    (NumberFields.mul_star_eq_prime_mul_coprime D.piM_mul_star
      D.levelPrime_prime D.levelPrime_injective) hw

/-- For a finite index type `n` with at most `D.r * D.t` elements, the order of the product of the
groups `GL n (ResField w)`, over the chosen places w above `D.levelPrime 0` and `D.levelPrime 1`,
divides `D.chosenGroupOrder`. -/
lemma card_GL_dvd_chosenGroupOrder (hn : Fintype.card n ≤ D.r * D.t) :
    Nat.card (∀ x : (i : Fin 2) × D.ChosenPlace i, GL n (ResField ((FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) x))) ∣
      D.chosenGroupOrder :=
  card_GL_dvd_residueLinearGroupOrder (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) hn

/-- The chosen places, indexed by the pairs (i, w) with w a chosen place above p_i, are pairwise
distinct, and none is the conjugate of one of them. -/
instance isConjApart_chosenPlace : IsConjApart (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) :=
  isConjApart_ofAbovePrimeDividing D.levelPrime_modEq_one
    (NumberFields.mul_star_eq_prime_mul_coprime D.piM_mul_star
      D.levelPrime_prime D.levelPrime_injective) D.levelPrime_injective

/-- The places `(FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) x`, for x = (i, w) with w a chosen place above p_i, are exactly the
chosen places. -/
lemma range_chosenPlace : Set.range (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) = {w : FinPlace D.E | D.IsChosen w} :=
  FinPlace.range_ofAbovePrimeDividing D.piM_mul_star

/-! ### The residue characters, and size bounds -/

lemma IsChosen.not_star (hw : D.IsChosen w) : ¬D.IsChosen (star w) :=
  not_mem_star_of_mem D.levelPrime_modEq_one (NumberFields.mul_star_eq_prime_mul_coprime D.piM_mul_star
    D.levelPrime_prime D.levelPrime_injective) hw

/-- The character `D.chiMLocal w` of the residue field at `w` is trivial unless `w` is chosen, and
then it has order `P.q₂ D.towerExp = (P.q₀ * P.d) ^ (D.towerExp + 6)`, which exceeds `8 * D.m`. For
an integer `n` with `n ≠ 0` and `|n| ≤ 8 * D.m`, where `D.m` is the number of lifts, its `n`-th
power is nontrivial exactly when `w` is chosen. -/
lemma chiMLocal_zpow_ne_one_iff_isChosen (n : ℤ) (hn_ne : n ≠ 0) (hn_le : n.natAbs ≤ 8 * D.m)
    (w : FinPlace D.E) : (D.chiMLocal ^ n) w ≠ 1 ↔ D.IsChosen w :=
  residueChar_zpow_ne_one_iff D.chiMLocal D.IsChosen
    (fun hw ↦ FinPlace.orderOf_residueCharOnDivisors hw)
    (fun _ ↦ FinPlace.residueCharOnDivisors_eq_one_of_not_divides)
    q₁_mul_d_dvd_q₂ D.nat_lt_of_hasLogBound
    n hn_ne hn_le w

/-- The bound `log chosenGroupOrder ≤ D.x ^ 32 = exp (32 * D.logX)`, as a logarithmic upper
bound. -/
instance : D.HasLogUpper (log D.chosenGroupOrder) (32 * D.logX) := by
  have h_size : (D.r * D.t : ℝ) ^ 2 * D.f * log D.M ≤ exp (32 * D.logX) :=
    D.le_of_hasLogBound
  have h_log : log D.chosenGroupOrder ≤ (D.r * D.t : ℝ) ^ 2 * D.f * log D.M := by
    simpa only [Data.chosenGroupOrder, Data.M, Nat.cast_mul] using
      log_residueLinearGroupOrder_le_of_levelProduct
        D.levelPrime_prime D.levelPrime_injective D.levelPrime_modEq_one D.piM_mul_star (D.r * D.t)
  exact hasLogUpper_of_le_of_nonneg (h_log.trans h_size) (log_natCast_nonneg _)

end New.Data

end
