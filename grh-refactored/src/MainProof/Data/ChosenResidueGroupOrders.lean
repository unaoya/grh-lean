module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders
public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import NumberTheory.CyclotomicTower.NumberTheory.Field.WeilData
public import NumberTheory.CyclotomicTower.Setting.Parameters.SplitPrimeProductNorm
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import MainProof.Data.LevelMChosenPlaces

/-!
# Chosen places and the product of residue group orders

The chosen places above each of the two primes have the same cardinality as the
infinite places. Their residue groups give the order bound used at the principal level.
-/

open Analysis ClassField NumberField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

open Parameters Real Finset Subgroup Fintype Function Embedding

variable {P : Parameters} {D : AdmissibleData P} (i : Fin 2) {w : FinPlace D.E}

/-- The conjugated image of `piMBar` has norm the product of the two distinct
level primes, which split completely in the tower field. -/
lemma levelPrime_isSplitPrimeProductNorm (D : AdmissibleData P) :
    P.IsSplitPrimeProductNorm D.towerExp D.levelPrime D.piM :=
  ⟨D.levelPrime_prime, D.levelPrime_injective, D.levelPrime_modEq_one,
    by simpa only [Fin.prod_univ_two, AdmissibleData.M] using D.piM_mul_star⟩

lemma card_chosenPlace : Fintype.card (D.ChosenPlace i) = D.f :=
  card_abovePrimeDividing (D.levelPrime_modEq_one i)
    (D.levelPrime_isSplitPrimeProductNorm.mul_star_eq_prime_mul_coprime i)

/-- The integer `D.piM`, whose prime divisors are the chosen places, is a uniformiser at each place
that divides it. -/
lemma intValuation_piM (hπ_mem : D.piM ∈ w.asIdeal) :
    w.intValuation D.piM = WithZero.exp (-1) :=
  intValuation_eq_exp_neg_one_of_mem D.levelPrime_modEq_one
    D.levelPrime_isSplitPrimeProductNorm.mul_star_eq_prime_mul_coprime hπ_mem

/-- The product, over the chosen places above `D.levelPrime 0` and `D.levelPrime 1`, of the orders
of the groups `GL (r t)` over the residue fields, for the rank r = `D.r` and t = `D.t` = 5 r. It is
a common multiple of the orders of the stabilisers in
`AdmissibleData.card_classAut_dvd_chosenGroupOrder`. -/
def chosenGroupOrder : ℕ :=
  residueLinearGroupOrder (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) (D.r * D.t)
  deriving NeZero

/-- The norms `w.q` of the chosen places `w` above p₀ and p₁ have product M^f, where
M = `D.M` = p₀ p₁ and f = `D.f` is the number of infinite places of E. -/
lemma prod_q_chosenPlace : ∏ x : (i : Fin 2) × D.ChosenPlace i,
  ((FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) x).q = D.M ^ D.f :=
  prod_q_ofAbovePrimeDividing D.levelPrime_modEq_one D.levelPrime_isSplitPrimeProductNorm.mul_star_eq_prime_mul_coprime

/-- The chosen places, indexed by the pairs (i, w) with w a chosen place above p_i, are pairwise
distinct, and none is the conjugate of one of them. -/
instance isConjApart_chosenPlace : IsConjApart (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) :=
  isConjApart_ofAbovePrimeDividing D.levelPrime_modEq_one
    D.levelPrime_isSplitPrimeProductNorm.mul_star_eq_prime_mul_coprime D.levelPrime_injective

/-- The places `(FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) x`, for x = (i, w) with w a chosen place above p_i, are exactly the
chosen places. -/
lemma range_chosenPlace : Set.range (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) = {w : FinPlace D.E | D.IsChosen w} :=
  FinPlace.range_ofAbovePrimeDividing D.piM_mul_star

/-! ### The residue characters, and size bounds -/

lemma IsChosen.not_star (hw : D.IsChosen w) : ¬D.IsChosen (star w) :=
  not_mem_star_of_mem D.levelPrime_modEq_one D.levelPrime_isSplitPrimeProductNorm.mul_star_eq_prime_mul_coprime hw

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
    simpa only [AdmissibleData.chosenGroupOrder, AdmissibleData.M, Nat.cast_mul] using
      log_residueLinearGroupOrder_le_of_levelProduct D.levelPrime_isSplitPrimeProductNorm (D.r * D.t)
  exact hasLogUpper_of_le_of_nonneg (h_log.trans h_size) (log_natCast_nonneg _)

end AdmissibleData

end
