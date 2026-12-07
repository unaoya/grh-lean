module

public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.ChosenResidueGroupOrders
public import AutomorphicTheory.AutomorphicForm.Levels.ChosenLevel
public import MainProof.Data.Defs
public import MainProof.Data.Sizes.LevelPrimes
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Scales

/-!
# The level at the chosen places and its stabilisers

The chosen level consists of elements reducing to the identity at the chosen places.
In bounded rank its stabilisers are trivial, and the stabiliser orders at integral levels
divide the chosen group order.

| Notation | Meaning |
|---|---|
| `p` | The rational primes indexing the chosen places |
| `a` | Generator defining the chosen places |
| `n` | Index type of the original matrices |
| `r` | Ambient rank of the residue general linear groups |
| `K` | Integral level whose stabiliser is studied |
-/

open Analysis AutomorphicForm ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

/-! ## Standard data -/

namespace AdmissibleData

open Parameters Real Finset Subgroup Fintype Function Embedding

variable {P : Parameters} {D : AdmissibleData P} (i : Fin 2) {w : FinPlace D.E} {n : Type} [Fintype n]
  [DecidableEq n]

/-- The elements of the finite adelic unitary group on the index set `n` that are integral and
reduce to `1` at every chosen place, that is, at every prime divisor of `D.piM`. -/
abbrev chosenLevel : Subgroup (Gf D.E n) := levelOf (n := n) (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) ⊥

variable {K : Subgroup (Gf D.E n)}

/-- If n has at most `2 * D.n D.m` elements, every subgroup K of `AdmissibleData.chosenLevel` is
sufficiently small: the stabiliser of each point gK in the rational unitary group is trivial. -/
lemma classAut_eq_bot_of_le_chosenLevel (hK : K ≤ D.chosenLevel)
    (hn : Fintype.card n ≤ 2 * D.n D.m) : ∀ g : Gf D.E n, classAut stdRatPoints K g = ⊥ := by
  intro g
  have h_rank : Fintype.card n ≤ 4 * D.n D.m := hn.trans (by omega)
  exact AutomorphicForm.classAut_eq_bot_of_le_levelOf_twoPrimeDivisors D.levelPrime 0
    (D.levelPrime_modEq_one 0)
    (NumberFields.mul_star_eq_prime_mul_coprime D.piM_mul_star D.levelPrime_prime D.levelPrime_injective 0)
    ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h_rank) 2).trans_lt
      D.nat_lt_of_hasLogBound) hK g

/-- For the standard definite hermitian space on an index set `n` with at most `2 * D.n D.m`
elements, a subgroup K of the stabiliser of the standard lattice and any finite adelic g, the
stabiliser of gK in the rational unitary group has order dividing `AdmissibleData.chosenGroupOrder`.

A consequence of a unitary variant of Minkowski's lemma on integral matrices of finite order. -/
lemma card_classAut_dvd_chosenGroupOrder (hn : Fintype.card n ≤ 2 * D.n D.m)
    (hK : K ≤ stdLevel D.E n) (g : Gf D.E n) :
    Nat.card (classAut stdRatPoints K g) ∣ D.chosenGroupOrder := by
  have h_rank₄ : Fintype.card n ≤ 4 * D.n D.m := hn.trans (by omega)
  have h_rank : 2 * D.n D.m ≤ D.r * D.t := D.nat_le_of_hasLogBound
  exact AutomorphicForm.card_classAut_dvd_residueLinearGroupOrder_of_twoPrimeDivisors
    D.levelPrime 0 (D.levelPrime_modEq_one 0)
    (NumberFields.mul_star_eq_prime_mul_coprime D.piM_mul_star D.levelPrime_prime D.levelPrime_injective 0)
    ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h_rank₄) 2).trans_lt D.nat_lt_of_hasLogBound)
    (hn.trans h_rank) hK g

end AdmissibleData

end
