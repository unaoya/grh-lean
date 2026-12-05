module

public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import New.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders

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

open New Analysis AutomorphicForm ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace AutomorphicForm

open Subgroup Function

/-- If the kernel level at the chosen places has trivial stabiliser at
`g`, reduction embeds the stabiliser at an integral level in the group
of residue matrices. -/
theorem card_classAut_dvd_card_reduceFamily_of_free
    {E n I : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {K : Subgroup (Gf E n)} (w : I → FinPlace E)
    (hK : K ≤ stdLevel E n) (g : Gf E n)
    (h_free : classAut stdRatPoints (levelOf (n := n) w ⊥) g = ⊥) :
    Nat.card (classAut stdRatPoints K g) ∣ Nat.card (∀ i : I, GL n (ResField (w i))) := by
  let conj : Gf E n →* Gf E n := (MulAut.conj g⁻¹).toMonoidHom
  have h_le : classAut stdRatPoints K g ≤ (stdLevel E n).comap conj :=
    inf_le_right.trans (comap_mono hK)
  let red : classAut stdRatPoints K g →* ∀ i : I, GL n (ResField (w i)) :=
    (stdLevel.reduceFamily w).comp ((conj.subgroupComap (stdLevel E n)).comp (inclusion h_le))
  have h_inj : Injective red := (injective_iff_map_eq_one red).2 fun ⟨γ, hγ_rat, hγ_K⟩ h_red ↦ by
    have h_mem : γ ∈ classAut stdRatPoints (levelOf (n := n) w ⊥) g :=
      ⟨hγ_rat, mem_levelOf.2 ⟨hK hγ_K, h_red⟩⟩
    exact Subtype.ext (by simpa [h_free] using h_mem)
  exact card_dvd_of_injective red h_inj

/-- A subgroup of the level trivial at the divisors of a generator above one
split prime has trivial stabilisers when the squared rank bound holds. -/
lemma classAut_eq_bot_of_le_levelOf_abovePrimeDividing
    {P : CyclotomicTower.Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    [Nontrivial (NumberField.InfinitePlace (P.E s))]
    {a : NumberField.RingOfIntegers (P.E s)} {p c : ℕ} [Fact p.Prime]
    (h_split : p ≡ 1 [MOD P.q₁ s * P.d])
    (h_norm : a * star a = p * c ∧ p.Coprime c)
    (h_size : (2 * Fintype.card n) ^ 2 < p)
    {K : Subgroup (Gf (P.E s) n)}
    (hK : K ≤ levelOf (n := n) (Subtype.val : FinPlace.AbovePrimeDividing a p → FinPlace (P.E s)) ⊥)
    (g : Gf (P.E s) n) : classAut stdRatPoints K g = ⊥ := by
  exact classAut_eq_bot_of_sq_lt_common_residueCard Subtype.val_injective
    (CyclotomicTower.Parameters.card_abovePrimeDividing h_split h_norm)
    (fun w ↦ CyclotomicTower.Parameters.q_eq_of_modEq_one h_split w.property.2) h_size hK g

/-- Trivial reduction at the places above both primes implies trivial reduction
at the places above a specified prime, where the rank bound gives trivial stabilisers. -/
lemma classAut_eq_bot_of_le_levelOf_twoPrimeDivisors
    {P : CyclotomicTower.Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    [Nontrivial (NumberField.InfinitePlace (P.E s))]
    {a : NumberField.RingOfIntegers (P.E s)} (p : Fin 2 → ℕ) (i : Fin 2)
    [Fact (p i).Prime] {c : ℕ} (h_split : p i ≡ 1 [MOD P.q₁ s * P.d])
    (h_norm : a * star a = p i * c ∧ (p i).Coprime c)
    (h_size : (2 * Fintype.card n) ^ 2 < p i)
    {K : Subgroup (Gf (P.E s) n)}
    (hK : K ≤ levelOf (n := n) (FinPlace.ofAbovePrimeDividing a p) ⊥)
    (g : Gf (P.E s) n) : classAut stdRatPoints K g = ⊥ := by
  have h_restrict : levelOf (n := n) (FinPlace.ofAbovePrimeDividing a p) ⊥ ≤
      levelOf (n := n)
        (Subtype.val : FinPlace.AbovePrimeDividing a (p i) → FinPlace (P.E s)) ⊥ := by
    intro k hk
    obtain ⟨h_int, h_red⟩ := mem_levelOf.1 hk
    exact mem_levelOf.2 ⟨h_int, mem_bot.2 (funext fun w ↦ congrFun (mem_bot.1 h_red) ⟨i, w⟩)⟩
  exact classAut_eq_bot_of_le_levelOf_abovePrimeDividing h_split h_norm h_size (hK.trans h_restrict) g

/-- `Nat.card (classAut stdRatPoints K g) ∣ residueLinearGroupOrder w r` when
`w` is the chosen-place family above two primes, the squared rank bound holds
at a split prime in the family, and `r` is at least the ambient rank. -/
lemma card_classAut_dvd_residueLinearGroupOrder_of_twoPrimeDivisors
    {P : CyclotomicTower.Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    [Nontrivial (NumberField.InfinitePlace (P.E s))]
    {a : NumberField.RingOfIntegers (P.E s)} (p : Fin 2 → ℕ) (i : Fin 2)
    [∀ j, Fact (p j).Prime] {c r : ℕ} (h_split : p i ≡ 1 [MOD P.q₁ s * P.d])
    (h_norm : a * star a = p i * c ∧ (p i).Coprime c)
    (h_size : (2 * Fintype.card n) ^ 2 < p i) (h_rank : Fintype.card n ≤ r)
    {K : Subgroup (Gf (P.E s) n)} (hK : K ≤ stdLevel (P.E s) n) (g : Gf (P.E s) n) :
    Nat.card (classAut stdRatPoints K g) ∣
      NumberFields.residueLinearGroupOrder (FinPlace.ofAbovePrimeDividing a p) r := by
  have h_free := classAut_eq_bot_of_le_levelOf_twoPrimeDivisors p i h_split h_norm h_size le_rfl g
  exact (card_classAut_dvd_card_reduceFamily_of_free (FinPlace.ofAbovePrimeDividing a p) hK g
    h_free).trans (NumberFields.card_GL_dvd_residueLinearGroupOrder _ h_rank)

end AutomorphicForm

/-! ## Standard data -/

namespace New.Data

open Parameters Real Finset Subgroup Fintype Function Embedding

variable {P : Parameters} {D : Data P} (i : Fin 2) {w : FinPlace D.E} {n : Type} [Fintype n]
  [DecidableEq n]

/-- The elements of the finite adelic unitary group on the index set `n` that are integral and
reduce to `1` at every chosen place, that is, at every prime divisor of `D.piM`. -/
abbrev chosenLevel : Subgroup (Gf D.E n) := levelOf (n := n) (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) ⊥

variable {K : Subgroup (Gf D.E n)}

/-- If n has at most `2 * D.n D.m` elements, every subgroup K of `New.Data.chosenLevel` is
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
stabiliser of gK in the rational unitary group has order dividing `New.Data.chosenGroupOrder`.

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

end New.Data

end
