module

public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders

/-! # The chosen level and its stabilisers -/

open NumberFields UnitaryGroups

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

end
