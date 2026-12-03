module

public import KeyTheorems.GoodTwists.LiftRepresentations.AttachedRepresentations
public import New.LowerBound.RegularFamily.SelmerHypothesesData

/-! # Orders and cardinalities at the two admissible level primes -/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

namespace New.Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer
open GoodTwists.Selmer

open Matrix Finset Topology NeZero Data FinPlace

attribute [local instance low] Fintype.ofFinite

variable {P : Parameters} (D : Data P) (p : ℕ) [ThePrime p]
  {n : Type} [Fintype n] [DecidableEq n] {O : CoeffRing p}

/-- For `1 ≤ d ≤ D.r * D.t` and each of the two primes `p_i = D.levelPrime i`, the number
`p_i ^ d - 1` divides `D.chosenGroupOrder`. That number is the product, over the chosen places above
`p₀` and `p₁`, of the orders of `GL (D.r * D.t)` over the residue fields. -/
lemma levelPrime_pow_sub_one_dvd_chosenGroupOrder {i : Fin 2} {d : ℕ}
    (hd : d ∈ Set.Icc 1 (D.r * D.t)) : D.levelPrime i ^ d - 1 ∣ D.chosenGroupOrder := by
  -- It is the first factor of the order of `GL_d` over the residue field (with `p_i` elements)
  -- of a place `w` above `p_i`, and `chosenGroupOrder` is a multiple of the product of these
  -- orders.
  let w : D.ChosenPlace i := D.chosenEquiv i 1
  have h_above : ↑(D.levelPrime i) ∈ w.val.asIdeal := w.2.2
  calc
    D.levelPrime i ^ d - 1 ∣ Nat.card (GL (Fin d) (ResField w.1)) := by
      grw [card_GL_field, ← dvd_prod_of_mem _ (mem_univ ⟨0, hd.1⟩), Fintype.card_eq_nat_card,
        card_ResField, D.q_eq_levelPrime h_above, pow_zero]
    _ ∣ Nat.card (∀ x, GL (Fin d) (ResField (D.chosenPlace x))) := by
      grw [Nat.card_pi, ← dvd_prod_of_mem _ (mem_univ ⟨i, w⟩), chosenPlace]
    _ ∣ D.chosenGroupOrder := D.card_GL_dvd_chosenGroupOrder (by simpa using hd.2)

/-- For each of the two primes `p_i = D.levelPrime i` and each `d` with `1 ≤ d ≤ D.r * D.t`, the
`p`-adic valuation of `p_i ^ d - 1` is at most that of `D.chosenGroupOrder`. -/
lemma ellVal_levelPrime_pow_sub_one_le (i : Fin 2) {d : ℕ} (hd : d ∈ Set.Icc 1 (D.r * D.t)) :
    ellVal (D.levelPrime i ^ d - 1 : PadicAlgCl p) ≤ padicValNat p D.chosenGroupOrder := by
  simpa [pos, ellVal_natCast, ne] using
    dvd_iff_ellVal_le.1 (levelPrime_pow_sub_one_dvd_chosenGroupOrder D hd).natCast

/-- Every finite set `T` of finite places of `E = D.E` inside `placesAboveM D` (the places above the
primes `p₀`, `p₁` of `D`) has at most `4 * D.f` elements, where `D.f` is the number of infinite
places of `E`. -/
lemma card_le_of_subset_placesAboveM {T : Finset (FinPlace D.E)} (hT : ↑T ⊆ placesAboveM D) :
    #T ≤ 4 * D.f := by
  -- A place above `p_i` is chosen or the conjugate of a chosen one, and `f` places above each
  -- `p_i` are chosen. The `Fin 2` part of `x` says whether to conjugate.
  let place (x : Fin 2 × Sigma D.ChosenPlace) : FinPlace D.E := star^[x.1] x.2.snd.val
  have surj : Set.SurjOn place (SetLike.coe univ) T := fun v hv ↦ by
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, (D.levelPrime i : NumberField.RingOfIntegers D.E) ∈ v.asIdeal :=
      hT hv
    by_cases hG : D.IsChosen v
    · exact ⟨⟨0, i, v, hG, hi⟩, by simp [place]⟩
    · exact ⟨⟨1, i, star v, (D.isChosen_star_iff hi).2 hG, by simpa⟩, by simp [place]⟩
  have card_chosen (i : Fin 2) : Fintype.card (D.ChosenPlace i) = D.f := by
    simpa using D.card_chosenPlace i
  have h_le : #T ≤ #(univ : Finset (Fin 2 × Sigma D.ChosenPlace)) :=
    card_le_card_of_surjOn place surj
  simpa [card_chosen, ← mul_assoc, ← two_mul] using h_le

/-- The first level-prime index whose level prime differs from `p`. -/
def offPrimeLevelIndex {P : Parameters} (D : Data P) (p : ℕ) : Fin 2 :=
  if D.levelPrime 0 = p then 1 else 0

/-- The chosen place with label `1` above the other level prime. -/
noncomputable def offPrimeChosenPlace {P : Parameters} (D : Data P) (p : ℕ) : FinPlace D.E :=
  (D.chosenEquiv (offPrimeLevelIndex D p) 1).val

/-- The chosen place is away from `p` and has the norm of its level prime. -/
lemma offPrimeChosenPlace_spec {P : Parameters} (D : Data P) (p : ℕ) [ThePrime p] :
    D.IsChosen (offPrimeChosenPlace D p) ∧
      offPrimeChosenPlace D p ∈ placesAboveM D \ placesDividing D.E p ∧
      (offPrimeChosenPlace D p).q = D.levelPrime (offPrimeLevelIndex D p) := by
  let i := offPrimeLevelIndex D p
  let w := D.chosenEquiv i 1
  have hi : D.levelPrime i ≠ p := by
    dsimp [i, offPrimeLevelIndex]
    split_ifs with h
    · intro h_one
      have h_index : (1 : Fin 2) = 0 := D.levelPrime_injective (h_one.trans h.symm)
      exact (by decide : (1 : Fin 2) ≠ 0) h_index
    · exact h
  have h_off : w.val ∉ placesDividing D.E p :=
    fun hℓ ↦ hi ((charP_quotient w.val w.prop.2).eq _ (charP_quotient w.val hℓ))
  exact ⟨w.prop.1, ⟨⟨i, w.prop.2⟩, h_off⟩, D.q_eq_levelPrime w.prop.2⟩

end New.Selmer
