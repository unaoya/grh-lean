module

public import AutomorphicTheory.ThetaLift.DescentPair.LevelResidues

/-!
# Residue rings at the chosen levels

Locality of the reduction map and the cardinality ratios for fixed chosen places.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm NumberFields UnitaryGroups

@[expose] public section

noncomputable section

namespace AutomorphicForm.LevelPlaces

open Ideal Quotient

/-- Reduction from the residue modulus with chosen exponent `b > 0` to exponent
`1` is local because the moduli have the same prime factors. -/
lemma isLocalHom_factor_levelModulus_one {E : Type} [Field E] [CMType E]
    (S : LevelPlaces E) (b : ℕ) [NeZero b]
    (h : (S.levelModulus b).ideal ≤ (S.levelModulus 1).ideal) :
    IsLocalHom (Ideal.Quotient.factor h) where
  map_nonunit := Quot.ind fun _ hu ↦
    ((isUnit_mk_pow_iff_isUnit_mk _ (NeZero.ne b)).2 hu).map
      (factor (by simp [levelModulus, mul_pow, mul_mono, pow_le_self NeZero.out]))

end AutomorphicForm.LevelPlaces

namespace AutomorphicForm.LevelPlaces

open Finset

/-- The residue ring of the level has cardinality given by the chosen and twisting prime norms. -/
lemma card_levelModulus_ofFamilyAndFinset {E I : Type} [Field E] [CMType E] [Fintype I]
    (w : I → FinPlace E) (Q : Finset (FinPlace E))
    (h : IsConjApart (Sum.elim w (Subtype.val : ↥Q → FinPlace E))) (e : ℕ) :
    Fintype.card ((ofFamilyAndFinset w Q h).levelModulus e).ResidueRing =
      (∏ i, (w i).q) ^ e * ∏ v ∈ Q, v.q := by
  rw [card_levelModulus_residueRing]
  exact congrArg ((∏ i, (w i).q) ^ e * ·) (prod_coe_sort Q FinPlace.q)

end AutomorphicForm.LevelPlaces

open Fintype Finset in
/-- The common twisting factor cancels in the ratio of residue-ring orders for
two depths at the chosen places. -/
private lemma AutomorphicForm.LevelPlaces.card_levelModulus_div_eq_chosenNorm_ofFamilyAndFinset
    {E I : Type} [Field E] [CMType E] [Fintype I]
    (w : I → FinPlace E) (Q : Finset (FinPlace E))
    (h : IsConjApart (Sum.elim w (Subtype.val : ↥Q → FinPlace E))) (a b : ℕ) :
    let S := LevelPlaces.ofFamilyAndFinset w Q h
    (card (S.levelModulus a).ResidueRing : ℂ) / card (S.levelModulus b).ResidueRing =
      ((∏ i, (w i).q : ℕ) : ℂ) ^ a / ((∏ i, (w i).q : ℕ) : ℂ) ^ b := by
  dsimp only
  simp [card_levelModulus_ofFamilyAndFinset, mul_div_mul_right, prod_eq_zero_iff]

/-- Keeping the chosen places fixed makes the ratio of residue orders independent of the twist. -/
lemma AutomorphicForm.LevelPlaces.card_levelModulus_div_eq_of_same_chosen_places
    {E I : Type} [Field E] [CMType E] [Fintype I]
    (w : I → FinPlace E) {Q Q' : Finset (FinPlace E)}
    (h : IsConjApart (Sum.elim w (Subtype.val : ↥Q → FinPlace E)))
    (h' : IsConjApart (Sum.elim w (Subtype.val : ↥Q' → FinPlace E)))
    (a b : ℕ) :
    let S := LevelPlaces.ofFamilyAndFinset w Q h
    let S' := LevelPlaces.ofFamilyAndFinset w Q' h'
    (Fintype.card (S.levelModulus a).ResidueRing : ℂ) / Fintype.card (S.levelModulus b).ResidueRing =
      (Fintype.card (S'.levelModulus a).ResidueRing : ℂ) / Fintype.card (S'.levelModulus b).ResidueRing := by
  exact (LevelPlaces.card_levelModulus_div_eq_chosenNorm_ofFamilyAndFinset w Q h a b).trans
    (LevelPlaces.card_levelModulus_div_eq_chosenNorm_ofFamilyAndFinset w Q' h' a b).symm

end
