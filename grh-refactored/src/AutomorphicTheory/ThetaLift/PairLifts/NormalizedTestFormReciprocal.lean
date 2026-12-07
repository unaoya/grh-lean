module

public import AutomorphicTheory.ThetaLift.DescentPair.TestFormReciprocal
public import AutomorphicTheory.ThetaLift.PairLifts.CharacterLiftNorm

/-! # Normalized reciprocals for critical pair lifts -/

open AutomorphicForm ClassField CyclotomicTower Fintype NumberFields UnitaryGroups

@[expose] public section

namespace ClassField.CriticalPair

/-- At common chosen places, multiply the reciprocal of the squared norm of the normalized lift
of `p` by the twist norm power, the untwisted integral algebraic part of `q`, and `c * star c`. -/
protected noncomputable def normalizedTestFormReciprocal
    {P : Parameters} {s levelModulus pointUpper : ℕ} {weightUpper : ℝ}
    {n I : Type} [Fintype n] [DecidableEq n] [Fintype I]
    {allowed : Set (FinPlace (P.E s))} (p : CriticalPair (P.E s) allowed pointUpper weightUpper)
    {q : CriticalPair (P.E s) allowed pointUpper weightUpper}
    (hp : p.HasLiftRank n) (hq : q.HasLiftRank n) (chosen : I → FinPlace (P.E s))
    (h_apart : ∀ ϑ : TameChar (P.E s) levelModulus,
      IsConjApart (Sum.elim chosen (Subtype.val : ↥ϑ.Q → FinPlace (P.E s))))
    (h_chosen : Set.range chosen = allowed) (generator : ℂ) (M f order : ℕ) (c : ℂ)
    (ϑ : TameChar (P.E s) levelModulus) : ℂ :=
  let unramified (pair : CriticalPair (P.E s) allowed pointUpper weightUpper)
      (ψ : TameChar (P.E s) levelModulus) (w : FinPlace (P.E s))
      (hw : w ∉ Set.range chosen ∪ ↑ψ.Q) : pair.tamePart w * ψ.tamePart w = 1 := by
    rw [pair.tamePart_eq_one w (fun h ↦ hw (Or.inl (h_chosen.symm.subset h))),
      ψ.tamePart_eq_one w (fun h ↦ hw (Or.inr h)), mul_one]
  let X := p.lValueDataAtChosenPlaces hp chosen h_apart (unramified p) ϑ
  let Y := q.lValueDataAtChosenPlaces hq chosen h_apart (unramified q) TameChar.one
  ThetaLift.testFormReciprocal (ϑ.normQ ^ (card n - 1))
    (q.integralAlgebraicPartAtLevel hq .one Y.toLevelPlaces Y.unramified generator M f order) c
    (p.normalizedPairLiftAtLevel hp ϑ X.toLevelPlaces X.unramified generator)

end ClassField.CriticalPair

end
