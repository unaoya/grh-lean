module

public import GaloisRepresentations.PadicHodge.HeckeAvatars.TameTwists
public import KeyTheorems.GoodTwists.LiftRepresentations.SelmerHypotheses

/-!
# Field and rank conditions for the regular family

The embedding of a tower stage factors through a cyclotomic field. The level and
label lemmas use the factors of the principal level and the ranks of the descent pair.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

namespace GoodTwists.Selmer
end GoodTwists.Selmer

@[expose] public section


open Rows

open GoodTwists FiniteGL

namespace CyclotomicTower.Parameters

open Selmer

/-- At each stage of the tower, use the given embedding into the cyclotomic
field of conductor `P.q₁ s * P.d` and its inclusion in `Ω`. -/
noncomputable instance instCMFieldWithRoot5040 (P : Parameters) (s : ℕ) :
    CMFieldWithRoot5040 (P.E s) :=
  {((cycloField (P.q₁ s * P.d)).val.comp P.toCycloField).toAlgebra with}

/-- The chosen embedding of a tower stage has image in its cyclotomic field.
This replaces `AdmissibleData.algebraMap_mem_cycloField` at the standard tower stage. -/
lemma algebraMap_mem_cycloField (P : Parameters) {s : ℕ} (x : P.E s) :
    algebraMap (P.E s) Ω x ∈ cycloField (P.q₁ s * P.d) :=
  Subtype.prop (P.toCycloField x)

end CyclotomicTower.Parameters

namespace GoodTwists.Selmer

open Fintype Polynomial

/-- The target dimension is the sum of the source dimension and the string length,
so it is bounded by the sum of their bounds. This is the dimension estimate in
`GoodTwists.Selmer.IsLiftSetting.card_le` before substituting the standard ranks. -/
lemma IsLiftSetting.card_target_le_add_rank_bounds
    {E : Type} [Field E] [CMType E] [WeilData E] [EmbeddedNumberField E]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {levelPrime : Fin 2 → ℕ} {chosenPlaces : Set (FinPlace E)}
    {tamePart ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    {liftCount maxRank maxString : ℕ} {O : DescentPair E r n}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]}
    {L : LevelPlaces E}
    (h : IsLiftSetting levelPrime chosenPlaces tamePart liftCount maxRank maxString O c L ψ) :
    card n ≤ maxRank + maxString := by
  calc
    card n = card r + O.rankDiff := by
      rw [DescentPair.rankDiff, add_comm, Nat.sub_add_cancel O.rank_lt.le]
    _ ≤ maxRank + maxString := Nat.add_le_add h.rank_le.1 h.rank_le.2

end GoodTwists.Selmer
