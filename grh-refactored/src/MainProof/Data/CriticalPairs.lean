module

public import NumberTheory.ClassField.NumberTheory.Twists.RankOneIndex
public import AutomorphicTheory.ThetaLift.Chains.LiftCharacterQuotientPairs
public import NumberTheory.ClassField.NumberTheory.Twists.CriticalPairs
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import MainProof.Data.LevelMChosenPlaces
public import MainProof.Data.Sizes.LiftIndices

/-!
# Critical pairs and their lift ranks

A pair `(ν, z)` indexes a Hecke L-value at `z`. Its character has weight `-c` with
`z ≤ c τ ≤ 4 b` and is tamely ramified only at the chosen places. The row at `τ` has length
`c τ - z`. The lift rank condition is `card n = 2 * z` with `2 ≤ z`.

## Main definitions and results

* `AdmissibleData.CriticalPair`: the pairs with the chosen places and bounds of `D`.
* `AdmissibleData.CriticalPair.IsMainPair`: the conditions on a pair belonging to one step of the lift.
* `AdmissibleData.quotientPair`, `AdmissibleData.CriticalPair.lowerPoint`: the pair for a quotient of two
  lift characters and the pair at a lower point of the same character.

## Relation to the literature

See `ThetaLift.PairLifts.CriticalCharacterPairLift` for the theta lifts of the characters of pairs.
-/

open Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

namespace AdmissibleData.CriticalPair
end AdmissibleData.CriticalPair

@[expose] public section

open Selmer

namespace AdmissibleData

open Set NumberField Finset Fintype AutChar

variable {P : Parameters}

/-- The critical pairs for the chosen places, point bound and weight bound of `D`. -/
abbrev CriticalPair (D : AdmissibleData P) :=
  ClassField.CriticalPair D.E {w | D.IsChosen w} D.t (4 * D.b)

/-- The critical pairs of `D` are finite because the set of chosen places is finite. -/
instance finite_criticalPair {D : AdmissibleData P} : Finite D.CriticalPair :=
  ClassField.finite_criticalPair D.finite_isChosen

namespace CriticalPair

variable {D : AdmissibleData P} (p : D.CriticalPair)

/-- The pair satisfies the weight and residue character conditions for lift `j` of `D`. -/
abbrev IsMainPair (j : ℕ) : Prop :=
  ClassField.CriticalPair.IsMainPair p j D.m D.r D.chiMLocal (D.liftWeight j)

/-- The pair with the same character and the new point clamped to `[1, p.z]`. -/
noncomputable abbrev lowerPoint (z : ℕ) : D.CriticalPair := ClassField.CriticalPair.lowerPoint p z

end CriticalPair

variable {D : AdmissibleData P}

variable (D) in
/-- The pair of the character `ν = (υ ^ (-Δ) χ) ^ n` and the integer `t`. Here
`υ = WeilData.upsilonU1` is the splitting character on the norm-one ideles, `Δ = D.gap`, and
`χ = D.chiM` has weight `0` and tame part `D.chiMLocal`, so `ν` has weight `-n Δ` and tame part
`D.chiMLocal ^ n`. As `D.untwistedLiftChar j = D.chiZero * (υ ^ (-Δ) χ) ^ j`, one has
`ν = D.untwistedLiftChar (i + n) / D.untwistedLiftChar i` for every `i`. -/
noncomputable def quotientPair (n : D.LiftIndex) : D.CriticalPair :=
  ThetaLift.liftCharacterQuotientPair D.chiM D.chiMLocal D.chiM_hasWeight
    (fun _ hw ↦ FinPlace.residueCharOnDivisors_eq_one_of_not_divides hw)
    D.t D.gap n.val D.nat_le_of_hasLogBound
    ((D.nat_le_of_hasLogBound : D.t ≤ D.gap).trans (Nat.le_mul_of_pos_left _ n.2.1))
    (by
      grw [(Set.mem_Icc.1 n.2).2]
      exact D.le_of_hasLogBound)

end AdmissibleData
