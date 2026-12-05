module

public import AutomorphicTheory.ThetaLift.Chains.LiftCharacterQuotientPairs
public import NumberTheory.ClassField.NumberTheory.Twists.CriticalPairs
public import New.NumberTheory.Twists.TameCharacters
public import New.NumberTheory.Levels.LevelM.ChosenPlaces
public import New.Setting.Sizes.LiftIndices

/-!
# Critical pairs and their lift ranks

A pair `(ν, z)` indexes a Hecke L-value at `z`. Its character has weight `-c` with
`z ≤ c τ ≤ 4 b` and is tamely ramified only at the chosen places. The row at `τ` has length
`c τ - z`. The lift rank condition is `card n = 2 * z` with `2 ≤ z`.

## Main definitions and results

* `New.Data.CriticalPair`, `New.Data.finite_criticalPair`: the finite set of pairs.
* `New.Data.CriticalPair.HasEmptyRow`, `New.Data.CriticalPair.IsMainPair`: the empty row and
  the conditions on a pair belonging to one step of the lift.
* `New.Data.quotientPair`, `New.Data.CriticalPair.lowerPoint`: the pair for a quotient of two
  lift characters and the pair at a lower point of the same character.

## Relation to the literature

See `New.ThetaLift.PairLifts.CriticalCharacterPairLift` for the theta lifts of the characters of pairs.
-/

open New Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

namespace New.Data.CriticalPair
end New.Data.CriticalPair

@[expose] public section

namespace New.Data

open Set NumberField Finset Fintype AutChar

variable {P : Parameters}

/-- The critical pairs for the chosen places, point bound and weight bound of `D`. -/
abbrev CriticalPair (D : Data P) :=
  ClassField.CriticalPair D.E {w | D.IsChosen w} D.t (4 * D.b)

/-- The critical pairs of `D` are finite because the set of chosen places is finite. -/
instance finite_criticalPair {D : Data P} : Finite D.CriticalPair :=
  ClassField.finite_criticalPair D.finite_isChosen

/-- The four blocks of the rank-one lift index. -/
abbrev RankOneIndex := ClassField.RankOneIndex

namespace CriticalPair

variable {D : Data P} (p : D.CriticalPair)

/-- The index set of the lift has `2 z` elements and `z ≥ 2`. -/
abbrev HasLiftRank (n : Type) [Fintype n] := ClassField.CriticalPair.HasLiftRank p n

/-- The pair has empty rows and the matching lift rank. -/
abbrev HasEmptyRow (n : Type) [Fintype n] := ClassField.CriticalPair.HasEmptyRow p n

/-- The sum of the row lengths. -/
@[simp] noncomputable abbrev rowLengthSum : ℕ := ClassField.CriticalPair.rowLengthSum p

/-- The pair is ramified exactly at the chosen places. -/
abbrev IsRamified : Prop := ClassField.CriticalPair.IsRamified p

/-- The pair satisfies the weight and residue character conditions for lift `j` of `D`. -/
abbrev IsMainPair (j : ℕ) : Prop :=
  ClassField.CriticalPair.IsMainPair p j D.m D.r D.chiMLocal (D.liftWeight j)

/-- The pair with the same character and the new point clamped to `[1, p.z]`. -/
noncomputable abbrev lowerPoint (z : ℕ) : D.CriticalPair := ClassField.CriticalPair.lowerPoint p z

end CriticalPair

variable {D : Data P}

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

end New.Data
