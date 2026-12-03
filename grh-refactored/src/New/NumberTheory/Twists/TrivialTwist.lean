module

public import New.NumberTheory.Twists.TameCharacters

/-!
# The trivial character, twist and support

The trivial twist has trivial character and empty modulus, and is the twist underlying the
trivial `m`-fold twist.
-/

open New Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

namespace New.Data

variable {P : Parameters} {D : Data P}

/-- The trivial twist has the trivial character of `U(1)(𝔸)`. -/
lemma Twist.toAutChar_one : (1 : D.Twist).toAutChar = 1 :=
  rfl

/-- The modulus `Q` of the trivial twist, its finite set of finite places, is empty. -/
lemma Twist.Q_one : (1 : D.Twist).Q = ∅ :=
  rfl

/-- The twist underlying the trivial `m`-fold twist is the trivial twist. -/
lemma MFoldTwist.toTwist_one : (1 : D.MFoldTwist).toTwist = 1 :=
  rfl

/-- Let `D` be admissible data, with CM field `E = D.E` and number of lifts `m = D.m`. The trivial
twist has the trivial character, underlies the trivial `m`-fold twist, and has empty modulus. -/
lemma toAutChar_one_and_toTwist_one_and_Q_one :
    ((1 : D.Twist).toAutChar = 1 ∧ (1 : D.MFoldTwist).toTwist = 1) ∧
      (1 : D.Twist).Q = ∅ :=
  ⟨⟨Twist.toAutChar_one, MFoldTwist.toTwist_one⟩, Twist.Q_one⟩

end New.Data
