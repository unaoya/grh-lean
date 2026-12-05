module

public import New.NumberTheory.Twists.TameCharacters

/-!
# The trivial character, twist and support

The trivial twist has trivial character and empty modulus, and is the twist underlying the
trivial `m`-fold twist.
-/

open NumberFields

@[expose] public section

namespace ClassField

/-- At a fixed field and level modulus, the trivial twist has automorphic character `1` and
empty conductor; it is also the underlying twist of the trivial `m`-fold twist.
The former `New.Data.toAutChar_one_and_toTwist_one_and_Q_one` used the level and number of lifts
of the standard data. -/
lemma toAutChar_one_and_toTwist_one_and_Q_one {E : Type} [Field E] [CMType E]
    {levelModulus m : ℕ} :
    ((1 : Twist E levelModulus).toAutChar = 1 ∧
      (1 : MFoldTwist E levelModulus m).toTwist = 1) ∧
      (1 : Twist E levelModulus).Q = ∅ :=
  ⟨⟨Twist.toAutChar_one, MFoldTwist.toTwist_one⟩, Twist.Q_one⟩

end ClassField
