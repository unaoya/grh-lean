module

public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists

/-!
# The trivial character, twist and support

The trivial twist has trivial character and empty modulus, and is the twist underlying the
trivial `m`-fold twist.
-/

open NumberFields

@[expose] public section


namespace ClassField

/-- The trivial twist satisfies `toAutChar 1 = 1`, `toTwist 1 = 1` on the trivial
`m`-fold twist, and `Q = ∅`. -/
lemma toAutChar_one_and_toTwist_one_and_Q_one {E : Type} [Field E] [CMType E]
    {levelModulus m : ℕ} :
    ((1 : Twist E levelModulus).toAutChar = 1 ∧
      (1 : MFoldTwist E levelModulus m).toTwist = 1) ∧
      (1 : Twist E levelModulus).Q = ∅ :=
  ⟨⟨Twist.toAutChar_one, MFoldTwist.toTwist_one⟩, Twist.Q_one⟩

end ClassField
