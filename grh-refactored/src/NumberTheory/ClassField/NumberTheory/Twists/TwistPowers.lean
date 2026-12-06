module

public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists

/-!
# Powers of multiple twists

Admissible powers preserve the support. Every such power of the trivial
multiple twist is trivial.
-/

open NumberFields

@[expose] public section


namespace ClassField.MFoldTwist

/-- Every admissible power of the trivial multiple twist is the trivial twist. -/
lemma one_powTwist {E : Type} [Field E] [CMType E] {level m : ℕ}
    (j : Set.Icc 1 m) : (1 : MFoldTwist E level m).powTwist j = 1 := by
  apply Twist.toTameChar_injective
  exact TameChar.one_pow j.val

/-- The selected power of a multi-fold twist has the same finite support. -/
lemma powTwist_support_eq {E : Type} [Field E] [CMType E] {level m : ℕ}
    (w : MFoldTwist E level m) (j : ↥(Set.Icc 1 m)) : (w.powTwist j).Q = w.Q := rfl

end ClassField.MFoldTwist
