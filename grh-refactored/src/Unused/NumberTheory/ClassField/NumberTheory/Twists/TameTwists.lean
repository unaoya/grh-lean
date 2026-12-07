module

public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import NumberTheory.ClassField.HeckeCharacter.Basic

section TameTwists

open NumberFields NumberField

@[expose] public section

noncomputable section

namespace ClassField

namespace TameChar

variable {E : Type} [Field E] [CMType E] {levelModulus : ℕ}

end TameChar

namespace Twist

variable {E : Type} [Field E] [CMType E] {levelModulus : ℕ}

end Twist

namespace MFoldTwist

variable {E : Type} [Field E] [CMType E] {levelModulus m : ℕ}

/-- The m-fold twist has weight zero. -/
lemma hasWeight (ϑ : MFoldTwist E levelModulus m) : ϑ.toAutChar.HasWeight 0 ϑ.tamePart :=
  ϑ.toTwist.hasWeight

end MFoldTwist

end ClassField

end
end

end TameTwists
