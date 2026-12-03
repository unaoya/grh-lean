module

public import Representations.UnitaryGroups.Adelic.Unitary.Defs
public import NumberTheory.NumberFields.Adelic.Hecke.Basic

/-!
# Spherical vectors at finite places

The level submodule fixed by the standard maximal compact subgroup at a specified finite
place.
-/

open Analysis MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

namespace UnitaryGroups

open NumberField Gf

variable {n A W E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E] [IsCMField E]
  [CommRing A] [AddCommGroup W] [Module A W] (π : Representation A (Gf E n) W)

/-- For a representation π of G_f, the vectors spherical at w: those fixed by all elements of K₀
whose components away from w and w̄ are 1. -/
noncomputable abbrev sphericalAt (w : FinPlace E) : Submodule A W := levelSpace π (maxCompactAt n w)

end UnitaryGroups

end
