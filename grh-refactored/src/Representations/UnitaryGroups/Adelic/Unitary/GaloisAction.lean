module

public import Representations.UnitaryGroups.Adelic.Unitary.Defs
public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleCompletions
public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleTopology
public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleMaps

/-! # Galois action on the finite adelic unitary group -/

open Analysis MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

namespace UnitaryGroups

open NumberField

variable {E E' : Type*} [Field E] [NumberField E] [Field E'] [NumberField E']
  [IsCMField E'] [Algebra E E'] {n : Type*} [Fintype n] [DecidableEq n] (σ : Gal(E'/E))

/-- The action of σ in Gal(E'/E) on the finite adelic unitary group over E', entry by entry. -/
noncomputable abbrev galoisGf : Gf E' n →* Gf E' n := U.mapEnd (adeleMap_star σ)

end UnitaryGroups
