module

public import NumberTheory.NumberFields.ClassField.Places.DecompositionCompletion
public import NumberTheory.NumberFields.General.Algebra.FittingIdealsAndLengths

/-!
# Local Selmer relations

Extend the linear relations of cocycle modules on decomposition groups to the global Galois group.
A global function obeys these extended relations exactly when its restrictions obey the local ones.

## Relation to the literature

Source: undetermined.
-/

open NumberFields

@[expose] public section



namespace GoodTwists.Selmer

variable {E O n : Type*} [Field E] [EmbeddedNumberField E] [CommRing O]
  [Fintype n] [DecidableEq n]

/-- Extend the relations of each `Z w` by zero from its decomposition group, and take their union. -/
def localCocycleRelations {S : Set (FinPlace E)}
    (Z : ∀ w : S, Submodule O (decompGroup Gal(Ω/E) (placeOver w.1) → n → O)) :
    Set (Gal(Ω/E) →₀ Matrix n n O) :=
  ⋃ w : S, Finsupp.mapDomain Subtype.val '' relationsOn (Z w)

/-- Obeying the extended relations is equivalent to obeying the original relations on each
decomposition group after restriction. -/
lemma obeying_localCocycleRelations {S : Set (FinPlace E)}
    (Z : ∀ w : S, Submodule O (decompGroup Gal(Ω/E) (placeOver w.1) → n → O))
    (B : Type*) [AddCommGroup B] [Module O B] :
    obeying (localCocycleRelations Z) B =
      ⨅ w : S, (obeying (relationsOn (Z w)) B).comap
        (LinearMap.funLeft O (n → B) (↑)) := by
  ext c
  simp [localCocycleRelations, obeying, forall_comm (α := _ →₀ _), LinearMap.funLeft, Function.comp_def]

end GoodTwists.Selmer
