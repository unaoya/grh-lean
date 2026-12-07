module

public import KeyTheorems.ChainVolume.ComparisonOperators.GluingData
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.ChosenResidueGroupOrders

/-!
# Common residue cardinality at the comparison level

The comparison construction and the normalized volume bound use the chosen
places above one level prime as a subfamily of the same residue cardinality.
-/

open AutomorphicForm CyclotomicTower NumberFields

@[expose] public section

namespace AdmissibleData

variable {P : Parameters} {D : AdmissibleData P}

/-- The chosen places above a level prime `D.levelPrime i` have that common residue
cardinality, and there is one for each infinite place. -/
lemma chosenPlaces_isCommonResidueCardSubfamily (i : Fin 2) :
    IsCommonResidueCardSubfamily (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
      (fun w : D.ChosenPlace i ↦ ⟨i, w⟩) (D.levelPrime i) :=
  ⟨Subtype.val_injective, D.card_chosenPlace i, fun w ↦ D.q_eq_levelPrime w.property.right⟩

end AdmissibleData
