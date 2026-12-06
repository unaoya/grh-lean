module

public import MainProof.Data.Defs
public import NumberTheory.CyclotomicTower.Setting.Parameters.FieldsAndPlaces

/-!
# The order on the infinite places of admissible data

The cyclotomic residue label gives a linear order on `D.Φ`.
-/

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P)

/-- The order compares the representatives `(P.placeMulEquiv D.towerExp τ).val.val`
of the cyclotomic residue labels of the infinite places. -/
@[instance_reducible]
noncomputable def cyclotomicPlaceOrder : LinearOrder D.Φ :=
  let e := P.placeMulEquiv D.towerExp
  LinearOrder.lift' (fun τ : D.Φ ↦ (e τ).val.val)
    ((ZMod.val_injective _).comp (Units.val_injective.comp e.injective))

end AdmissibleData
