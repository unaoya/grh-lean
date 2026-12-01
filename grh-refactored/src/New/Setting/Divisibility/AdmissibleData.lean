module

public import New.Setting.AdmissibleDataCore
public import New.Setting.CMConstants.VacuumCMConstants
public import Lib.CM.FiniteLattices
public import Lib.Weil.ThetaFunctionals.CanonicalTheta
public import New.Setting.FieldsAndPlaces

/-!
# The order on the infinite places of admissible data

The cyclotomic residue label gives a linear order on `D.Φ`.
-/

@[expose] public section

namespace New.Data

variable {P : Parameters} (D : Data P)

/-- Order infinite places by their cyclotomic residue labels. -/
noncomputable def cyclotomicPlaceOrder : LinearOrder D.Φ :=
  let e := P.placeMulEquiv D.towerExp
  LinearOrder.lift' (fun τ : D.Φ ↦ (e τ).val.val)
    ((ZMod.val_injective _).comp (Units.val_injective.comp e.injective))

end New.Data
