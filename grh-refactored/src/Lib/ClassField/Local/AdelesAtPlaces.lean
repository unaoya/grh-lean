module

public import Lib.Adelic.Adeles.SemilocalProducts
public import Lib.Adelic.Adeles.IdeleModulus

/-! # Adelic projections and determinants at finite places -/

@[expose] public section

noncomputable section

namespace New

open NumberField Matrix

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*}
  [Fintype n] [DecidableEq n] (S : Set (FinPlace E))

/-- The homomorphism sending g in GL_n of the finite adeles to the idele equal to det g at the
places of S and 1 elsewhere. -/
@[simps! apply_val_fst]
def detOn : GL n (𝔸f E) →* (𝔸 E)ˣ :=
  finIdeleIncl.comp (GeneralLinearGroup.det.comp (cutGL (idem_mul_self S)))

end New

namespace New

open Matrix NumberField

universe u_5

variable {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {E : Type u_5} [Field E] [NumberField E] [IsCMField E]

/-- The determinant, as a homomorphism from the adelic unitary group of signs s to the group of
adeles x of E with x x̄ = 1 (the determinant of the standard form is a unit). -/
def G.det : G E s →* unitary (𝔸 E) :=
  (U.det (isUnit_stdForm.map detMonoidHom)).comp (toUnitary : G E s ≃* U (stdForm E s)).toMonoidHom

end New

namespace New.Exchange

open Matrix NumberField

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The homomorphism G_f → GL_n(∏_{w∈P} E_w) sending an element to its components at P. -/
noncomputable def _root_.New.atPlaces {E : Type} [Field E] [NumberField E] [IsCMField E]
    (P : Finset (FinPlace E)) : Gf E n →* GL n (LocProd P) :=
  (GeneralLinearGroup.map (evalPlaces P)).comp (U 1).subtype

end New.Exchange

end
