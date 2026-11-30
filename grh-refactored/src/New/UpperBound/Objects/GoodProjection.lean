module

public import New.UpperBound.Objects.Rows

/-!
# The good projection after translation

Translate a principal-level form on Y₀ and apply the good idempotent, with the order of the
chosen finite group as the normalizing factor.
-/

@[expose] public section

noncomputable section

namespace New.Data

variable {P : Parameters} (D : Data P)

/-- For s in 𝖦, the linear map from forms of parameter ς and level M on Y₀ to the image of the good
idempotent e₀. It is the translation by s, followed by |𝖦| times the action of e₀. -/
abbrev goodProjTranslate (s : D.chosenGL) :
    ↥(D.principalForms (D.spaceY 0)) →ₗ[ℂ]
      LinearMap.range ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀) :=
  (Nat.card D.chosenGL : ℂ) •
    ((D.principalRep (D.spaceY 0)).asAlgebraHom D.e₀).rangeRestrict ∘ₗ D.principalRep (D.spaceY 0) s

end New.Data
