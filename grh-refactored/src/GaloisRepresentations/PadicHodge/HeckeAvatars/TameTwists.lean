module

public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import GaloisRepresentations.PadicHodge.HeckeAvatars.Characters
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange

/-!
# The p-adic avatar of the inverse of a tame character

## Relation to the literature

Source: known. The construction applies the algebraic base change of the inverse character and
its p-adic avatar in `ClassField.AlgHeckeChar.avatar`.
-/

open NumberFields NumberField Weil

@[expose] public section

namespace ClassField.TameChar

/-- The p-adic avatar of the base change of `ϑ⁻¹`. The isomorphism in `PadicIso p` determines the
embedding of its values into `PadicAlgCl p`. -/
noncomputable def invAvatar {p : ℕ} [ThePrime p] [PadicIso p]
    {E : Type} [Field E] [CMType E] [EmbeddedNumberField E] [WeilData E] {L : ℕ}
    (ϑ : TameChar E L) : Gal(Ω/E) →* PadicAlgCl p :=
  (Units.coeHom (PadicAlgCl p)).comp (ϑ.hasWeight.inv.toAlgebraic 0 0).avatar

end ClassField.TameChar

end
