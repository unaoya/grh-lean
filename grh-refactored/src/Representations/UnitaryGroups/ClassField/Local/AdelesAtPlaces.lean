module

public import NumberTheory.NumberFields.Adelic.SemilocalAnalysis.SemilocalProducts
public import NumberTheory.NumberFields.Adelic.Adeles.IdeleModulus
public import Representations.UnitaryGroups.Adelic.Unitary.GramMatrix

/-! # Adelic projections and determinants at finite places -/

open Analysis ClassField Existence MatrixAlgebra NumberFields UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace UnitaryGroups

open NumberField Matrix

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*}
  [Fintype n] [DecidableEq n] (S : Set (FinPlace E))

/-- The homomorphism sending g in GL_n of the finite adeles to the idele equal to det g at the
places of S and 1 elsewhere. -/
@[simps! apply_val_fst]
def detOn : GL n (𝔸f E) →* (𝔸 E)ˣ :=
  finIdeleIncl.comp (GeneralLinearGroup.det.comp (cutGL (idem_mul_self S)))

end UnitaryGroups

namespace UnitaryGroups

open Matrix NumberField

universe u_5

variable {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {E : Type u_5} [Field E] [NumberField E] [IsCMField E]

/-- The determinant, as a homomorphism from the adelic unitary group of signs s to the group of
adeles x of E with x x̄ = 1 (the determinant of the standard form is a unit). -/
def G.det : G E s →* unitary (𝔸 E) :=
  (U.det (isUnit_stdForm.map detMonoidHom)).comp (toUnitary : G E s ≃* U (stdForm E s)).toMonoidHom

end UnitaryGroups

namespace UnitaryGroups

open Matrix NumberField

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ}

/-- For g in the finite adelic unitary group, the determinant of the element (1, g) of G, as an
adele of norm one. -/
@[simp]
noncomputable abbrev detFin (s : n → ℤˣ) (g : Gf E n) : unitary (𝔸 E) := G.det (s := s) (1, g)

variable (g : G E s)

@[simp↓]
lemma G.det_snd : (g.det : 𝔸 E).2 = (g.2 : Matrix n n (𝔸f E)).det :=
  RingHom.map_det (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)) g.adeleMatrix

/-- The infinite component of `det g` is, at each infinite place `w`, the determinant of the
component of `g` at `w`. -/
@[simp↓]
lemma det_fst : (g.det : 𝔸 E).1 =
    fun w : NumberField.InfinitePlace E ↦ ((g.1 w : GL n ℂ) : Matrix n n ℂ).det :=
  funext fun w ↦ (evalInf w).map_det g.adeleMatrix

end UnitaryGroups

namespace UnitaryGroups.Exchange
open Analysis.Exchange NumberFields.Exchange

open Matrix NumberField

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The homomorphism G_f → GL_n(∏_{w∈P} E_w) sending an element to its components at P. -/
noncomputable def _root_.UnitaryGroups.atPlaces {E : Type} [Field E] [NumberField E] [IsCMField E]
    (P : Finset (FinPlace E)) : Gf E n →* GL n (LocProd P) :=
  (GeneralLinearGroup.map (evalPlaces P)).comp (U 1).subtype

end UnitaryGroups.Exchange

end
