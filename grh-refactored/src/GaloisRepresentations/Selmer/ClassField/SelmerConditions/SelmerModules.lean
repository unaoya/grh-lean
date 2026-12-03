module

public import NumberTheory.ClassField.GaloisCohomology.ContinuousCocycles
public import NumberTheory.ClassField.Local.ArtinMap
public import NumberTheory.NumberFields.General.Algebra.FittingIdealsAndLengths

/-! # Selmer modules with unramified conditions and linear relations -/

open Analysis ClassField Existence FormalSeries MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

noncomputable section

namespace Selmer

variable {E : Type} [Field E] [EmbeddedNumberField E]
  {O n : Type*} [CommRing O] [Fintype n] [DecidableEq n]

variable (ρ : Gal(Ω/E) → Matrix n n O) (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n O))
  (B : Type*) [AddCommGroup B] [Module O B]

/-- The Selmer module: locally constant cocycles for ρ with values in B^n, unramified outside S
(zero on the inertia groups above the other places) and obeying the relations L. -/
def selmerModule : Submodule O (Gal(Ω/E) → n → B) :=
  obeying (cocycleRelations ρ ∪ (fun g ↦ Finsupp.single g 1) '' inertiaAbove Sᶜ ∪ L) B ⊓
    locConst (n → B)

end Selmer

end
