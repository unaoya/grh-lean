module

public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import MainProof.Data.ChosenPlaces
public import AutomorphicTheory.ThetaLift.Chains.LiftCharacters
public import MainProof.Data.Defs
public import MainProof.Data.Sizes.Weights

/-! # The automorphic characters of the lifts -/

open Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

open NumberField Set Nat WeilData Parameters

variable {P : Parameters} (D : AdmissibleData P)

/-! ### The characters of the lifts -/

/-- For a tame character ϑ and a natural number j, the character μ_j⁰ϑ of U(1)(𝔸). -/
abbrev liftChar (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (j : ℕ) : AutChar D.E :=
  ThetaLift.liftChar D.chiZero D.chiM D.gap ϑ j

/-- The family of residue field characters ω_w^j ψ_w, with ω = `D.chiMLocal` and
ψ = `ϑ.tamePart`; it is the tame part of μ_j⁰ϑ. -/
abbrev liftTamePart (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (j : ℕ) : (w : NumberFields.FinPlace D.E) → MulChar (ResField w) ℂ :=
  ThetaLift.liftTamePart D.chiMLocal ϑ j

/-- For a tame character ϑ, the character μ_j⁰ϑ = `D.liftChar ϑ j` has weight −κ_j, with
κ_j = `D.liftWeight j`, and tame part `D.liftTamePart ϑ j`, the product of `D.chiMLocal ^ j` and
`ϑ.tamePart`. -/
instance hasWeight_liftChar {ϑ : (ClassField.TameChar D.E (D.M * D.N))} {j : ℕ} :
    (D.liftChar ϑ j).HasWeight (fun v : InfinitePlace D.E ↦ -D.liftWeight j v)
      (D.liftTamePart ϑ j) := by
  simpa only [← D.liftWeight_add 0, Nat.zero_add] using
    ThetaLift.liftChar_hasWeight D.chiZero_hasWeight D.chiM_hasWeight D.gap ϑ j

/-- For a tame character ϑ and a natural number j, the character μ_j⁰ϑ^j of U(1)(𝔸), used for
lift j of a chain. -/
abbrev chainChar (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (j : ℕ) : AutChar D.E :=
  ThetaLift.chainChar D.chiZero D.chiM D.gap ϑ j

end AdmissibleData

end
