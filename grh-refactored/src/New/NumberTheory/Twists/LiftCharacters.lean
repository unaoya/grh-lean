module

public import New.NumberTheory.Twists.TameCharacters
public import New.NumberTheory.Levels.LevelM.ChosenPlaces
public import AutomorphicTheory.ThetaLift.Chains.LiftCharacters

/-! # The automorphic characters of the lifts -/

open New Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

open NumberField Set Nat WeilData Parameters

variable {P : Parameters} (D : Data P)

/-- The twists of modulus prime to `M * N` whose first `m` powers are twists. -/
abbrev MFoldTwist := ClassField.MFoldTwist D.E (D.M * D.N) D.m

/-! ### The characters of the lifts -/

/-- The character μ_j⁰ = μ♭(υ^{−Δ}χ)^j of U(1)(𝔸). Here μ♭ = `D.chiZero` has weight −κ₀ and trivial
tame part, χ = `D.chiM` has weight 0 and tame part `D.chiMLocal`, υ is the restricted splitting
character `Weil.WeilData.upsilonU1` and Δ = `D.gap` is the gap. -/
abbrev untwistedLiftChar (j : ℕ) : AutChar D.E :=
  ThetaLift.untwistedLiftChar D.chiZero D.chiM D.gap j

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

end New.Data

end
