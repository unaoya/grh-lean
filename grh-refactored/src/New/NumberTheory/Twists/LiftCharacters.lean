module

public import New.NumberTheory.Twists.TameCharacters

/-! # The automorphic characters of the lifts -/

open New Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

open NumberField Set Nat WeilData Parameters

variable {P : Parameters} (D : Data P)

/-! ### The characters of the lifts -/

/-- The character μ_j⁰ = μ♭(υ^{−Δ}χ)^j of U(1)(𝔸). Here μ♭ = `D.chiZero` has weight −κ₀ and trivial
tame part, χ = `D.chiM` has weight 0 and tame part `D.chiMLocal`, υ is the restricted splitting
character `Weil.WeilData.upsilonU1` and Δ = `D.gap` is the gap. -/
def untwistedLiftChar (j : ℕ) : AutChar D.E := D.chiZero * (upsilonU1 ^ (-D.gap : ℤ) * D.chiM) ^ j

/-- The character μ_j⁰ = `D.untwistedLiftChar j` of U(1)(𝔸), for the field E = `D.E`, has weight
−κ_j and tame part ω^j (`HasWeight`): almost all ω_w^j are trivial, and μ_j⁰(u) = ∏_v
u_v^{−κ_j(v)} · ∏_w ω_w^j(u mod w) whenever u has integral finite part, with v running over the
infinite places `InfinitePlace D.E` and w over the finite places of E. Here
κ_j = `D.liftWeight j` = κ₀ + jΔ for the gap Δ = `D.gap`, and μ_j⁰ = μ♭(υ^{−Δ}χ)^j, where
μ♭ = `D.chiZero` has weight −κ₀ and trivial tame part, υ = `upsilonU1` has weight 1 and trivial tame
part, and χ = `D.chiM` has weight 0 and tame part ω = `D.chiMLocal`, a family of characters ω_w of
the residue fields. -/
lemma untwistedLiftChar_hasWeight (j : ℕ) :
    (D.untwistedLiftChar j).HasWeight (fun v : InfinitePlace D.E ↦ -D.liftWeight j v)
      (D.chiMLocal ^ (j : ℤ)) := by
  -- weights add and tame parts multiply
  have h_step : (upsilonU1 ^ (-D.gap : ℤ) * D.chiM).HasWeight (fun _ ↦ -D.gap) D.chiMLocal := by
    simpa only [add_zero, one_mul] using (hasWeight_upsilonU1_zpow (-D.gap : ℤ)).mul
      D.chiM_hasWeight
  have h_weight : (fun v : InfinitePlace D.E ↦ (-D.liftWeight j v : ℤ)) =
      (fun v : InfinitePlace D.E ↦ (-D.liftWeight 0 v : ℤ)) + (j : ℤ) • fun _ ↦ (-D.gap : ℤ) :=
    funext fun v ↦ by simp [liftWeight_eq, add_comm, add_left_comm]
  rw [h_weight, untwistedLiftChar, ← zpow_natCast]
  simpa only [one_mul] using D.chiZero_hasWeight.mul (h_step.zpow j)

/-- For a tame character ϑ and a natural number j, the character μ_j⁰ϑ of U(1)(𝔸). -/
def liftChar (ϑ : D.TameChar) (j : ℕ) : AutChar D.E := D.untwistedLiftChar j * ϑ.toAutChar

/-- The family of residue field characters ω_w^j ψ_w, with ω = `D.chiMLocal` and
ψ = `ϑ.tamePart`; it is the tame part of μ_j⁰ϑ. -/
def liftTamePart (ϑ : D.TameChar) (j : ℕ) : (w : NumberFields.FinPlace D.E) → MulChar (ResField w) ℂ :=
  D.chiMLocal ^ (j : ℤ) * ϑ.tamePart

/-- Off the chosen places and the modulus of the twist, the two factors of the tame part
are both trivial. -/
lemma liftTamePart_eq_one (ϑ : D.TameChar) (j : ℕ) {w : FinPlace D.E}
    (hw : ¬D.IsChosen w) (hQ : w ∉ ϑ.Q) : D.liftTamePart ϑ j w = 1 := by
  simp [liftTamePart, D.chiMLocal_eq_one_of_not_isChosen hw, ϑ.tamePart_eq_one w hQ]

/-- For a tame character ϑ, the character μ_j⁰ϑ = `D.liftChar ϑ j` has weight −κ_j, with
κ_j = `D.liftWeight j`, and tame part `D.liftTamePart ϑ j`, the product of `D.chiMLocal ^ j` and
`ϑ.tamePart`. -/
instance hasWeight_liftChar {ϑ : D.TameChar} {j : ℕ} :
    (D.liftChar ϑ j).HasWeight (fun v : InfinitePlace D.E ↦ -D.liftWeight j v)
      (D.liftTamePart ϑ j) := by
  simpa only [liftChar, liftTamePart, add_zero] using (D.untwistedLiftChar_hasWeight j).mul
    ϑ.hasWeight

/-- For a tame character ϑ and a natural number j, the character μ_j⁰ϑ^j of U(1)(𝔸), used for
lift j of a chain. -/
abbrev chainChar (ϑ : D.TameChar) (j : ℕ) : AutChar D.E := D.liftChar (ϑ.pow j) j

end New.Data

end
