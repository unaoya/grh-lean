module

public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import Foundations.Analysis.General.Analysis.NonarchimedeanCharacters
public import NumberTheory.ClassField.HeckeL.EulerProduct
public import NumberTheory.ClassField.Local.GlobalArtinMap
public import NumberTheory.ClassField.HeckeCharacter.Basic
public import NumberTheory.NumberFields.Adelic.Adeles.IdeleModulus
public import NumberTheory.NumberFields.ClassField.Places.ValuationSubrings

section AlgebraicValues

open Analysis NumberFields UnitaryGroups

@[expose] public section

noncomputable section

namespace ClassField

namespace AlgHeckeChar

open NumberField Finset

variable {K : Type} [Field K] [NumberField K] (θ : AlgHeckeChar K) (y : (𝔸f K)ˣ)

/-- Let `θ` be an algebraic Hecke character with exponents `n τ` and `y` a finite idele. There are
`N > 0` and `γ` in `Kˣ` such that `y ^ N / γ` is a unit at all finite places and
`θ(y) ^ N = ∏ τ, τ γ ^ (-n τ)`. This is the key step in Weil's proof that characters of type A₀
take algebraic values on finite ideles. -/
theorem exists_pow_eq_prod :
    ∃ N > (0 : ℕ), ∃ γ : Kˣ,
      y ^ N / principalIdele γ ∈ idelesUnitOff ∅ ∧
      (θ.val.fst y : ℂ) ^ N = ∏ τ : K →+* ℂ, τ γ ^ (-θ.val.snd.toAdd τ) := by
  obtain ⟨γ, hγ⟩ := θ.exists_principalUnitFactor y
  exact ⟨θ.principalUnitExponent, θ.principalUnitExponent_pos, γ, hγ.2,
    θ.pow_eq_prod_of_principalFactor y γ hγ⟩

/-- The conjugate `σ ∘ θ` of an algebraic Hecke character `θ` by an automorphism `σ` of `ℂ`. It is
algebraic, and its exponent at `σ ∘ τ` is that of `θ` at `τ`. -/
def conjugateBy (σ : ℂ ≃+* ℂ) : AlgHeckeChar K where
  val :=
    ((Units.map σ.toMonoidHom).comp θ.val.fst,
      Multiplicative.ofAdd fun τ ↦ θ.val.snd.toAdd (σ.symm.toRingHom.comp τ))
  property := by
    obtain ⟨h_open, h_principal⟩ := θ.property
    have h_ker : θ.val.fst.ker ≤ ((Units.map σ.toMonoidHom).comp θ.val.fst).ker :=
      fun y (hy : θ.val.fst y = 1) ↦ by simp [hy]
    refine ⟨Subgroup.isOpen_mono h_ker h_open, fun x ↦ ?_⟩
    -- Reindex the product by `τ ↦ σ ∘ τ`.
    let e : (K →+* ℂ) ≃ (K →+* ℂ) :=
      { toFun τ := σ.toRingHom.comp τ
        invFun τ := σ.symm.toRingHom.comp τ
        left_inv τ := by simp [← RingHom.comp_assoc]
        right_inv τ := by simp [← RingHom.comp_assoc] }
    rw [← e.prod_comp]
    simp [e, h_principal, ← RingHom.comp_assoc]

end AlgHeckeChar

end ClassField

end
end

end AlgebraicValues
