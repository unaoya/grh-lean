module

public import NumberTheory.ClassField.HeckeL.NormOneEulerProductProperties
public import NumberTheory.ClassField.SplittingCharacters.WeilData
public import NumberTheory.NumberFields.Adelic.SemilocalAnalysis.LocalFactors

/-! # Algebraic base change of weighted norm-one characters -/

open ClassField NumberFields Weil WeilData Finset Complex Real

@[expose] public section


noncomputable section

variable {E : Type _} [Field E] [CMType E] {e : NumberField.InfinitePlace E → ℤ} {ν : AutChar E}

open ClassField.AutChar
open ClassField.AutChar.HasWeight

variable
  {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} [h : ν.HasWeight e ψ]
  {w : FinPlace E} (hψ_w : ψ w = 1) (hψ_star : ψ (star w) = 1)

include h

/-- Let `ν` have weight `e`. At an idele `y` with finite part `1`, the Hecke character
`y ↦ ν(y / ȳ) υ(y) ^ (-k)` takes the value `∏ w, (y_w / |y_w|) ^ (2 e_w - k)`. -/
lemma _root_.ClassField.AutChar.HasWeight.baseChange_mul_upsilon_zpow_inv_apply [WeilData E] (k : ℤ) (y : (𝔸 E)ˣ)
    (hy_fin : (y : 𝔸 E).2 = 1) :
    ((ν.baseChange * (υ ^ k)⁻¹).val y : ℂ) =
      ∏ w : NumberField.InfinitePlace E, ((y : 𝔸 E).1 w / ‖(y : 𝔸 E).1 w‖) ^ (2 * e w - k) := by
  let z : (NumberField.InfinitePlace E → ℂ)ˣ := y.map (MonoidHom.fst _ (𝔸f E))
  have hy : y = z.map (MonoidHom.inl _ (𝔸f E)) := Units.ext (Prod.ext rfl hy_fin)
  let u (w : NumberField.InfinitePlace E) : ℂ := z.val w / ‖z.val w‖
  have hu_ne (w : NumberField.InfinitePlace E) : u w ≠ 0 := by
    simpa [u] using (z.isUnit.apply w).ne_zero
  -- At infinity the base change has type `2 e` and `υ` has type `1`.
  have h_base : (ν.baseChange.val y : ℂ) = ∏ w, u w ^ (2 * e w) := by
    simpa [hy] using h.baseChange_apply_inf z
  have h_upsilon : (υ.val y : ℂ) = ∏ w, u w :=
    υ_unit y (by simp [show y.map (MonoidHom.snd _ (𝔸f E)) = 1 from Units.ext hy_fin])
  calc ((ν.baseChange * (υ ^ k)⁻¹).val y : ℂ)
      = (ν.baseChange.val y : ℂ) / (υ.val y : ℂ) ^ k := by
        cases k <;> simp [div_eq_mul_inv]
    _ = ∏ w, u w ^ (2 * e w) / u w ^ k := by
        rw [h_base, h_upsilon, ← prod_zpow, prod_div_distrib]
    _ = ∏ w, u w ^ (2 * e w - k) := prod_congr rfl fun w _ ↦ (zpow_sub₀ (hu_ne w) ..).symm

include hψ_w hψ_star

variable [WeilData E] (k j : ℤ)

open scoped Classical in
/-- For a character ν of U(1)(𝔸) of weight e, the algebraic Hecke character ν(x/x̄) υ(x)^{−k}
|x|^{j−k/2}, of infinity type j + e − k on the CM type, j − e on its conjugate. -/
def _root_.ClassField.AutChar.HasWeight.toAlgebraic : AlgHeckeChar E :=
  IsHeckeOfType.toAlgebraic (k := 2 * j - k)
    (m :=
      fun σ ↦
        j +
          if σ = Φ (NumberField.InfinitePlace.mk σ) then
            e (NumberField.InfinitePlace.mk σ) - k
          else
            -e (NumberField.InfinitePlace.mk σ))
    (by simp +arith)
    ((ν.baseChange * (υ ^ k)⁻¹).isHeckeOfType_finPart fun z ↦ by
      -- The type at infinity is `2 * e w - k = (j + (e w - k)) - (j - e w)`.
      rw [h.baseChange_mul_upsilon_zpow_inv_apply k _ rfl]
      refine prod_congr rfl fun w _ ↦ ?_
      congr 1
      simp +arith)

/-- The algebraic character made from `ν` is unramified at `w` if the tame part of `ν` is trivial at
`w` and at `w̄` (the section hypotheses `hψ_w`, `hψ_star`). -/
lemma _root_.ClassField.AutChar.HasWeight.charUnramifiedAt_toAlgebraic : CharUnramifiedAt (h.toAlgebraic k j).val.fst w := by
  -- The three factors `baseChange ν`, `υ` and the absolute value are each trivial on a local unit
  -- `u`.
  intro u hu
  ext
  simp [toAlgebraic, h.charUnramifiedAt hψ_w hψ_star u hu, charUnramifiedAt_upsilon w u hu, hu]


end
