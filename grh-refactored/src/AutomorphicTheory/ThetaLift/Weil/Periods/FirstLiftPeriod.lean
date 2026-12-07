module

public import AutomorphicTheory.AutomorphicForm.General.BesselRieszMap
public import AutomorphicTheory.AutomorphicForm.General.CompactSubgroupCosets
public import AutomorphicTheory.AutomorphicForm.General.LevelTrace
public import AutomorphicTheory.ThetaLift.Weil.Lift
public import AutomorphicTheory.ThetaLift.Weil.Periods.TransposedLift

/-!
# The first theta lift of a form representing a Bessel period

The transposed theta lift and the level trace express the pairing after one
lift as a finite sum over the classes in the initial cut.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm ClassField NumberFields SchurModule ThetaLift UnitaryGroups Weil

@[expose] public section


open Exchange

noncomputable section

namespace UnitaryGroups.Grading

open Finset MeasureTheory UnitaryGroups.Space

variable {E ι ι' X X' : Type} [Field E] [CMType E] [WeilData E]
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype X] [DecidableEq X] [DecidableEq X']
  {s : ℕ} {N : E} {ε : ι → ℤˣ} {ε' : ι' → ℤˣ}
  {V : Space E ι ε} {V' : Space E ι' ε'}

/-- Pair the first theta lift of the form representing a Bessel period at
level `K` with a conjugate form. The lifted pairing is a sum of unfolded
periods over the image of `K` modulo the source level `J`, multiplied by
the index of `K` in the standard level. -/
theorem integral_mul_firstLift_besselRieszMap
    (Y : Grading V N X s) (Y' : Grading V' N X' (s - 1)) (hs : Odd s)
    (J K : Subgroup (Gf E ι)) [IsLevel J] [IsLevel K]
    (hJK : J ≤ K) (hK : K ≤ stdLevel E ι)
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
    {e₀ : GInf E ε → ℂ} {e₁ : GInf E ε' → ℂ}
    [FiniteDimensional ℂ (V.levelFormSubmodule e₀ K 1)]
    (A : Submodule ℂ (AlgForm (E := E) X κ e))
    (g : GInf E ε) (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) (φ : A)
    (α : (n : Type) → [Fintype n] → AutChar E) (datum : 𝒮 (V.hom V'))
    (hUp : IsArrow (pairThetaKer V V' (α ι) (α ι')) e₀ e₁ datum)
    (hDown : IsArrow (pairThetaKer V V' (α ι) (α ι')).swap (star e₁) (star e₀) datum)
    (z : V'.Form (star e₁))
    (hLevel : HasLevel
      (((stdLevelIndex J : ℂ) • formLift (pairThetaKer V V' (α ι) (α ι')).swap
        (star e₁) (star e₀) datum) z) J) :
    let f := Y.besselRieszMap hs A (V.levelFormSubmodule e₀ K 1) g t φ
    ∫ h : G E ε', z h *
        formLiftWithLevelIndex (pairThetaKer V V' (α ι) (α ι')) e₀ e₁ J datum f.val h
        ∂V'.quotMeasure =
      stdLevelIndex K *
        ∑ c ∈ QuotientGroup.compactSubgroupCosets (IsLevel.isOpen (K := J)) (IsLevel.isCompact (K := K)),
          ∫ h : G E ε', Y.unfoldStep Y' α (twistedPairWeil α ((g, c.out), 1) datum)
            (Y.sourceFn t φ.val) h * z h ∂Y'.ratBessel.quotMeasure := by
  dsimp only
  let f := Y.besselRieszMap hs A (V.levelFormSubmodule e₀ K 1) g t φ
  let z' := ((stdLevelIndex J : ℂ) • formLift (pairThetaKer V V' (α ι) (α ι')).swap
    (star e₁) (star e₀) datum) z
  have hz' : HasLevel z' J := hLevel
  have h_index : J.relIndex K * stdLevelIndex K = stdLevelIndex J :=
    Subgroup.relIndex_mul_relIndex J K (stdLevel E ι) hJK hK
  have h_ne : J.relIndex K ≠ 0 :=
    left_ne_zero_of_mul (h_index.trans_ne (relIndex_ne_zero_of_isLevel J))
  have : Fintype (K ⧸ J.subgroupOf K) := Subgroup.fintypeOfIndexNeZero h_ne
  let period (x : Gf E ι) : ℂ :=
    ∫ r : Y.besselGroup, Y.sourceFn t φ.val r * z' (r.val * (g, x)) ∂Y.besselMeasure
  have hPeriod_mul (x u : Gf E ι) (hu : u ∈ J) : period (x * u) = period x := by
    have h_mul : ((g, x * u) : G E ε) = (g, x) * (1, u) := by simp
    simp only [period, h_mul, ← mul_assoc, hz' u hu]
  have hPeriod_eq (x : Gf E ι) : period x =
      stdLevelIndex J * ∫ h : G E ε', Y.unfoldStep Y' α (twistedPairWeil α ((g, x), 1) datum)
        (Y.sourceFn t φ.val) h * z h ∂Y'.ratBessel.quotMeasure :=
    integral_mul_transposedFormLift (Y := Y) Y' α datum J (g, x)
      (Y.isEquivariant_sourceFn hs t φ.val) z hDown
  apply mul_left_cancel₀ (Nat.cast_ne_zero.2 h_ne)
  calc
    _ = J.relIndex K * ∫ x : G E ε, z' x * f.val x ∂V.quotMeasure := by
      congr 1
      simp only [formLiftWithLevelIndex, z']
      convert congrArg ((stdLevelIndex J : ℂ) * ·)
        (hUp.integral_mul_formLift_swap hDown f.val z) using 1 <;>
        rw [← integral_const_mul] <;> congr 1 <;> funext h <;>
        simp only [LinearMap.smul_apply, Form.smul_apply] <;> ac_rfl
    _ = ∑ q : K ⧸ J.subgroupOf K, period q.out :=
      integral_mul_besselRieszMap Y hs J K A g t φ z' hz'
    _ = ∑ c ∈ QuotientGroup.compactSubgroupCosets (IsLevel.isOpen (K := J))
          (IsLevel.isCompact (K := K)), period c.out :=
      QuotientGroup.sum_quotient_subgroupOf_eq_sum_compactSubgroupCosets
        IsLevel.isOpen IsLevel.isCompact hJK hPeriod_mul
    _ = _ := by
      rw [← mul_assoc, ← Nat.cast_mul, h_index, mul_sum]
      exact sum_congr rfl fun c _ ↦ hPeriod_eq c.out

end UnitaryGroups.Grading

end

end
