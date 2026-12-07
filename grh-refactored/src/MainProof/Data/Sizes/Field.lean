module

public import MainProof.Data.Defs
public import AutomorphicTheory.ThetaFunction.CMConstants.ConstantBound
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Scales
public import NumberTheory.CyclotomicTower.NumberTheory.Field.WeilData

/-! # Field -/

/-! ## 体の次数・判別式・差積 -/

section Magnitudes

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil CyclotomicTower

@[expose] public section

open Selmer

noncomputable section

open Real Set Finset Nat NeZero

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P) {F G l l' c : ℝ} {A B : ℕ} {u : Bool}

section

variable {D}

variable [HasLogBound D u F l]

variable [HasLogBound D u G l']

end

public meta section

end

section

variable [D.HasLogUpper F l] [D.HasLogLower G l'] [D.HasLogUpper A l] [D.HasLogLower B l']

include D

end

/-- `x¹¹ ≤ towerDeg s ≤ x¹¹ (log b)^{1/5}`, where `s = D.towerExp` and
`towerDeg s = 3 ^ (Nat.log 3 s + 5) * 2 ^ s` is the ratio `q₁ / q₀` of the orders of the roots of
unity. -/
instance :
    HasLogBound D u (towerDeg D.towerExp)
      (11 * D.logX + (if u then Real.log D.logB / 5 else 0)) := by
  -- the power of `3` in `towerDeg D.towerExp` is controlled by
  -- `3 ^ Nat.log 3 D.towerExp ≤ D.towerExp + 1`
  have h_succ : D.HasLogUpper (D.towerExp + 1 : ℕ) (max (Real.log D.logX₁) 1 + 1) :=
    .of_lower_of_upper (by grind [D.scale_inequalities])
  have h_pow : D.HasLogUpper (3 ^ Nat.log 3 D.towerExp : ℕ) (max (Real.log D.logX₁) 1 + 1) :=
    D.hasLogUpper_of_le (pow_log_le_add_one 3 D.towerExp)
  -- so instance search has an exponent for each factor of `3 ^ (Nat.log 3 s + 5) * 2 ^ s`
  rw [towerDeg, pow_add]
  exact .of_lower_of_upper (by cases u <;> grind [D.scale_inequalities])

/-- `x¹¹ ≤ f ≤ exp P.constantBound * x¹¹ (log b)^{1/5}` for the number `f` of infinite places of
the number field `E = P.E D.towerExp` of the data. -/
instance hasLogBound_f :
    HasLogBound D u D.f (11 * D.logX + if u then Real.log D.logB / 5 + P.constantBound else 0) := by
  rw [AdmissibleData.TowerRanks.f, P.numInfPlaces_E]
  exact .of_lower_of_upper (by cases u <;> grind [D.scale_inequalities])

end AdmissibleData

end
end

end Magnitudes

section ScaleAndTowerBounds

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

namespace AdmissibleData

open Real Set Parameters

variable {P : Parameters} (D : AdmissibleData P)

/-- The number `f` of infinite places of the field `E` of the data is even. -/
lemma f_even : Even D.f := by
  rw [AdmissibleData.TowerRanks.f, P.numInfPlaces_E, towerDeg]
  simp [Nat.even_pow, D.towerExp_ne_zero]

end AdmissibleData
end

end ScaleAndTowerBounds

/-! ## （組み直しの間は Sizes.Field の 体の次数・判別式・差積） -/

section Field

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

section
end
namespace CyclotomicTower.Parameters

open Real Polynomial NeZero Finset NumberField

variable {P : Parameters} {s : ℕ}

/-- Norm of the derivative of the fixed cyclotomic polynomial at the root obtained from
the embedding of the tower root. -/
noncomputable def differentCyclotomicFactor (v : P.Φ s) : ℝ :=
  ‖(cyclotomic P.q₀ ℂ).derivative.eval (v.embedding (P.ζ s) ^ towerDeg s)‖

/-- For the norm `A = differentCyclotomicFactor v` of the derivative of the fixed cyclotomic
polynomial, `A > 0`, `|log A| ≤ P.constantBound` and `|P.deltaE s|_v = A * towerDeg s * √d`.
Here `K = ℚ(√-d)`, `d = P.d`, and `towerDeg s = q₁ / q₀` is the quotient of the orders of `ζ`
and `ζ ^ towerDeg s`. The bound `P.constantBound` depends only on `q₀ = P.q₀` and `d`. -/
lemma differentCyclotomicFactor_spec (v : P.Φ s) :
    let A := differentCyclotomicFactor v
    0 < A ∧ |log A| ≤ P.constantBound ∧ v (P.deltaE s).val = A * towerDeg s * √P.d := by
  -- The cyclotomic polynomial of order `q₁` is `P₀(X ^ towerDeg s)`, `P₀` that of order `q₀`, so
  -- `A = |P₀'(ξ)|` for the primitive `q₀`-th root of unity `ξ = ζ ^ towerDeg s`.
  have hζ : IsPrimitiveRoot (v.embedding (P.ζ s)) (P.q₁ s) :=
    isPrimitiveRoot_zeta.map_of_injective v.embedding.injective
  set ξ : ℂ := v.embedding (P.ζ s) ^ towerDeg s with ξ_def
  have hξ : ξ ∈ primitiveRoots P.q₀ ℂ :=
    (mem_primitiveRoots one_le).2 (hζ.pow one_le (mul_comm P.q₀ (towerDeg s)))
  set A : ℝ := ‖(cyclotomic P.q₀ ℂ).derivative.eval ξ‖ with A_def
  -- Chain rule for `P₀(X ^ towerDeg s)` at the image of `ζ`, which has absolute value `1`.
  have h_chain : v.embedding (P.relDifferentGen s) = (cyclotomic P.q₀ ℂ).derivative.eval ξ *
      (towerDeg s * v.embedding (P.ζ s) ^ (towerDeg s - 1)) :=
    calc _ = (cyclotomic (P.q₁ s) ℂ).derivative.eval (v.embedding (P.ζ s)) := by
          simp [← eval_map_apply, ← derivative_map]
      _ = _ := by simp [← expand_towerDeg_cyclotomic, derivative_expand, ξ_def]
  have h_relDiff : v (P.relDifferentGen s) = A * towerDeg s := by
    simp [← v.norm_embedding_eq, h_chain, A_def, hζ.norm'_eq_one NeZero.out]
  have hA_pos : 0 < A := by
    simpa [h_relDiff, NeZero.pos] using v.pos_iff.2 (P.relDifferentGen_ne_zero s)
  -- `|log A|` is one of the terms of the sum in `P.constantBound`.
  have h_term :
      |log A| ≤ ∑ w ∈ primitiveRoots P.q₀ ℂ, |log ‖(cyclotomic P.q₀ ℂ).derivative.eval w‖| :=
    single_le_sum (f := fun w : ℂ ↦ |log ‖(cyclotomic P.q₀ ℂ).derivative.eval w‖|)
      (fun _ _ ↦ abs_nonneg _) hξ
  change 0 < A ∧ |log A| ≤ P.constantBound ∧ v (P.deltaE s).val = A * towerDeg s * √P.d
  refine ⟨hA_pos, h_term.trans ?_, by rw [infinitePlace_apply_deltaE, h_relDiff]⟩
  rw [constantBound, ← add_assoc]
  exact le_add_of_nonneg_left (by positivity)

end CyclotomicTower.Parameters

end
end

end Field

/-! ## 体の次数・判別式・差積 -/

section Field

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

section
end
namespace CyclotomicTower.Parameters

open Real Polynomial NeZero Finset NumberField

variable {P : Parameters} {s : ℕ}

end CyclotomicTower.Parameters
section
end

namespace AdmissibleData

open Real Polynomial NeZero Parameters Finset

variable {P : Parameters} (D : AdmissibleData P)

/-- At every infinite place `v : D.Φ` of the field `E` of exponent `s = D.towerExp`, the generator
`δ = P.deltaE s` of the different has `|δ|_v` in `[x ^ 10, x ^ 12]`, where `x = exp D.logX` is the
smallest of the three scales `x`, `x₁`, `b` of the data: the upper bound for `u = true`, the lower
bound for `u = false`. -/
instance hasLogBound_deltaE (v : D.Φ) (u : Bool) :
    D.HasLogBound u (v (P.deltaE D.towerExp)) ((if u then 12 else 10) * D.logX) := by
  -- The term `log A`, bounded by `P.constantBound`, is negligible against `log x`, while
  -- `towerDeg s` has size about `x ^ 11`.
  obtain ⟨hA, h_log, h_eq⟩ := differentCyclotomicFactor_spec v
  rw [h_eq, ← exp_log hA]
  -- Instance search bounds the product `exp (log A) * towerDeg s * √d` factor by factor. The
  -- sum of the exponents is compared with `10 log x` and `12 log x` by `h_log` and
  -- `D.scale_inequalities`.
  exact .of_lower_of_upper (by cases u <;> grind [D.scale_inequalities])

/-- The root discriminant `rd_E = D.rootDisc` of the field `E = D.E` lies in `[x ^ 10, x ^ 12]`. -/
lemma rootDisc_mem_Icc : D.rootDisc ∈ Set.Icc (D.x ^ 10) (D.x ^ 12) := by
  have h_prod : D.rootDisc ^ D.f = ∏ v : D.Φ, v (P.deltaE D.towerExp) :=
    prod_deltaE_eq_rootDiscr_pow.symm
  have h_lower (v : D.Φ) : D.x ^ 10 ≤ v (P.deltaE D.towerExp) := by
    simpa [← exp_nat_mul] using D.hasLogLower_iff.1 (D.hasLogBound_deltaE v false)
  have h_upper (v : D.Φ) : v (P.deltaE D.towerExp) ≤ D.x ^ 12 := by
    simpa [← exp_nat_mul] using le_of_abs_le (D.hasLogUpper_iff.1 (D.hasLogBound_deltaE v true))
  -- Compare `f`-th powers, `f` the number of infinite places.
  constructor
  · refine le_of_pow_le_pow_left₀ (ne D.f) (rootDiscr_pos D.E).le ?_
    grw [h_prod, ← h_lower, prod_const, card_univ]
  · refine le_of_pow_le_pow_left₀ (ne D.f) (by positivity) ?_
    grw [h_prod, h_upper, prod_const, card_univ]

/-- The root discriminant of `E` has the upper exponent `12 log x` (`u = true`) and the lower
exponent `10 log x` (`u = false`), where `log x = D.logX`. -/
instance hasLogBound_rootDisc (u : Bool) :
    D.HasLogBound u D.rootDisc ((if u then 12 else 10) * D.logX) :=
  .of_mem_Icc (D.x ^ 10) (D.x ^ 12) D.rootDisc_mem_Icc (by cases u <;> simp)

end AdmissibleData

end
end

end Field

section Weights

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

section Weights

open Real Set

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P) {j : ℕ} (σ : D.Φ)

end AdmissibleData

end Weights

namespace AdmissibleData

open NumberField Set Nat WeilData Parameters

variable {P : Parameters} (D : AdmissibleData P)

/-- The size of `Ω = exp (γ - Re L'/L(1, χ_K)) * (2 π / rd_E)`: one has `x⁻¹³ ≤ Ω ≤ 1` (upper bound
for `u` true, lower for `u` false). Here `γ` is Euler's constant, `χ_K` is the quadratic character
of `K = ℚ(√-d)` for the prime `d = P.d`, and `rd_E` is the root discriminant of the field
`E = P.E s` of the data, where `s = D.towerExp` is the exponent with `2 ^ s = m ^ 22`. -/
instance {u : Bool} : D.HasLogBound u (P.bigOmega D.towerExp) (if u then 0 else -13 * D.logX) := by
  -- instance search finds `1 ≤ 2 π ≤ exp 6` and `x ^ 10 ≤ rd_E ≤ x ^ 12`; it remains to
  -- compare exponents, and the constants are small against `log x`
  have h_small : |chowlaSelbergConst P.d| + 6 ≤ D.logX := by
    grind [constantBound, Finset.sum_nonneg, D.scale_inequalities]
  unfold bigOmega
  exact .of_lower_of_upper (by grind)

end AdmissibleData

end
end

end Weights
