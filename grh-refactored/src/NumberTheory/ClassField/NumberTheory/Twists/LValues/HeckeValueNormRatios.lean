module

public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange

/-!
# Norm ratios of partial Hecke L-values

The ratios compare a character with its twist, allowing the numerator to omit additional Euler
factors.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction UnitaryGroups Weil

@[expose] public section

namespace ClassField.AutChar

variable {E : Type*} [Field E] [CMType E]

/-- The real quotient `‖(ν * η)⁻¹.L (M ∪ Q) z‖ / ‖ν⁻¹.L M z‖`. Each partial L-function omits the
Euler factors at the specified places and their conjugates. -/
noncomputable def lValueNormRatio (ν η : AutChar E) (M Q : Set (FinPlace E)) (z : ℕ) : ℝ :=
  ‖(ν * η)⁻¹.L (M ∪ Q) z‖ / ‖ν⁻¹.L M z‖

/-- The product of `‖(ν * η)⁻¹.L (M ∪ Q) z‖ / ‖ν⁻¹.L M z‖` over the integers `1 ≤ z ≤ t`. -/
noncomputable def lValueNormRatioProd (ν η : AutChar E) (M Q : Set (FinPlace E)) (t : ℕ) : ℝ :=
  ∏ z ∈ Finset.Icc 1 t, ν.lValueNormRatio η M Q z

/-- At the trivial twist with no additional omitted places, the product of norm ratios is one
when the denominator L-values are nonzero. -/
lemma lValueNormRatioProd_one_empty
    (ν : AutChar E) (M : Set (FinPlace E)) (t : ℕ)
    (h_nonzero : ∀ z ∈ Finset.Icc 1 t, ν⁻¹.L M z ≠ 0) :
    ν.lValueNormRatioProd 1 M ∅ t = 1 := by
  unfold lValueNormRatioProd
  exact Finset.prod_eq_one fun z hz ↦ by simp [lValueNormRatio, h_nonzero z hz]

end ClassField.AutChar
