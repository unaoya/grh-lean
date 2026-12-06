module

public import AutomorphicTheory.ThetaLift.Chains.RallisOperators
public import Foundations.LinearAlgebra.General.MatrixMinors.GramDeterminant
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Gram determinant of a chain with Rallis operators

## Relation to the literature

Source: undetermined. Given the Rallis pairing of the chain, multiplicativity of the
determinant and the individual Rallis formulas cancel the common modulus factor.
-/

@[expose] public section



namespace ThetaLift

open Finset LinearMap Module

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]

/-- The determinant factor at the reference twist is the quotient of the
chain Gram determinant by the product of the stage Gram determinants, raised
to the reciprocal of the source dimension. -/
noncomputable def chainDeterminantFactor {I : Type*} {X Y : I → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, InnerProductSpace ℂ (X i)] [∀ i, Module.Finite ℂ (X i)]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℂ (Y i)]
    (s : Finset I) (u : U →ₗ[ℂ] V) (stage : ∀ i, X i →ₗ[ℂ] Y i) : ℝ :=
  (u.normDet ^ 2 / ∏ i ∈ s, (stage i).normDet ^ 2) ^ ((finrank ℂ U : ℝ)⁻¹)

/-- If the chain pairing is a scalar times the ordered product of the stage
Rallis operators, the determinant is the product of the stage Gram determinants
times the chain scalar divided by the product of the stage scalars, to the source
dimension. The common modulus factor `q` cancels. -/
lemma normDet_sq_eq_mul_prod_of_rallis
    (u : U →ₗ[ℂ] V) (m : ℕ) (S : ℕ → End ℂ U) (a : Fin m → ℂ)
    (v : Fin m → ℂ) (c q : ℂ) (ha : ∏ i, a i ≠ 0)
    (h_chain : u.adjoint ∘ₗ u = (c * q ^ m) • rallisProduct m S)
    (h_stage : ∀ i : Fin m, v i = (a i * q) ^ finrank ℂ U * (S i).det) :
    (u.normDet : ℂ) ^ 2 =
      (c * (∏ i, a i)⁻¹) ^ finrank ℂ U * ∏ i, v i := by
  have h_det : (rallisProduct m S).det = ∏ i : Fin m, (S i).det := by
    simp [rallisProduct, map_list_prod, Function.comp_def, prod_range,
      ← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
  calc
    (u.normDet : ℂ) ^ 2 = (u.adjoint ∘ₗ u).det := by simpa using u.normDet_sq
    _ = (c * q ^ m) ^ finrank ℂ U * ∏ i : Fin m, (S i).det := by
      rw [h_chain, det_smul, h_det]
    _ = (c * (∏ i, a i)⁻¹) ^ finrank ℂ U * ∏ i : Fin m,
        ((a i * q) ^ finrank ℂ U * (S i).det) := by
      simp_rw [prod_mul_distrib, prod_pow, prod_mul_distrib, Fin.prod_const]
      rw [← mul_assoc, ← mul_pow]
      field_simp
    _ = _ := by simp_rw [h_stage]

end ThetaLift
