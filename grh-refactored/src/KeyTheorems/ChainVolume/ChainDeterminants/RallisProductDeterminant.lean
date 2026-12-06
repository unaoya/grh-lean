module

public import AutomorphicTheory.ThetaLift.Chains.RallisDeterminant
public import Foundations.LinearAlgebra.General.MatrixMinors.ScaledGramDeterminant
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.ModulusNormPowers
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists

/-!
# Rallis determinant factors and first-arrow sums

The reference twist fixes the determinant factor. The first-arrow and Rallis
pairings are expressed using the same coset terms.
-/

@[expose] public section

noncomputable section

namespace ThetaLift

open ClassField Finset LinearMap Module NumberFields Real

/-- If the chain and stage Gram pairings have a common Rallis factor, its contribution
cancels from their determinants. The scalar is fixed by the ratio of determinants at the
reference twist. Each stage factor is nonzero by the positive dimension
and injectivity at the reference twist. -/
lemma normDet_sq_eq_baseFactor_mul_prod_of_rallis
    {I U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    {V : I → Type}
    [∀ t, NormedAddCommGroup (V t)] [∀ t, InnerProductSpace ℂ (V t)] [∀ t, Module.Finite ℂ (V t)]
    {m : ℕ} {X : Fin m → Type} {Y : I → Fin m → Type}
    [∀ j, NormedAddCommGroup (X j)] [∀ j, InnerProductSpace ℂ (X j)] [∀ j, Module.Finite ℂ (X j)]
    [∀ t j, NormedAddCommGroup (Y t j)] [∀ t j, InnerProductSpace ℂ (Y t j)]
    [∀ t j, Module.Finite ℂ (Y t j)]
    (f : ∀ t, U →ₗ[ℂ] V t) (fStage : ∀ t j, X j →ₗ[ℂ] Y t j)
    (S : I → ℕ → End ℂ U) (R : I → ∀ j, End ℂ (X j))
    (base : I) {modulusNorm : I → ℕ} {ratio : I → ℝ} {exponent : ℤ}
    {c q : I → ℂ} {a : Fin m → ℂ}
    (h_dim : 0 < finrank ℂ U) (h_dimStage : ∀ i, finrank ℂ (X i) = finrank ℂ U)
    (h_chain : ∀ t x y, inner ℂ (f t x) (f t y) = c t * (q t) ^ m * inner ℂ x (rallisProduct m (S t) y))
    (h_stage : ∀ t i x y, inner ℂ (fStage t i x) (fStage t i y) =
      a i * q t * inner ℂ x (R t i y))
    (h_detStage : ∀ t (i : Fin m), (R t i).det = (S t i).det)
    (h_modulus : ClassField.HasAbsUpToNormPower modulusNorm c ratio exponent)
    (h_modulus_base : modulusNorm base = 1) (h_ratio_base : ratio base = 1)
    (h_ratio : ∀ t, 0 ≤ ratio t)
    (h_inj : Function.Injective (f base)) (h_injStage : ∀ i, Function.Injective (fStage base i)) :
    let C := chainDeterminantFactor Finset.univ (f base) (fStage base)
    0 < C ∧ ∀ t : I, ((f t).normDet : ℂ) ^ 2 =
      ((C * ((modulusNorm t : ℝ) ^ (exponent / 2 : ℝ) * ratio t) : ℝ) : ℂ) ^ finrank ℂ U *
        ∏ i : Fin m, ((fStage t i).normDet : ℂ) ^ 2 := by
  intro C
  obtain ⟨y, hy⟩ := finrank_pos_iff_exists_ne_zero.mp h_dim
  have hc : c base ≠ 0 := by
    intro h
    have h_inner : inner ℂ (f base y) (f base y) = 0 := by rw [h_chain, h, zero_mul, zero_mul]
    exact hy ((map_eq_zero_iff (f base) h_inj).1 (inner_self_eq_zero.1 h_inner))
  have h_abs (t : I) : ‖c t‖ = ‖c base‖ * ((modulusNorm t : ℝ) ^ (exponent / 2 : ℝ) * ratio t) := by
    rw [← ClassField.HasAbsUpToNormPower.norm_div_eq h_modulus h_modulus_base h_ratio_base h_ratio hc t,
      norm_div, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hc)]
  have ha (i : Fin m) : a i ≠ 0 := by
    have h_dim_pos : 0 < finrank ℂ (X i) := (h_dimStage i).symm ▸ h_dim
    obtain ⟨x, hx⟩ := finrank_pos_iff_exists_ne_zero.mp h_dim_pos
    intro h_zero
    have h_inner : inner ℂ (fStage base i x) (fStage base i x) = 0 := by
      rw [h_stage base i x x, h_zero, zero_mul, zero_mul]
    exact hx ((map_eq_zero_iff (fStage base i) (h_injStage i)).1 (inner_self_eq_zero.1 h_inner))
  have ha_prod : ∏ i, a i ≠ 0 := prod_ne_zero_iff.2 fun i _ ↦ ha i
  let gramConstant : ℝ := ‖c base‖ * ‖∏ i, a i‖⁻¹
  have h_positive : 0 < gramConstant :=
    mul_pos (norm_pos_iff.2 hc) (inv_pos.2 (norm_pos_iff.2 ha_prod))
  have h_factorization (t : I) : ((f t).normDet : ℂ) ^ 2 =
      ((gramConstant * ((modulusNorm t : ℝ) ^ (exponent / 2 : ℝ) * ratio t) : ℝ) : ℂ) ^ finrank ℂ U *
        ∏ i : Fin m, ((fStage t i).normDet : ℂ) ^ 2 := by
    have h_gram : (f t).adjoint ∘ₗ f t = (c t * (q t) ^ m) • rallisProduct m (S t) :=
      LinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ by
        rw [comp_apply, adjoint_inner_right, h_chain, LinearMap.smul_apply, inner_smul_right]
    have h_stage_factor (i : Fin m) :
        ((fStage t i).normDet : ℂ) ^ 2 = (a i * q t) ^ finrank ℂ U * (S t i).det := by
      rw [← h_dimStage i, ← h_detStage t i]
      exact MatrixAlgebra.normDet_sq_eq_pow_mul_det_of_inner_eq_smul _ _ (h_stage t i)
    have h_eq := normDet_sq_eq_mul_prod_of_rallis (f t) m (S t) a
      (fun i ↦ ((fStage t i).normDet : ℂ) ^ 2) (c t) (q t) ha_prod h_gram h_stage_factor
    dsimp only [gramConstant]
    rw [mul_right_comm, ← h_abs]
    simpa using congrArg (fun z : ℂ ↦ (‖z‖ : ℂ)) h_eq
  have h_stages : (∏ i : Fin m, (fStage base i).normDet ^ 2) ≠ 0 := by
    exact prod_ne_zero_iff.2 fun i _ ↦
      pow_ne_zero _ (((fStage base i).normDet_ne_zero_tfae.out 5 1).mp (h_injStage i))
  have h_at_base : (f base).normDet ^ 2 =
      gramConstant ^ finrank ℂ U * ∏ i : Fin m, (fStage base i).normDet ^ 2 := by
    have h := h_factorization base
    rw [h_modulus_base, Nat.cast_one, Real.one_rpow, h_ratio_base, one_mul, mul_one] at h
    exact_mod_cast h
  have h_C : C = gramConstant := by
    dsimp [C, chainDeterminantFactor]
    rw [(div_eq_iff h_stages).2 h_at_base, Real.pow_rpow_inv_natCast h_positive.le h_dim.ne']
  exact ⟨h_C.symm ▸ h_positive, fun t ↦ by rw [h_C]; exact h_factorization t⟩

open Multiplicative MatrixAlgebra Subgroup in
/-- The first-arrow pairing and the Rallis pairing are sums of the same coset
terms, with the first-arrow scalar and cardinality in the first sum. -/
structure HasRallisFirstArrowSums {E U W : Type} [Field E] [CMType E]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {level m : ℕ} {F : ℕ → Type}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]
    {Coset : MFoldTwist E level m → Type}
    (sourceOrder : MFoldTwist E level m → ℕ)
    (firstLift : MFoldTwist E level m → ∀ i, W →ₗ[ℂ] F i)
    (incl : U →ₗᵢ[ℂ] W) (S : MFoldTwist E level m → ℕ → End ℂ U)
    (firstFactor : ℕ → ℂ) (matrixCard : MFoldTwist E level m → ℂ)
    (term : ∀ v : MFoldTwist E level m, ℕ → W → U → Coset v → ℂ) : Prop where
  firstArrow_hasSum : ∀ i < m, ∀ v x y,
    HasSum (fun q ↦ firstFactor i * (term v i x y q / matrixCard v))
      (sourceOrder v * inner ℂ (firstLift v i x) (firstLift v i (incl y)))
  rallis_hasSum : ∀ i < m, ∀ v x y,
    HasSum (term v i x y) (inner ℂ x (incl (S v i y)))

end ThetaLift

end
