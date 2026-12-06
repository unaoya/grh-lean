module

public import AutomorphicTheory.ThetaLift.Chains.RallisDeterminant
public import Foundations.LinearAlgebra.General.MatrixMinors.ScaledGramDeterminant
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.ModulusNormPowers
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import KeyTheorems.ChainVolume.SingleLiftVolumeDeterminant
public import AutomorphicTheory.ThetaLift.Chains.RallisPairing
public import AutomorphicTheory.ThetaLift.Chains.RallisTerminalLevel
public import AutomorphicTheory.ThetaLift.Chains.LastLevelIndex
public import AutomorphicTheory.AutomorphicForm.General.BlockResidueLevel
public import AutomorphicTheory.ThetaLift.DescentPair.ComparisonOperator
public import AutomorphicTheory.ThetaLift.DescentPair.FamilyTransport
public import KeyTheorems.ChainVolume.ChainDeterminants.ChainGramForms
public import KeyTheorems.ChainVolume.ChainDeterminants.GridTriangleModuli
public import KeyTheorems.ChainVolume.ChainDeterminants.RallisHeckeOperator
public import KeyTheorems.ChainVolume.ChainVolumeBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TrivialTwist
public import NumberTheory.ClassField.NumberTheory.Twists.TwistPowers

/-!
# Rallis determinant factors and first-arrow sums

The reference twist fixes the determinant factor. The first-arrow and Rallis
pairings are expressed using the same coset terms.
-/

@[expose] public section

open GoodTwists


open ThetaLift

open Selmer

open ThetaLift.Exchange

open Exchange

open ThetaLift.Rows

open Rows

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

section

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

open Exchange

noncomputable section

namespace ThetaLift

open Finset LinearMap Module Real

/-- The product of the ratios over pairs of distinct stages is one at the trivial twist
and is nonnegative at every twist when the critical pairs are ramified.
Formerly `AdmissibleData.chainDeterminant_eq_pow_mul_prod_liftDeterminant_of_target_ne_zero`
checked these facts using the standard quotient characters. -/
private lemma quotientRatio_prod_one_and_nonneg
    {E : Type} [Field E] [CMType E] {levelModulus m t : ℕ}
    {allowed : Set (FinPlace E)} {weightUpper : ℝ}
    (liftCharacter : ℕ → AutChar E) (pairs : Set.Icc 1 m → CriticalPair E allowed t weightUpper)
    (h_allowed : allowed.Finite)
    (h_char : ∀ n i, (pairs n).character = liftCharacter (i + n.val) / liftCharacter i)
    (h_z : ∀ n, (pairs n).z = t) (h_ram : ∀ n, (pairs n).IsRamified) :
    let F (ϑ : MFoldTwist E levelModulus m) :=
      ∏ i ∈ Ioc 0 m, ∏ j ∈ Ioc i m, quotientRatio liftCharacter allowed t i j ϑ
    F 1 = 1 ∧ ∀ ϑ, 0 ≤ F ϑ := by
  intro F
  have h_pair {ij : Σ _ : ℕ, ℕ} (hij : ij ∈ (Ioc 0 m).sigma fun i : ℕ ↦ Ioc i m) :=
    isRamifiedRatio_of_mem_sigma (levelModulus := levelModulus) liftCharacter pairs h_char h_z h_ram hij
  constructor
  · dsimp only [F]
    rw [Finset.prod_sigma']
    exact prod_eq_one fun ij hij ↦ (h_pair hij).apply_one h_allowed
  · intro ϑ
    dsimp only [F]
    rw [Finset.prod_sigma']
    exact prod_nonneg fun ij hij ↦ (h_pair hij).nonneg ϑ

open Multiplicative MatrixAlgebra Subgroup in
/-- The first-arrow Rallis series give the Gram pairings of the weighted
triangle. Passing to the last level cancels the ratio of group orders and
separates the fixed factor from the factor of the twist. -/
private theorem exists_inner_chain_eq_of_rallis
    {E U V R T : Type} [Field E] [CMType E] [WeilData E]
    [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {level m blockRank : ℕ} {F : ℕ → ℕ → Type}
    [∀ i n, NormedAddCommGroup (F i n)] [∀ i n, InnerProductSpace ℂ (F i n)]
    {Z : MFoldTwist E level m → Type}
    [∀ ϑ, NormedAddCommGroup (Z ϑ)] [∀ ϑ, InnerProductSpace ℂ (Z ϑ)]
    {w : MFoldTwist E level m → ℕ → ℕ} [∀ ϑ i, NeZero (w ϑ i)]
    {a : (ϑ : MFoldTwist E level m) → ∀ i n, F i n →ₗ[ℂ] F i (n + 1)}
    {d : (ϑ : MFoldTwist E level m) → ∀ i n, F i (n + 1) →ₗ[ℂ] F (i + 1) n}
    {j : ∀ i, V →ₗᵢ[ℂ] F i 0}
    {ratio : ℕ → ℕ → MFoldTwist E level m → ℝ}
    (h_triangle : MatrixAlgebra.Exchange.IsTriangle m w a d j)
    (h_moduli : MatrixAlgebra.Exchange.HasSquareModuli m w
      (fun c (b : Multiplicative ℤ × (MFoldTwist E level m → ℝ)) ↦
        ClassField.HasAbsUpToNormPower (fun ϑ : MFoldTwist E level m ↦ ϑ.normQ) c b.2 b.1.toAdd)
      (fun i k ↦ (Multiplicative.ofAdd ((blockRank : ℤ) ^ 2), ratio i k))
      (Multiplicative.ofAdd ((blockRank : ℤ) ^ 2), 1) a d)
    (incl : U →ₗᵢ[ℂ] V) (f : ∀ ϑ, U →ₗ[ℂ] Z ϑ)
    (rallis : MFoldTwist E level m → ℕ → End ℂ U) (C : ℕ → ℂ)
    (matrixCard : MFoldTwist E level m → ℂ)
    {Coset : MFoldTwist E level m → Type}
    (term : ∀ ϑ : MFoldTwist E level m, ℕ → V → U → Coset ϑ → ℂ)
    (h_sums : HasRallisFirstArrowSums (fun v ↦ w v 0)
      (fun v i ↦ (a v i 0).comp (j i).toLinearMap) incl rallis C matrixCard term)
    (O₀ : DescentPair E R (R ⊕ T)) [IsEmpty O₀.TwistIndex]
    (O : MFoldTwist E level m → DescentPair E R (R ⊕ T))
    (e : ∀ ϑ, O₀.ChosenIndex ≃ (O ϑ).ChosenIndex)
    (weylCard : ℕ) (chosenFactor : ℂ)
    (h_level : HasRallisTerminalLevel O₀ O e w matrixCard chosenFactor)
    (h_inner : ∀ (ϑ : MFoldTwist E level m) (x y : U),
      inner ℂ (f ϑ x) (f ϑ y) =
        (stdLevelIndex (blockParabolicLevel (O ϑ).placeAt (blockNumber (R := R) (T := T) m)) : ℂ) *
        weylCard * inner ℂ (MatrixAlgebra.Exchange.weightedChain w a ϑ 0 m (j 0 (incl x)))
          (MatrixAlgebra.Exchange.weightedChain w a ϑ 0 m (j 0 (incl y)))) :
    ∃ c : MFoldTwist E level m → ℂ,
      ClassField.HasAbsUpToNormPower (fun ϑ : MFoldTwist E level m ↦ ϑ.normQ) c
        (∏ i ∈ Ioc 0 m, ∏ k ∈ Ioc i m, ratio i k)
        (chainModulusExponent m blockRank (lastLevelIndexExponent R T m)) ∧
      ∀ (ϑ : MFoldTwist E level m) (x y : U), inner ℂ (f ϑ x) (f ϑ y) =
        c ϑ * (O ϑ).twistFactor ^ m * inner ℂ x (rallisProduct m (rallis ϑ) y) := by
  let index (ϑ : MFoldTwist E level m) : ℂ :=
    stdLevelIndex (blockParabolicLevel (O ϑ).placeAt (blockNumber (R := R) (T := T) m))
  let modulus (ϑ : MFoldTwist E level m) := (O ϑ).levelModulus 0
  let levelExponent := lastLevelIndexExponent R T m
  let indexFixed := lastLevelIndexConstant O₀ m
  have index_eq (ϑ : MFoldTwist E level m) : index ϑ =
      indexFixed * Nat.card (modulus ϑ).ResidueRing ^ levelExponent * (O ϑ).gramFactor ^ m * w ϑ m /
        (w ϑ 0 * (w ϑ 1 : ℂ) ^ m) := by
    obtain ⟨hw₀, hw₁, hwₘ⟩ := h_level.groupOrders ϑ
    simpa only [index, modulus, levelExponent, indexFixed, hw₀, hw₁, hwₘ, Fintype.card_eq_nat_card] using
      lastLevelIndex_eq_of_firstBlock O₀ (O ϑ) m (e ϑ) (h_level.chosenPlace_eq ϑ)
        h_level.initial_incl (h_level.twisted_incl ϑ)
  have h_first_gram (i : ℕ) (hi : i < m) (ϑ : MFoldTwist E level m) (x : V) (y : U) :
      w ϑ 0 * inner ℂ (a ϑ i 0 (j i x)) (a ϑ i 0 (j i (incl y))) =
        C i * inner ℂ x (incl (((matrixCard ϑ)⁻¹ • rallis ϑ i) y)) := by
    simpa only [div_eq_inv_mul, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
      LinearMap.smul_apply, map_smul, inner_smul_right] using
      (h_sums.firstArrow_hasSum i hi ϑ x y).unique
        (((h_sums.rallis_hasSum i hi ϑ x y).div_const (matrixCard ϑ)).mul_left (C i))
  obtain ⟨κ, hκ, h_weighted⟩ := h_triangle.exists_inner_weightedChain_eq_rallisProduct h_moduli
    incl.toLinearMap matrixCard rallis (fun i ↦ ⟨‖C i‖ ^ 2, by simp⟩) h_first_gram
  have h_squares : ClassField.HasAbsUpToNormPower (fun ϑ : MFoldTwist E level m ↦ ϑ.normQ) κ
      (∏ i ∈ Ioc 0 m, ∏ k ∈ Ioc i m, ratio i k)
      ((m.choose 2 : ℤ) * ((blockRank : ℤ) ^ 2 + (blockRank : ℤ) ^ 2)) := by
    simp only [Prod.fst_prod, Prod.snd_prod, Prod.fst_mul, Prod.snd_mul, toAdd_prod,
      toAdd_mul, toAdd_ofAdd, one_mul] at hκ
    rw [sum_sigma', sum_const, AdmissibleData.card_sigma_Ioc, nsmul_eq_mul] at hκ
    exact hκ
  let fixed : ℂ := weylCard * indexFixed * chosenFactor ^ m
  let indexFactor (ϑ : MFoldTwist E level m) : ℂ := chainGramIndexFactor fixed (modulus ϑ) levelExponent
  have h_index_factor : ClassField.HasAbsUpToNormPower
      (fun ϑ : MFoldTwist E level m ↦ ϑ.normQ) indexFactor 1 (levelExponent * 2) :=
    ClassField.HasAbsUpToNormPower.of_norm_sq_eq_mul_card_zpow modulus _ 1
      (fun ϑ ↦ by simpa only [Fintype.card_eq_nat_card, one_mul] using h_level.residueCard_eq ϑ)
      (‖fixed‖ ^ 2) (levelExponent * 2)
      fun ϑ ↦ by simp [indexFactor, chainGramIndexFactor, mul_pow, zpow_mul]
  refine ⟨κ * indexFactor, ?_, fun ϑ x y ↦ ?_⟩
  · simpa only [chainModulusExponent, mul_one] using
      ClassField.HasAbsUpToNormPower.mul_twistNorm h_squares h_index_factor
  have h_scale := levelIndex_mul_weightedChainGramFactor m
    (mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne (w ϑ 0)))
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne (w ϑ 1)))))
    (Nat.cast_ne_zero.2 (NeZero.ne (w ϑ m))) (index_eq ϑ) (h_level.gramFactor_div_eq ϑ)
    (κ := κ ϑ)
  simp only [LinearIsometry.coe_toLinearMap] at h_weighted
  rw [h_inner, h_weighted, incl.inner_map_map]
  calc
    _ = (index ϑ * (κ ϑ * (w ϑ 0 * (w ϑ 1 : ℂ) ^ m / w ϑ m) / (matrixCard ϑ) ^ m)) *
        weylCard * inner ℂ x (rallisProduct m (rallis ϑ) y) := by
      dsimp only [index]
      ac_rfl
    _ = _ := by
      rw [h_scale]
      simp only [Pi.mul_apply, indexFactor, chainGramIndexFactor, fixed]
      ac_rfl

open Module LinearMap Multiplicative MatrixAlgebra Subgroup _root_.Exchange in
/-- The normalized reciprocal times the squared chain determinant is independent
of the twist when the chain and its stages have compatible Rallis Gram pairings.
The chain Gram factor has the given modulus exponent and quotient ratios. -/
private lemma normalizedChainVolumeReciprocal_mul_normDet_sq_eq_of_gram_pairings
    {E V : Type} [Field E] [CMType E] [WeilData E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    {level m t k pointUpper : ℕ} {e : ℤ} {weightUpper : ℝ}
    {X : ↥(Icc 1 m) → Type}
    {Y : MFoldTwist E level m → ↥(Icc 1 m) → Type}
    {Z : MFoldTwist E level m → Type}
    [∀ j, NormedAddCommGroup (X j)] [∀ j, InnerProductSpace ℂ (X j)] [∀ j, Module.Finite ℂ (X j)]
    [∀ v j, NormedAddCommGroup (Y v j)] [∀ v j, InnerProductSpace ℂ (Y v j)] [∀ v j, Module.Finite ℂ (Y v j)]
    [∀ v, NormedAddCommGroup (Z v)] [∀ v, InnerProductSpace ℂ (Z v)] [∀ v, Module.Finite ℂ (Z v)]
    (M : Set (FinPlace E)) (χ : ℕ → AutChar E)
    (Θ : ∀ v, V →ₗ[ℂ] Z v) (lift : ∀ v j, X j →ₗ[ℂ] Y v j)
    (T : ∀ v j, End ℂ (Y v j))
    (pairs : ↥(Icc 1 m) → Option ℤˣ → CriticalPair E M pointUpper weightUpper)
    (G : ↥(Icc 1 m) → ↥(heckeMainIndices m k) → ClassField.Twist E level → ℂ)
    (A : ∀ j, End ℂ (X j))
    (R : MFoldTwist E level m → ∀ i : Fin m, End ℂ (X ⟨i + 1, mem_Icc.2 ⟨Nat.succ_le_succ (Nat.zero_le _), i.isLt⟩⟩))
    (S : MFoldTwist E level m → ℕ → End ℂ V)
    {a : Fin m → ℂ}
    (h_dim : 0 < finrank ℂ V) (h_dimStage : ∀ j, finrank ℂ (X j) = finrank ℂ V)
    {c q : MFoldTwist E level m → ℂ}
    (h_gram : ∀ w x y, inner ℂ (Θ w x) (Θ w y) = c w * (q w) ^ m * inner ℂ x (rallisProduct m (S w) y))
    (h_modulus : ClassField.HasAbsUpToNormPower (fun w : MFoldTwist E level m ↦ w.normQ) c
      (∏ i ∈ Ioc 0 m, ∏ j ∈ Ioc i m, quotientRatio χ M t i j) e)
    (h_inj : ∀ w, Function.Injective (Θ w))
    (h_rallisStage : ∀ w (i : Fin m),
      let j : ↥(Icc 1 m) := ⟨i + 1, mem_Icc.2 ⟨Nat.succ_le_succ (Nat.zero_le _), i.isLt⟩⟩
      ∀ x y, inner ℂ (lift w j x) (lift w j y) = a i * q w * inner ℂ x (R w i y))
    (h_det : ∀ w (i : Fin m), (R w i).det = (S w i).det)
    (quotients : Set.Icc 1 m → CriticalPair E M t weightUpper)
    (h_quotientChar : ∀ n i, (quotients n).character = χ (i + n.val) / χ i)
    (h_quotientZ : ∀ n, (quotients n).z = t)
    (h_quotientRam : ∀ n, (quotients n).IsRamified)
    (h_points : ∀ j i, (pairs j i).z = i.elim (mainPairPoint m k) (signPoint m))
    (h_finite : M.Finite) (h_disjoint : ∀ v : MFoldTwist E level m, Disjoint M (v.Q : Set (FinPlace E)))
    (hG : ∀ j i (v : MFoldTwist E level m),
      G j i (v.powTwist ⟨j.1, mem_Icc.1 j.2⟩) * ((pairs j none).lowerPoint i).ratio (v.powTwist ⟨j.1, mem_Icc.1 j.2⟩).toTameChar = G j i 1)
    (h_lift_inj : ∀ v j, Function.Injective (lift v j))
    (h_pairing : ∀ (v : MFoldTwist E level m) j,
      let base : ℂ := ∏ i : Option ℤˣ, (lValueProd M (pairs j i).character⁻¹ (pairs j i).z : ℝ)
      let twisted : ℂ := ∏ i : Option ℤˣ, (lValueProd (M ∪ v.Q)
        ((pairs j i).character * (v.powTwist ⟨j.1, mem_Icc.1 j.2⟩).toAutChar ^ (i.getD 1 : ℤ))⁻¹ (pairs j i).z : ℝ)
      ∀ x y, inner ℂ (lift v j x) (T v j (lift v j y)) = twisted / base * inner ℂ x (A j y))
    (v v₀ : MFoldTwist E level m) :
    let H (w : MFoldTwist E level m) (j : ↥(Icc 1 m)) :=
      LiftHeckeFactors.ofSignedCriticalPairs (pairs j) (fun i ↦ G j i (w.powTwist ⟨j.1, mem_Icc.1 j.2⟩))
        (lowerExchangeRatioIndices m)
    normalizedChainVolumeReciprocal V v.toAutChar M v.Q χ t e (lift v) (T v) (H v) *
        ((Θ v).normDet : ℂ) ^ 2 =
      normalizedChainVolumeReciprocal V v₀.toAutChar M v₀.Q χ t e (lift v₀) (T v₀) (H v₀) *
        ((Θ v₀).normDet : ℂ) ^ 2 := by
  intro H
  let K (j : ↥(Icc 1 m)) : ℂ :=
    (A j).det * (∏ i ∈ (heckeMainIndices m k).attach, G j i 1) ^ (2 * finrank ℂ (X j))
  let stage (i : Fin m) : ↥(Icc 1 m) := ⟨i + 1, mem_Icc.2 ⟨Nat.succ_le_succ (Nat.zero_le _), i.isLt⟩⟩
  let stageEquiv : Fin m ≃ ↥(Icc 1 m) :=
    { toFun := stage
      invFun := fun j ↦ ⟨j.val - 1, by
        have hj := mem_Icc.1 j.prop
        omega⟩
      left_inv := fun i ↦ Fin.ext (by simp [stage])
      right_inv := fun j ↦ Subtype.ext (by
        have hj := mem_Icc.1 j.prop
        dsimp [stage]
        omega) }
  obtain ⟨h_ratioOne, h_ratioNonneg⟩ := quotientRatio_prod_one_and_nonneg (levelModulus := level)
    χ quotients h_finite h_quotientChar h_quotientZ h_quotientRam
  obtain ⟨_, h_factorization⟩ := normDet_sq_eq_baseFactor_mul_prod_of_rallis
    Θ (fun w i ↦ lift w (stage i)) S R 1 h_dim (fun i ↦ h_dimStage (stage i))
    h_gram h_rallisStage h_det h_modulus
    (by simp [ClassField.toAutChar_one_and_toTwist_one_and_Q_one
      (E := E) (levelModulus := level) (m := m)])
    (by simpa only [Finset.prod_apply] using h_ratioOne)
    (fun w ↦ by simpa only [Finset.prod_apply] using h_ratioNonneg w)
    (h_inj 1) (fun i ↦ h_lift_inj 1 (stage i))
  let C := chainDeterminantFactor Finset.univ (Θ 1) (fun i ↦ lift 1 (stage i))
  let qNorm (w : MFoldTwist E level m) : ℂ := chainNormQRatioFactor m t e w.toAutChar M w.Q χ
  let reciprocal (w : MFoldTwist E level m) (j : ↥(Icc 1 m)) :=
    normalizedLiftVolumeReciprocal (lift w j) (T w j) (w.toAutChar ^ j.1) M w.Q (H w j)
  let stageDet (w : MFoldTwist E level m) (j : ↥(Icc 1 m)) : ℂ := ((lift w j).normDet : ℂ) ^ 2
  let Vdet (w : MFoldTwist E level m) : ℂ := ((Θ w).normDet : ℂ) ^ 2
  have h_factors (w : MFoldTwist E level m) :
      Vdet w = ((C : ℂ) * qNorm w) ^ finrank ℂ V * ∏ j ∈ (Icc 1 m).attach, stageDet w j := by
    have h_reindex := Fintype.prod_equiv stageEquiv (fun i ↦ stageDet w (stage i)) (stageDet w)
      (fun _ ↦ rfl)
    rw [Finset.attach_eq_univ, ← h_reindex]
    simpa only [Vdet, C, qNorm, stageDet, chainNormQRatioFactor, quotientRatio,
      MFoldTwist.toAutChar, TameChar.pow_Q, TameChar.pow_toAutChar, TameChar.normQ,
      Complex.ofReal_mul, Finset.prod_apply] using h_factorization w
  have h_ne (w : MFoldTwist E level m) : Vdet w ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (((Θ w).normDet_ne_zero_tfae.out 5 1).mp (h_inj w)))
  have h_residue : (∏ᶠ w ∈ M, FinPlace.q w) ≠ 0 := by
    rw [← h_finite.coe_toFinset, finprod_mem_coe_finset]
    exact prod_ne_zero_iff.2 fun w _ ↦ w.q_ne_zero
  have h_base (j : ↥(Icc 1 m)) :
      (∏ i : Option ℤˣ, (lValueProd M (pairs j i).character⁻¹ (pairs j i).z : ℝ) : ℂ) ≠ 0 := by
    refine prod_ne_zero_iff.2 fun i _ ↦ Complex.ofReal_ne_zero.mpr ?_
    let p := pairs j i
    unfold lValueProd
    refine mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 h_residue)) ?_
    refine prod_ne_zero_iff.2 fun z hz ↦ pow_ne_zero _ (norm_ne_zero_iff.2 ?_)
    exact p.hasWeight.inv.L_ne_zero h_finite (neg_ne_zero.2 p.neg_negWeight_ne_zero)
      (by exact_mod_cast (mem_Icc.1 hz).1)
  refine Finset.inv_pow_mul_prod_mul_eq_of_factorization (Icc 1 m).attach
    (C : ℂ) (finrank ℂ V) qNorm Vdet reciprocal stageDet K h_factors h_ne (fun w j _ ↦ ?_) v v₀
  exact ThetaLift.normalizedLiftVolumeReciprocal_mul_normDet_sq (pairs j) (h_points j)
    (w.powTwist ⟨j.1, mem_Icc.1 j.2⟩) h_finite (h_disjoint w) (G j) (fun i ↦ hG j i w)
    (lift w j) (h_lift_inj w j) (T w j) (A j) (h_base j) (h_pairing w j)

open Module LinearMap Multiplicative MatrixAlgebra Subgroup _root_.Exchange in
/-- The product of the normalized chain reciprocal and the chain Gram determinant
is independent of the twist. The inter-stage factor in the chain determinant and
the factors at each lift cancel separately. Use the signed critical pairs
and the comparison pairing to establish the cancellation at each lift.
The first-arrow Rallis series and the terminal-level pairing give the chain
Gram form, which supplies the factorization of the full chain determinant. -/
private lemma normalizedChainVolumeReciprocal_mul_normDet_sq_eq
    {E V W Row Tail : Type} [Field E] [CMType E] [WeilData E]
    [Fintype Row] [DecidableEq Row] [Fintype Tail] [DecidableEq Tail]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    {level m t k pointUpper : ℕ} {weightUpper : ℝ}
    {X : ↥(Icc 1 m) → Type}
    {Y : MFoldTwist E level m → ↥(Icc 1 m) → Type}
    {Z : MFoldTwist E level m → Type}
    [∀ j, NormedAddCommGroup (X j)] [∀ j, InnerProductSpace ℂ (X j)] [∀ j, Module.Finite ℂ (X j)]
    [∀ v j, NormedAddCommGroup (Y v j)] [∀ v j, InnerProductSpace ℂ (Y v j)] [∀ v j, Module.Finite ℂ (Y v j)]
    [∀ v, NormedAddCommGroup (Z v)] [∀ v, InnerProductSpace ℂ (Z v)] [∀ v, Module.Finite ℂ (Z v)]
    (M : Set (FinPlace E)) (χ : ℕ → AutChar E)
    (Θ : ∀ v, V →ₗ[ℂ] Z v) (lift : ∀ v j, X j →ₗ[ℂ] Y v j)
    (T : ∀ v j, End ℂ (Y v j))
    (pairs : ↥(Icc 1 m) → Option ℤˣ → CriticalPair E M pointUpper weightUpper)
    (G : ↥(Icc 1 m) → ↥(heckeMainIndices m k) → ClassField.Twist E level → ℂ)
    (A : ∀ j, End ℂ (X j))
    (R : MFoldTwist E level m → ∀ i : Fin m, End ℂ (X ⟨i + 1, mem_Icc.2 ⟨Nat.succ_le_succ (Nat.zero_le _), i.isLt⟩⟩))
    (S : MFoldTwist E level m → ℕ → End ℂ V)
    {a : Fin m → ℂ}
    {F : ℕ → ℕ → Type}
    [∀ i n, NormedAddCommGroup (F i n)] [∀ i n, InnerProductSpace ℂ (F i n)]
    {order : MFoldTwist E level m → ℕ → ℕ} [∀ ϑ i, NeZero (order ϑ i)]
    {up : (ϑ : MFoldTwist E level m) → ∀ i n, F i n →ₗ[ℂ] F i (n + 1)}
    {down : (ϑ : MFoldTwist E level m) → ∀ i n, F i (n + 1) →ₗ[ℂ] F (i + 1) n}
    {embed : ∀ i, W →ₗᵢ[ℂ] F i 0}
    (h_triangle : MatrixAlgebra.Exchange.IsTriangle m order up down embed)
    (h_moduli : MatrixAlgebra.Exchange.HasSquareModuli m order
      (fun c (b : Multiplicative ℤ × (MFoldTwist E level m → ℝ)) ↦
        ClassField.HasAbsUpToNormPower (fun ϑ : MFoldTwist E level m ↦ ϑ.normQ) c b.2 b.1.toAdd)
      (fun i k ↦ (Multiplicative.ofAdd ((t : ℤ) ^ 2), quotientRatio χ M t i k))
      (Multiplicative.ofAdd ((t : ℤ) ^ 2), 1) up down)
    (incl : V →ₗᵢ[ℂ] W) (firstFactor : ℕ → ℂ)
    (matrixCard : MFoldTwist E level m → ℂ)
    {Coset : MFoldTwist E level m → Type}
    (term : ∀ ϑ : MFoldTwist E level m, ℕ → W → V → Coset ϑ → ℂ)
    (h_sums : HasRallisFirstArrowSums (fun v ↦ order v 0)
      (fun v i ↦ (up v i 0).comp (embed i).toLinearMap) incl S firstFactor matrixCard term)
    (O₀ : DescentPair E Row (Row ⊕ Tail)) [IsEmpty O₀.TwistIndex]
    (O : MFoldTwist E level m → DescentPair E Row (Row ⊕ Tail))
    (chosenIndexEquiv : ∀ ϑ, O₀.ChosenIndex ≃ (O ϑ).ChosenIndex)
    (weylCard : ℕ) (chosenFactor : ℂ)
    (h_level : HasRallisTerminalLevel O₀ O chosenIndexEquiv order matrixCard chosenFactor)
    (h_inner : ∀ (ϑ : MFoldTwist E level m) (x y : V),
      inner ℂ (Θ ϑ x) (Θ ϑ y) =
        (stdLevelIndex (blockParabolicLevel (O ϑ).placeAt (blockNumber (R := Row) (T := Tail) m)) : ℂ) *
        weylCard * inner ℂ (MatrixAlgebra.Exchange.weightedChain order up ϑ 0 m (embed 0 (incl x)))
          (MatrixAlgebra.Exchange.weightedChain order up ϑ 0 m (embed 0 (incl y))))
    (h_dim : 0 < finrank ℂ V) (h_dimStage : ∀ j, finrank ℂ (X j) = finrank ℂ V)
    (h_rallisStage : ∀ w (i : Fin m),
      let j : ↥(Icc 1 m) := ⟨i + 1, mem_Icc.2 ⟨Nat.succ_le_succ (Nat.zero_le _), i.isLt⟩⟩
      ∀ x y, inner ℂ (lift w j x) (lift w j y) = a i * (O w).twistFactor * inner ℂ x (R w i y))
    (h_det : ∀ w (i : Fin m), (R w i).det = (S w i).det)
    (quotients : Set.Icc 1 m → CriticalPair E M t weightUpper)
    (h_quotientChar : ∀ n i, (quotients n).character = χ (i + n.val) / χ i)
    (h_quotientZ : ∀ n, (quotients n).z = t)
    (h_quotientRam : ∀ n, (quotients n).IsRamified)
    (h_points : ∀ j i, (pairs j i).z = i.elim (mainPairPoint m k) (signPoint m))
    (h_finite : M.Finite) (h_disjoint : ∀ v : MFoldTwist E level m, Disjoint M (v.Q : Set (FinPlace E)))
    (hG : ∀ j i (v : MFoldTwist E level m),
      G j i (v.powTwist ⟨j.1, mem_Icc.1 j.2⟩) * ((pairs j none).lowerPoint i).ratio (v.powTwist ⟨j.1, mem_Icc.1 j.2⟩).toTameChar = G j i 1)
    (h_lift_inj : ∀ v j, Function.Injective (lift v j))
    (h_pairing : ∀ (v : MFoldTwist E level m) j,
      let base : ℂ := ∏ i : Option ℤˣ, (lValueProd M (pairs j i).character⁻¹ (pairs j i).z : ℝ)
      let twisted : ℂ := ∏ i : Option ℤˣ, (lValueProd (M ∪ v.Q)
        ((pairs j i).character * (v.powTwist ⟨j.1, mem_Icc.1 j.2⟩).toAutChar ^ (i.getD 1 : ℤ))⁻¹ (pairs j i).z : ℝ)
      ∀ x y, inner ℂ (lift v j x) (T v j (lift v j y)) = twisted / base * inner ℂ x (A j y))
    (v v₀ : MFoldTwist E level m) :
    let H (w : MFoldTwist E level m) (j : ↥(Icc 1 m)) :=
      LiftHeckeFactors.ofSignedCriticalPairs (pairs j) (fun i ↦ G j i (w.powTwist ⟨j.1, mem_Icc.1 j.2⟩))
        (lowerExchangeRatioIndices m)
    let e := chainModulusExponent m t (lastLevelIndexExponent Row Tail m)
    normalizedChainVolumeReciprocal V v.toAutChar M v.Q χ t e (lift v) (T v) (H v) *
        ((Θ v).normDet : ℂ) ^ 2 =
      normalizedChainVolumeReciprocal V v₀.toAutChar M v₀.Q χ t e (lift v₀) (T v₀) (H v₀) *
        ((Θ v₀).normDet : ℂ) ^ 2 := by
  intro H e
  by_cases h_weyl : weylCard = 0
  · have h_zero (w : MFoldTwist E level m) : Θ w = 0 := by
      ext x
      have h := h_inner w x x
      rw [h_weyl, Nat.cast_zero, mul_zero, zero_mul] at h
      exact (inner_self_eq_zero (𝕜 := ℂ)).1 h
    simp [h_zero, LinearMap.normDet_zero, h_dim.ne']
  have h_inj (w : MFoldTwist E level m) : Function.Injective (Θ w) := by
    have h_const :
        (stdLevelIndex (blockParabolicLevel (O w).placeAt (blockNumber (R := Row) (T := Tail) m)) :
          ℂ) * weylCard ≠ 0 := by
      simp [relIndex_ne_zero_of_isLevel, -Fintype.card_pi, h_weyl]
    exact h_triangle.injective_of_inner_eq_mul_weightedChain_of_isometry
      (t := w) (i := 0) (n := m) (by simp) incl (Θ w) h_const (fun x ↦ h_inner w x x)
  obtain ⟨c, h_modulus, h_gram⟩ := exists_inner_chain_eq_of_rallis
    (E := E) (U := V) (V := W) (R := Row) (T := Tail) (level := level) (m := m) (blockRank := t)
    (F := F) (Z := Z) (w := order) (a := up) (d := down) (j := embed) (ratio := quotientRatio χ M t)
    h_triangle h_moduli incl Θ S firstFactor matrixCard (Coset := Coset) term h_sums
    O₀ O chosenIndexEquiv weylCard chosenFactor h_level h_inner
  exact normalizedChainVolumeReciprocal_mul_normDet_sq_eq_of_gram_pairings
    M χ Θ lift T pairs G A R S h_dim h_dimStage h_gram h_modulus h_inj h_rallisStage h_det
    quotients h_quotientChar h_quotientZ h_quotientRam h_points h_finite h_disjoint hG h_lift_inj
    h_pairing v v₀

open Multiplicative MatrixAlgebra Subgroup LevelPlaces.LevelForm ProductFormula _root_.Exchange in
open scoped ComplexOrder in
/-- The normalized reciprocal times the squared volume determinant is constant
over twists. The reciprocal at the trivial twist is nonzero and has an
archimedean bound. At each chosen good twist it has a bound at its finite prime.
The first-arrow sums and terminal level give the chain Gram identity. -/
theorem exists_normalizedChainVolumeReciprocal_of_rallis
    {E V W Row Tail : Type} [Field E] [CMType E] [WeilData E]
    [Fintype Row] [DecidableEq Row] [Fintype Tail] [DecidableEq Tail]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    {level m t k : ℕ} {weightUpper : ℝ}
    {X : ↥(Icc 1 m) → Type}
    {Z : MFoldTwist E level m → Type}
    [∀ j, NormedAddCommGroup (X j)] [∀ j, InnerProductSpace ℂ (X j)] [∀ j, Module.Finite ℂ (X j)]
    [∀ v, NormedAddCommGroup (Z v)] [∀ v, InnerProductSpace ℂ (Z v)] [∀ v, Module.Finite ℂ (Z v)]
    (M : Set (FinPlace E)) (χ : ℕ → AutChar E)
    (Θ : ∀ v, V →ₗ[ℂ] Z v)
    (stageSpace : MFoldTwist E level m → ↥(Icc 1 m) → DescentPair E Row (Row ⊕ Tail))
    (lift : ∀ v j, X j →ₗ[ℂ] (stageSpace v j).FormV)
    (T : ∀ v j, End ℂ (stageSpace v j).FormV)
    (pairs : ↥(Icc 1 m) → Option ℤˣ → CriticalPair E M t weightUpper)
    (G : ↥(Icc 1 m) → ↥(heckeMainIndices m k) → ClassField.Twist E level → ℂ)
    (R : MFoldTwist E level m → ∀ i : Fin m, End ℂ (X ⟨i + 1, mem_Icc.2 ⟨Nat.succ_le_succ (Nat.zero_le _), i.isLt⟩⟩))
    (S : MFoldTwist E level m → ℕ → End ℂ V)
    {a : Fin m → ℂ}
    {F : ℕ → ℕ → Type}
    [∀ i n, NormedAddCommGroup (F i n)] [∀ i n, InnerProductSpace ℂ (F i n)]
    {order : MFoldTwist E level m → ℕ → ℕ} [∀ ϑ i, NeZero (order ϑ i)]
    {up : (ϑ : MFoldTwist E level m) → ∀ i n, F i n →ₗ[ℂ] F i (n + 1)}
    {down : (ϑ : MFoldTwist E level m) → ∀ i n, F i (n + 1) →ₗ[ℂ] F (i + 1) n}
    {embed : ∀ i, W →ₗᵢ[ℂ] F i 0}
    (h_triangle : MatrixAlgebra.Exchange.IsTriangle m order up down embed)
    (h_moduli : MatrixAlgebra.Exchange.HasSquareModuli m order
      (fun c (b : Multiplicative ℤ × (MFoldTwist E level m → ℝ)) ↦
        ClassField.HasAbsUpToNormPower (fun ϑ : MFoldTwist E level m ↦ ϑ.normQ) c b.2 b.1.toAdd)
      (fun i k ↦ (Multiplicative.ofAdd ((t : ℤ) ^ 2), quotientRatio χ M t i k))
      (Multiplicative.ofAdd ((t : ℤ) ^ 2), 1) up down)
    (incl : V →ₗᵢ[ℂ] W) (firstFactor : ℕ → ℂ)
    (matrixCard : MFoldTwist E level m → ℂ)
    {Coset : MFoldTwist E level m → Type}
    (term : ∀ ϑ : MFoldTwist E level m, ℕ → W → V → Coset ϑ → ℂ)
    (h_sums : HasRallisFirstArrowSums (fun v ↦ order v 0)
      (fun v i ↦ (up v i 0).comp (embed i).toLinearMap) incl S firstFactor matrixCard term)
    (O₀ : DescentPair E Row (Row ⊕ Tail)) [IsEmpty O₀.TwistIndex]
    (O : MFoldTwist E level m → DescentPair E Row (Row ⊕ Tail))
    (chosenIndexEquiv : ∀ ϑ, O₀.ChosenIndex ≃ (O ϑ).ChosenIndex)
    (weylCard : ℕ) (chosenFactor : ℂ)
    (h_level : HasRallisTerminalLevel O₀ O chosenIndexEquiv order matrixCard chosenFactor)
    (h_inner : ∀ (ϑ : MFoldTwist E level m) (x y : V),
      inner ℂ (Θ ϑ x) (Θ ϑ y) =
        (stdLevelIndex (blockParabolicLevel (O ϑ).placeAt (blockNumber (R := Row) (T := Tail) m)) : ℂ) *
        weylCard * inner ℂ (MatrixAlgebra.Exchange.weightedChain order up ϑ 0 m (embed 0 (incl x)))
          (MatrixAlgebra.Exchange.weightedChain order up ϑ 0 m (embed 0 (incl y))))
    (h_dim : 0 < finrank ℂ V) (h_dimStage : ∀ j, finrank ℂ (X j) = finrank ℂ V)
    (h_rallisStage : ∀ w (i : Fin m),
      let j : ↥(Icc 1 m) := ⟨i + 1, mem_Icc.2 ⟨Nat.succ_le_succ (Nat.zero_le _), i.isLt⟩⟩
      ∀ x y, inner ℂ (lift w j x) (lift w j y) = a i * (O w).twistFactor * inner ℂ x (R w i y))
    (h_det : ∀ w (i : Fin m), (R w i).det = (S w i).det)
    (quotients : Set.Icc 1 m → CriticalPair E M t weightUpper)
    (h_quotientChar : ∀ n i, (quotients n).character = χ (i + n.val) / χ i)
    (h_quotientZ : ∀ n, (quotients n).z = t)
    (h_quotientRam : ∀ n, (quotients n).IsRamified)
    (h_points : ∀ j i, (pairs j i).z = i.elim (mainPairPoint m k) (signPoint m))
    (h_finite : M.Finite) (h_disjoint : ∀ v : MFoldTwist E level m, Disjoint M (v.Q : Set (FinPlace E)))
    (hG : ∀ j i (v : MFoldTwist E level m),
      G j i (v.powTwist ⟨j.1, mem_Icc.1 j.2⟩) * ((pairs j none).lowerPoint i).ratio (v.powTwist ⟨j.1, mem_Icc.1 j.2⟩).toTameChar = G j i 1)
    (h_lift_inj : ∀ v j, Function.Injective (lift v j))
    {e₀ : ∀ v j, MonoidAlgebra ℂ ((stageSpace v j).ChosenGL Row)}
    {comparisonLog : ℝ}
    (h_comparison : ∀ j, DescentPair.IsComparisonOperatorFamily (fun v ↦ stageSpace v j)
      (fun v ↦ lift v j) (fun v ↦ T v j) 1
      (fun v ↦ ∏ i : Option ℤˣ, (lValueProd (M ∪ v.Q)
        ((pairs j i).character * (v.powTwist ⟨j.1, mem_Icc.1 j.2⟩).toAutChar ^ (i.getD 1 : ℤ))⁻¹
        (pairs j i).z : ℝ))
      (fun v ↦ e₀ v j) comparisonLog (fun v p ↦ p.Coprime v.normQ))
    (he : ∀ j, MatrixAlgebra.IsCentralProj (e₀ 1 j))
    (h_span : ∀ j, (lift 1 j).range ≤ Submodule.span ℂ
      {z | z ∈ ((stageSpace 1 j).groupAlgAction (e₀ 1 j)).range ∧
        ∃ b : FinPlace E → ℕ → ℂ, (stageSpace 1 j).HasLiftHeckePolynomial z b})
    {mainLog : ℝ} {mainLogAt : ↥(Icc 1 m) → ↥(heckeMainIndices m k) → ℝ}
    (h_main_ne : ∀ j i, G j i 1 ≠ 0)
    (h_main_norm : ∀ (σ : ℂ ≃+* ℂ) j i, ‖σ (G j i 1)‖ ≤ Real.exp (mainLogAt j i))
    (h_main_sum : ∀ j, 2 * ∑ i, mainLogAt j i ≤ mainLog)
    (hm : Even m) (hk : Even k)
    (h_pairsRamified : ∀ j s, (pairs j s).IsRamified)
    (θ : PrimePadicIso → MFoldTwist E level m)
    {ratioLog projectionLog pairingLog primeSumLog : PrimePadicIso → ℝ}
    (h_twist : ∀ ι, (θ ι).HasInverseRatioBoundAt (allowed := M) (pointUpper := t)
      (weightUpper := weightUpper) ι (ratioLog ι))
    (h_clears : ∀ ι j, ∃ Λ : End ℂ (lift (θ ι) j).range,
      ThetaLift.Selmer.ClearsProjectionAt ι.iso (stageSpace (θ ι) j) (e₀ (θ ι) j)
        (lift (θ ι) j).range (projectionLog ι) Λ)
    (h_main_padic : ∀ ι j i,
      ‖ι.iso (G j i ((θ ι).powTwist ⟨j.1, mem_Icc.1 j.2⟩))‖ ≤
        Real.exp (pairingLog ι + 2 * ratioLog ι + 2 * primeSumLog ι)) :
    ∃ f : MFoldTwist E level m → ℂ,
      (∀ v, f v * ((Θ v).normDet : ℂ) ^ 2 = f 1 * ((Θ 1).normDet : ℂ) ^ 2) ∧
      f 1 ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ (f 1)‖ ≤
        Real.exp (chainReciprocalArchLogBound m (finrank ℂ V) comparisonLog mainLog)) ∧
      ∀ ι : PrimePadicIso, (ι.prime : ℕ).Coprime (θ ι).normQ ∧
        ‖ι.iso (f (θ ι))‖ ≤
          Real.exp (chainReciprocalLocalLogBound (finrank ℂ V) m t (ratioLog ι)
            (liftReciprocalLocalLogBound (finrank ℂ V) (Fintype.card Row) k m (projectionLog ι)
              (pairingLog ι) (ratioLog ι) (primeSumLog ι))) := by
  let e := chainModulusExponent m t (lastLevelIndexExponent Row Tail m)
  let H (w : MFoldTwist E level m) (j : ↥(Icc 1 m)) :=
    LiftHeckeFactors.ofSignedCriticalPairs (pairs j) (fun i ↦ G j i (w.powTwist ⟨j.1, mem_Icc.1 j.2⟩))
      (lowerExchangeRatioIndices m)
  let f (w : MFoldTwist E level m) :=
    normalizedChainVolumeReciprocal V w.toAutChar M w.Q χ t e (lift w) (T w) (H w)
  have h_one_support : (↑(1 : MFoldTwist E level m).Q : Set (FinPlace E)) = ∅ := by
    simp only [MFoldTwist.toTwist_one, Twist.Q_one, Finset.coe_empty]
  have h_product (w : MFoldTwist E level m) :
      f w * ((Θ w).normDet : ℂ) ^ 2 = f 1 * ((Θ 1).normDet : ℂ) ^ 2 :=
    normalizedChainVolumeReciprocal_mul_normDet_sq_eq (Y := fun v j ↦ (stageSpace v j).FormV)
      M χ Θ lift T pairs G
      (fun j ↦ (stageSpace 1 j).pullbackComparison (lift 1 j) (T 1 j)) R S
      h_triangle h_moduli incl firstFactor matrixCard term h_sums
      O₀ O chosenIndexEquiv weylCard chosenFactor h_level h_inner
      h_dim h_dimStage h_rallisStage h_det quotients h_quotientChar h_quotientZ h_quotientRam
      h_points h_finite h_disjoint hG h_lift_inj
      (fun v j ↦ by
        simpa only [h_one_support, Set.union_empty, MFoldTwist.one_powTwist, Twist.toAutChar_one,
          one_zpow, mul_one] using (h_comparison j).pairing v)
      w 1
  have h_factor : chainNormQRatioFactor m t e 1 M ∅ χ = 1 :=
    chainNormQRatioFactor_one_of_criticalPairs e χ quotients h_finite h_quotientChar h_quotientZ
  let H₁ (j : ↥(Icc 1 m)) :=
    LiftHeckeFactors.ofSignedCriticalPairs (pairs j) (fun i ↦ G j i 1) (lowerExchangeRatioIndices m)
  have h_one : f 1 = normalizedChainVolumeReciprocal V 1 M ∅ χ t e (lift 1) (T 1) H₁ := by
    simp only [f, H, H₁, MFoldTwist.toAutChar, MFoldTwist.toTwist_one, Twist.toAutChar_one,
      Twist.Q_one, MFoldTwist.one_powTwist]
  obtain ⟨h_ne, h_arch⟩ := normalizedChainVolumeReciprocal_one_ne_zero_and_norm_map_le
    (V := V) M χ (stageSpace 1) (lift 1) (T 1) H₁ h_factor he h_dimStage (h_lift_inj 1)
    h_span (fun j ↦ (h_comparison j).orthogonal 1)
    (fun j x hx ↦ ((lift 1 j).adjoint_inner_right x (T 1 j (lift 1 j x))).symm.trans_ne
      ((h_comparison j).base_positive x hx).ne')
    (fun σ j z ↦ (h_comparison j).normSqAt_le z.1 σ) h_main_ne h_main_norm h_main_sum
    (fun j ↦ LiftHeckeFactors.lower_lValue_ne_zero_ofSignedCriticalPairs (pairs j) (fun i ↦ G j i 1)
      (lowerExchangeRatioIndices m) h_finite)
  refine ⟨f, h_product, h_one ▸ h_ne, h_one ▸ h_arch, fun ι ↦ ⟨(h_twist ι).coprime, ?_⟩⟩
  let jOf (j : Set.Icc 1 m) : ↥(Icc 1 m) := ⟨j.1, mem_Icc.2 j.2⟩
  exact norm_padic_normalizedChainVolumeReciprocal_le_of_clearsProjection (V := V)
    (X := fun j ↦ X (jOf j)) (e₀ := fun j ↦ e₀ (θ ι) (jOf j)) ι e (θ ι) χ quotients
    (fun j ↦ stageSpace (θ ι) (jOf j)) (fun j ↦ lift (θ ι) (jOf j)) (fun j ↦ T (θ ι) (jOf j))
    (fun j ↦ pairs (jOf j)) (fun j i ↦ G (jOf j) i ((θ ι).powTwist j))
    hm hk (fun j ↦ h_dimStage (jOf j)) h_quotientChar h_quotientZ
    h_quotientRam (fun j ↦ h_pairsRamified (jOf j)) (h_twist ι)
    (fun j ↦ h_lift_inj (θ ι) (jOf j))
    (fun j ↦ h_clears ι (jOf j))
    (fun j z hz ↦ (h_comparison (jOf j)).integral (θ ι) ι.prime ι.place z (h_twist ι).coprime hz)
    (fun j ↦ (h_comparison (jOf j)).orthogonal (θ ι)) (fun j ↦ h_main_padic ι (jOf j))

end ThetaLift

end

end
