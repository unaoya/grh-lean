module

public import Foundations.LinearAlgebra.General.MatrixMinors.ScaledGramDeterminant
public import AutomorphicTheory.ThetaLift.Chains.RallisDeterminant
public import AutomorphicTheory.ThetaLift.Chains.RallisPairing
public import New.ThetaLift.SingleLifts.DescentPairOfData
public import New.LowerBound.ChainDeterminants.ChainGramForms
public import New.LowerBound.ChainVolumeBounds
public import New.ThetaLift.LowerRow.RowChainLift
public import New.LowerBound.ChainDeterminants.RallisHeckeOperator

/-!
# Determinant and norm of the lift chain

The Rallis inner-product formula controls the determinant and the norm of the successive lifts.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

noncomputable section

namespace ThetaLift

open Finset LinearMap Module Real

/-- If the chain and stage Gram pairings have a common Rallis factor, its contribution
cancels from their determinants. The scalar is fixed by the ratio of determinants at the
reference twist.
Formerly `New.Data.chainDeterminant_eq_pow_mul_prod_liftDeterminant_of_target_ne_zero`. -/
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
    (h_detStage : ∀ t (i : Fin m), (R t i).det = (S t i).det) (ha : ∀ i, a i ≠ 0)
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

/-- Factor the chain Gram determinant with stages numbered from one through `m`.
The Rallis operator at index `i` corresponds to stage `i + 1`. Formerly
`New.Data.chainDeterminant_eq_pow_mul_prod_liftDeterminant_of_target_ne_zero`
reindexed the product for the standard chain. -/
lemma normDet_sq_eq_baseFactor_mul_prod_Icc_of_rallis
    {I U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [Module.Finite ℂ U]
    {V : I → Type}
    [∀ t, NormedAddCommGroup (V t)] [∀ t, InnerProductSpace ℂ (V t)] [∀ t, Module.Finite ℂ (V t)]
    {m : ℕ} {X : ℕ → Type} {Y : I → ℕ → Type}
    [∀ j, NormedAddCommGroup (X j)] [∀ j, InnerProductSpace ℂ (X j)] [∀ j, Module.Finite ℂ (X j)]
    [∀ t j, NormedAddCommGroup (Y t j)] [∀ t j, InnerProductSpace ℂ (Y t j)]
    [∀ t j, Module.Finite ℂ (Y t j)]
    (f : ∀ t, U →ₗ[ℂ] V t) (stage : ∀ t j, X j →ₗ[ℂ] Y t j)
    (S : I → ℕ → End ℂ U) (R : I → ∀ i : Fin m, End ℂ (X (i + 1)))
    (base : I) {modulusNorm : I → ℕ} {ratio : I → ℝ} {exponent : ℤ}
    {c q : I → ℂ} {a : Fin m → ℂ}
    (h_dim : 0 < finrank ℂ U) (h_dimStage : ∀ i : Fin m, finrank ℂ (X (i + 1)) = finrank ℂ U)
    (h_chain : ∀ t x y, inner ℂ (f t x) (f t y) = c t * (q t) ^ m * inner ℂ x (rallisProduct m (S t) y))
    (h_stage : ∀ t (i : Fin m) x y, inner ℂ (stage t (i + 1) x) (stage t (i + 1) y) =
      a i * q t * inner ℂ x (R t i y))
    (h_detStage : ∀ t (i : Fin m), (R t i).det = (S t i).det) (ha : ∀ i, a i ≠ 0)
    (h_modulus : ClassField.HasAbsUpToNormPower modulusNorm c ratio exponent)
    (h_modulus_base : modulusNorm base = 1) (h_ratio_base : ratio base = 1)
    (h_ratio : ∀ t, 0 ≤ ratio t)
    (h_inj : Function.Injective (f base))
    (h_injStage : ∀ i : Fin m, Function.Injective (stage base (i + 1))) :
    let C := chainDeterminantFactor (Icc 1 m) (f base) (stage base)
    0 < C ∧ ∀ t : I, ((f t).normDet : ℂ) ^ 2 =
      ((C * ((modulusNorm t : ℝ) ^ (exponent / 2 : ℝ) * ratio t) : ℝ) : ℂ) ^ finrank ℂ U *
        ∏ j ∈ Icc 1 m, ((stage t j).normDet : ℂ) ^ 2 := by
  have h := normDet_sq_eq_baseFactor_mul_prod_of_rallis f
    (fun t (i : Fin m) ↦ stage t (i + 1)) S R base h_dim h_dimStage h_chain h_stage
    h_detStage ha h_modulus h_modulus_base h_ratio_base h_ratio h_inj h_injStage
  have h_prod {M : Type} [CommMonoid M] (v : ℕ → M) :
      ∏ i : Fin m, v (i + 1) = ∏ j ∈ Icc 1 m, v j := by
    rw [← prod_range (fun i ↦ v (i + 1)), range_eq_Ico, prod_Ico_add' v 0 m 1,
      zero_add, Ico_add_one_right_eq_Icc]
  have h_base := h_prod fun j ↦ (stage base j).normDet ^ 2
  have h_twist (t : I) := h_prod fun j ↦ ((stage t j).normDet : ℂ) ^ 2
  simpa only [chainDeterminantFactor, h_base, h_twist] using h

/-- The product of the ratios over pairs of distinct stages is one at the trivial twist
and is nonnegative at every twist when the critical pairs are ramified.
Formerly `New.Data.chainDeterminant_eq_pow_mul_prod_liftDeterminant_of_target_ne_zero`
checked these facts using the standard quotient characters. -/
lemma quotientRatio_prod_one_and_nonneg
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
theorem exists_inner_chain_eq_of_rallis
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
    -- The two first-arrow series have a common coset term.
    (h_first : ∀ i < m, ∀ (ϑ : MFoldTwist E level m) (x : V) (y : U),
      HasSum (fun q ↦ C i * (term ϑ i x y q / matrixCard ϑ))
        (w ϑ 0 * inner ℂ (a ϑ i 0 (j i x)) (a ϑ i 0 (j i (incl y)))))
    (h_rallis : ∀ i < m, ∀ (ϑ : MFoldTwist E level m) (x : V) (y : U),
      HasSum (term ϑ i x y) (inner ℂ x (incl (rallis ϑ i y))))
    -- The first block, the terminal level and the group orders of the triangle.
    (O₀ : DescentPair E R (R ⊕ T)) [IsEmpty O₀.TwistIndex]
    (O : MFoldTwist E level m → DescentPair E R (R ⊕ T))
    (e : ∀ ϑ, O₀.ChosenIndex ≃ (O ϑ).ChosenIndex)
    (h_places : ∀ ϑ i, O₀.chosenPlace i = (O ϑ).chosenPlace (e ϑ i))
    (h₀ : O₀.incl = Function.Embedding.inl) (h_incl : ∀ ϑ, (O ϑ).incl = Function.Embedding.inl)
    (h_orders : ∀ ϑ,
      w ϑ 0 = Fintype.card (GL R ((O ϑ).levelModulus 1).ResidueRing) ∧
      w ϑ 1 = Fintype.card (GL (R ⊕ T) ((O ϑ).levelModulus 1).ResidueRing) ∧
      w ϑ m = Fintype.card (GL (BlockIndex R T m) ((O ϑ).levelModulus 1).ResidueRing))
    (weylCard : ℕ) (chosenFactor : ℂ)
    (h_inner : ∀ (ϑ : MFoldTwist E level m) (x y : U),
      inner ℂ (f ϑ x) (f ϑ y) =
        (stdLevelIndex (blockParabolicLevel (O ϑ).placeAt (blockNumber (R := R) (T := T) m)) : ℂ) *
        weylCard * inner ℂ (MatrixAlgebra.Exchange.weightedChain w a ϑ 0 m (j 0 (incl x)))
          (MatrixAlgebra.Exchange.weightedChain w a ϑ 0 m (j 0 (incl y))))
    (residueCard_eq_twistNorm : ∀ ϑ, Nat.card ((O ϑ).levelModulus 0).ResidueRing = ϑ.normQ)
    (gramFactor_div_matrixCard : ∀ ϑ, (O ϑ).gramFactor / matrixCard ϑ = chosenFactor * (O ϑ).twistFactor) :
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
    obtain ⟨hw₀, hw₁, hwₘ⟩ := h_orders ϑ
    simpa only [index, modulus, levelExponent, indexFixed, hw₀, hw₁, hwₘ, Fintype.card_eq_nat_card] using
      lastLevelIndex_eq_of_firstBlock O₀ (O ϑ) m (e ϑ) (h_places ϑ) h₀ (h_incl ϑ)
  have h_first_gram (i : ℕ) (hi : i < m) (ϑ : MFoldTwist E level m) (x : V) (y : U) :
      w ϑ 0 * inner ℂ (a ϑ i 0 (j i x)) (a ϑ i 0 (j i (incl y))) =
        C i * inner ℂ x (incl (((matrixCard ϑ)⁻¹ • rallis ϑ i) y)) := by
    simpa only [div_eq_inv_mul, LinearMap.smul_apply, map_smul, inner_smul_right] using
      (h_first i hi ϑ x y).unique (((h_rallis i hi ϑ x y).div_const (matrixCard ϑ)).mul_left (C i))
  obtain ⟨κ, hκ, h_weighted⟩ := h_triangle.exists_inner_weightedChain_eq_rallisProduct h_moduli
    incl.toLinearMap matrixCard rallis (fun i ↦ ⟨‖C i‖ ^ 2, by simp⟩) h_first_gram
  have h_squares : ClassField.HasAbsUpToNormPower (fun ϑ : MFoldTwist E level m ↦ ϑ.normQ) κ
      (∏ i ∈ Ioc 0 m, ∏ k ∈ Ioc i m, ratio i k)
      ((m.choose 2 : ℤ) * ((blockRank : ℤ) ^ 2 + (blockRank : ℤ) ^ 2)) := by
    simp only [Prod.fst_prod, Prod.snd_prod, Prod.fst_mul, Prod.snd_mul, toAdd_prod,
      toAdd_mul, toAdd_ofAdd, one_mul] at hκ
    rw [sum_sigma', sum_const, New.Data.card_sigma_Ioc, nsmul_eq_mul] at hκ
    exact hκ
  let fixed : ℂ := weylCard * indexFixed * chosenFactor ^ m
  let indexFactor (ϑ : MFoldTwist E level m) : ℂ := chainGramIndexFactor fixed (modulus ϑ) levelExponent
  have h_index_factor : ClassField.HasAbsUpToNormPower
      (fun ϑ : MFoldTwist E level m ↦ ϑ.normQ) indexFactor 1 (levelExponent * 2) :=
    ClassField.HasAbsUpToNormPower.of_norm_sq_eq_mul_card_zpow modulus _ 1
      (fun ϑ ↦ by simpa only [Fintype.card_eq_nat_card, one_mul] using residueCard_eq_twistNorm ϑ)
      (‖fixed‖ ^ 2) (levelExponent * 2)
      fun ϑ ↦ by simp [indexFactor, chainGramIndexFactor, mul_pow, zpow_mul]
  refine ⟨κ * indexFactor, ?_, fun ϑ x y ↦ ?_⟩
  · simpa only [chainModulusExponent, mul_one] using
      ClassField.HasAbsUpToNormPower.mul_twistNorm h_squares h_index_factor
  have h_scale := levelIndex_mul_weightedChainGramFactor m
    (mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne (w ϑ 0)))
      (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne (w ϑ 1)))))
    (Nat.cast_ne_zero.2 (NeZero.ne (w ϑ m))) (index_eq ϑ) (gramFactor_div_matrixCard ϑ)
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
/-- The product of the normalized chain reciprocal and the chain Gram determinant
is independent of the twist. The inter-stage factor in the chain determinant and
the factors at each lift cancel separately. Use the signed critical pairs
and the comparison pairing to establish the cancellation at each lift.
The first-arrow Rallis series and the terminal-level pairing give the chain
Gram form, which supplies the factorization of the full chain determinant. -/
lemma normalizedChainVolumeReciprocal_mul_normDet_sq_eq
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
    -- The two first-arrow series have a common coset term.
    (h_first : ∀ i < m, ∀ (ϑ : MFoldTwist E level m) (x : W) (y : V),
      HasSum (fun q ↦ firstFactor i * (term ϑ i x y q / matrixCard ϑ))
        (order ϑ 0 * inner ℂ (up ϑ i 0 (embed i x)) (up ϑ i 0 (embed i (incl y)))))
    (h_rallis : ∀ i < m, ∀ (ϑ : MFoldTwist E level m) (x : W) (y : V),
      HasSum (term ϑ i x y) (inner ℂ x (incl (S ϑ i y))))
    -- The first block, the terminal level and the group orders of the triangle.
    (O₀ : DescentPair E Row (Row ⊕ Tail)) [IsEmpty O₀.TwistIndex]
    (O : MFoldTwist E level m → DescentPair E Row (Row ⊕ Tail))
    (chosenIndexEquiv : ∀ ϑ, O₀.ChosenIndex ≃ (O ϑ).ChosenIndex)
    (h_places : ∀ ϑ i, O₀.chosenPlace i = (O ϑ).chosenPlace (chosenIndexEquiv ϑ i))
    (h₀ : O₀.incl = Function.Embedding.inl) (h_incl : ∀ ϑ, (O ϑ).incl = Function.Embedding.inl)
    (h_orders : ∀ ϑ,
      order ϑ 0 = Fintype.card (GL Row ((O ϑ).levelModulus 1).ResidueRing) ∧
      order ϑ 1 = Fintype.card (GL (Row ⊕ Tail) ((O ϑ).levelModulus 1).ResidueRing) ∧
      order ϑ m = Fintype.card (GL (BlockIndex Row Tail m) ((O ϑ).levelModulus 1).ResidueRing))
    (weylCard : ℕ) (chosenFactor : ℂ)
    (h_inner : ∀ (ϑ : MFoldTwist E level m) (x y : V),
      inner ℂ (Θ ϑ x) (Θ ϑ y) =
        (stdLevelIndex (blockParabolicLevel (O ϑ).placeAt (blockNumber (R := Row) (T := Tail) m)) : ℂ) *
        weylCard * inner ℂ (MatrixAlgebra.Exchange.weightedChain order up ϑ 0 m (embed 0 (incl x)))
          (MatrixAlgebra.Exchange.weightedChain order up ϑ 0 m (embed 0 (incl y))))
    (residueCard_eq_twistNorm : ∀ ϑ, Nat.card ((O ϑ).levelModulus 0).ResidueRing = ϑ.normQ)
    (gramFactor_div_matrixCard : ∀ ϑ, (O ϑ).gramFactor / matrixCard ϑ = chosenFactor * (O ϑ).twistFactor)
    (h_dim : 0 < finrank ℂ V) (h_dimStage : ∀ j, finrank ℂ (X j) = finrank ℂ V)
    (h_inj : ∀ v, Function.Injective (Θ v))
    (h_rallisStage : ∀ w (i : Fin m),
      let j : ↥(Icc 1 m) := ⟨i + 1, mem_Icc.2 ⟨Nat.succ_le_succ (Nat.zero_le _), i.isLt⟩⟩
      ∀ x y, inner ℂ (lift w j x) (lift w j y) = a i * (O w).twistFactor * inner ℂ x (R w i y))
    (h_det : ∀ w (i : Fin m), (R w i).det = (S w i).det)
    (ha : ∀ i, a i ≠ 0)
    (quotients : Set.Icc 1 m → CriticalPair E M t weightUpper)
    (h_quotientChar : ∀ n i, (quotients n).character = χ (i + n.val) / χ i)
    (h_quotientZ : ∀ n, (quotients n).z = t)
    (h_quotientRam : ∀ n, (quotients n).IsRamified)
    (h_points : ∀ j i, (pairs j i).z = i.elim (mainPairPoint m k) (signPoint m))
    (h_finite : M.Finite) (h_disjoint : ∀ v : MFoldTwist E level m, Disjoint M (v.Q : Set (FinPlace E)))
    (hG : ∀ j i (v : MFoldTwist E level m),
      G j i (v.powTwist ⟨j.1, mem_Icc.1 j.2⟩) * ((pairs j none).lowerPoint i).ratio (v.powTwist ⟨j.1, mem_Icc.1 j.2⟩).toTameChar = G j i 1)
    (h_lift_inj : ∀ v j, Function.Injective (lift v j))
    (h_base : ∀ j, (∏ i : Option ℤˣ, (lValueProd M (pairs j i).character⁻¹ (pairs j i).z : ℝ) : ℂ) ≠ 0)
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
  obtain ⟨c, h_modulus, h_gram⟩ := exists_inner_chain_eq_of_rallis
    (E := E) (U := V) (V := W) (R := Row) (T := Tail) (level := level) (m := m) (blockRank := t)
    (F := F) (Z := Z) (w := order) (a := up) (d := down) (j := embed) (ratio := quotientRatio χ M t)
    h_triangle h_moduli incl Θ S firstFactor matrixCard (Coset := Coset) term h_first h_rallis
    O₀ O chosenIndexEquiv h_places h₀ h_incl h_orders weylCard chosenFactor
    h_inner residueCard_eq_twistNorm gramFactor_div_matrixCard
  let K (j : ↥(Icc 1 m)) : ℂ :=
    (A j).det * (∏ i ∈ (heckeMainIndices m k).attach, G j i 1) ^ (2 * finrank ℂ (X j))
  let stage (i : Fin m) : ↥(Icc 1 m) := ⟨i + 1, mem_Icc.2 ⟨Nat.succ_le_succ (Nat.zero_le _), i.isLt⟩⟩
  let stageEquiv : Fin m ≃ ↥(Icc 1 m) := Equiv.ofBijective stage ⟨fun i j hij ↦
    Fin.ext (Nat.add_right_cancel (congrArg Subtype.val hij)), fun j ↦ by
      have hj := mem_Icc.1 j.prop
      exact ⟨⟨j.val - 1, by omega⟩, Subtype.ext (by dsimp [stage]; omega)⟩⟩
  obtain ⟨h_ratioOne, h_ratioNonneg⟩ := quotientRatio_prod_one_and_nonneg (levelModulus := level)
    χ quotients h_finite h_quotientChar h_quotientZ h_quotientRam
  obtain ⟨_, h_factorization⟩ := normDet_sq_eq_baseFactor_mul_prod_of_rallis
    Θ (fun w i ↦ lift w (stage i)) S R 1 h_dim (fun i ↦ h_dimStage (stage i))
    h_gram h_rallisStage h_det ha h_modulus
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
  refine Finset.inv_pow_mul_prod_mul_eq_of_factorization (Icc 1 m).attach
    (C : ℂ) (finrank ℂ V) qNorm Vdet reciprocal stageDet K h_factors h_ne (fun w j _ ↦ ?_) v v₀
  exact ThetaLift.normalizedLiftVolumeReciprocal_mul_normDet_sq (pairs j) (h_points j)
    (w.powTwist ⟨j.1, mem_Icc.1 j.2⟩) h_finite (h_disjoint w) (G j) (fun i ↦ hG j i w)
    (lift w j) (h_lift_inj w j) (T w j) (A j) (h_base j) (h_pairing w j)

end ThetaLift

namespace New.Data

open Finset LinearMap Module Multiplicative

attribute [local instance low] Fintype.ofFinite

section

variable {P : Parameters} (D : Data P)

local notation "rallisSupportSubset(" ϑ ")" =>
  Set.Subset.trans (le_of_eq D.range_chosenPlace)
    (Set.Subset.trans Set.subset_union_left
      (le_of_eq (Eq.symm (places_twistModulus (D := D) (c := 1) ϑ))))

local notation "rallisTermsAt(" ϑ "," j ")" =>
  SiegelWeil.rallisSeriesHeckeTerm (D.Y 1) (D.twistModulus ϑ 1)
    (ThetaLift.DescentPair.charV (D.descentPair ϑ j))
    rallisSupportSubset(ϑ) D.chosenLevel D.paramW levelOf_le_stdLevel inf_trivialOn_le_levelOf

local notation "rallisSumAt(" V "," ϑ "," j ")" =>
  (fun z y ↦ SiegelWeil.hasSum_rescaled_rallisTerm (D.Y 1) (D.twistModulus ϑ 1)
    (ThetaLift.DescentPair.charV (D.descentPair ϑ j))
    rallisSupportSubset(ϑ) D.chosenLevel D.paramW levelOf_le_stdLevel inf_trivialOn_le_levelOf V z y
    (D.hasSum_inner_rallisOperator ϑ j V z y))

local notation "heckeActionAt(" V ")" =>
  AlgHom.comp (Pi.evalAlgHom ℂ _ V) (AlgHom.comp (Pi.evalAlgHom ℂ _ _) D.heckeAlgebra.val)

local notation "heckePreservesGoodAt(" V ")" =>
  (fun T y hy ↦ Subtype.property (D.heckeOnGood V T (Subtype.mk y hy)))

local notation "rallisOnGoodAt(" V "," ϑ "," j ")" =>
  LinearMap.restrictOfHasSumInner heckeActionAt(V) rallisTermsAt(ϑ, j)
    (D.rallisOperator ϑ j V) (D.GoodForm V) heckePreservesGoodAt(V) rallisSumAt(V, ϑ, j)

/-! ## Standard data -/

/-- The exponent of the twist modulus norm in the weighted chain calculation,
including the block-rank contributions and the last level index. -/
abbrev chainModulusExponent (D : Data P) : ℤ :=
  ThetaLift.chainModulusExponent D.m D.t (ThetaLift.lastLevelIndexExponent D.RowIndex (Fin D.t) D.m)

open _root_.Exchange in
/-- The product of the chain volume and its normalized reciprocal is independent
of the twist. -/
lemma chainVolumeReciprocalAtVacuumPoint_mul_volume_of_target_ne_zero
    {q₂ : D.CriticalPair} (hq₂ : q₂.HasEmptyRow (Fin 4)) (y₀ : Fin 12 × Unit → 𝔸f D.E)
    {U : ∀ (j : D.LiftIndex) (ϑ : ClassField.Twist D.E (D.M * D.N)), End ℂ (D.descentPair ϑ j).FormV}
    (h_target : finrank ℂ D.TargetForm ≠ 0)
    (h_one : ∀ j : D.LiftIndex, heckeValueProd j 1 ≠ 0)
    (h_inner : ∀ (j : D.LiftIndex) (ϑ : (ClassField.Twist D.E (D.M * D.N))) (x y : D.GoodForm (D.spaceW j)),
      inner ℂ (D.goodLift ϑ j x) (U j ϑ (D.goodLift ϑ j y)) =
        heckeValueProd j ϑ / heckeValueProd j 1 * inner ℂ x ((D.descentPair (1 : (ClassField.Twist D.E (D.M * D.N))) j).pullbackComparison
          (D.goodLift (1 : (ClassField.Twist D.E (D.M * D.N))) j) (U j 1) y))
    (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)) :
    chainVolumeReciprocalAtVacuumPoint hq₂ y₀ D.chainModulusExponent U ϑ * D.targetLattice.volume ϑ =
      chainVolumeReciprocalAtVacuumPoint hq₂ y₀ D.chainModulusExponent U 1 * D.targetLattice.volume 1 := by
  let index (i : Fin D.m) : D.LiftIndex := ⟨i + 1, by simp⟩
  let R (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) (i : Fin D.m) :=
    rallisOnGoodAt(D.spaceW (index i), ϑ.pow (i + 1), index i)
  let S (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) (i : ℕ) :=
    rallisOnGoodAt(D.spaceY 0, ϑ.pow (i + 1), i + 1)
  let q (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) := (D.descentPair ϑ 1).twistFactor
  let A (i : Fin D.m) := D.singleLiftGramConstant (index i)
  have h_stage (ϑ : ClassField.MFoldTwist D.E (D.M * D.N) D.m) (i : Fin D.m) :
      (∀ x y : D.GoodForm (D.spaceW (index i)),
        inner ℂ (D.goodLift (ϑ.pow (i + 1)) (i + 1) x) (D.goodLift (ϑ.pow (i + 1)) (i + 1) y) =
          A i * q ϑ * inner ℂ x (R ϑ i y)) ∧ (R ϑ i).det = (S ϑ i).det := by
    let j := index i
    let t := ϑ.pow (i + 1)
    exact LinearMap.restrictOfHasSumInner_gram_and_det
      heckeActionAt(D.spaceY 0) heckeActionAt(D.spaceW j) rallisTermsAt(t, j)
      (D.rallisOperator t j (D.spaceY 0)) (D.rallisOperator t j (D.spaceW j))
      (D.GoodForm (D.spaceY 0)) (D.GoodForm (D.spaceW j))
      heckePreservesGoodAt(D.spaceY 0) heckePreservesGoodAt(D.spaceW j)
      rallisSumAt(D.spaceY 0, t, j) rallisSumAt(D.spaceW j, t, j)
      (D.det_heckeOnGood_eq (D.spaceY 0) (D.spaceW j))
      (D.singleLift t j) ((D.adjoint_singleLift_comp_eq j).2 t)
  let jOf (a : ↥(Icc 1 D.m)) : D.LiftIndex := ⟨a.1, mem_Icc.1 a.2⟩
  let lift (w : ClassField.MFoldTwist D.E (D.M * D.N) D.m) (a : ↥(Icc 1 D.m)) :=
    D.goodLift (w.powTwist (jOf a)) (jOf a)
  let T (w : ClassField.MFoldTwist D.E (D.M * D.N) D.m) (a : ↥(Icc 1 D.m)) :=
    U (jOf a) (w.powTwist (jOf a))
  let A (a : ↥(Icc 1 D.m)) :=
    let j := jOf a
    (D.descentPair (1 : ClassField.Twist D.E (D.M * D.N)) j).pullbackComparison
      (D.goodLift (1 : ClassField.Twist D.E (D.M * D.N)) j) (U j 1)
  let matrixCard (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)) : ℂ :=
    Fintype.card (D.GridIndex false 0 1 × D.GridIndex false 0 0 → (triangleModulus false ϑ).ResidueRing)
  let C (i : ℕ) :=
    SiegelWeil.jointHarmonicPeterssonFactor (D.gridSigns false i 0 0) (D.gridSpace i false 0 1)
      (D.gridWeight (!false) (0 + i) (D.GridIndex false 0 0))
      (D.gridWeight (!false) (0 + i) (D.GridIndex false 0 1))
      (D.gridParam false i 0 0) (D.gridParam false i 0 1)
  let O := D.descentPair .one 1
  let weylCard := Fintype.card (WeylIndex (D.Y D.m)
    (branchingColumnCountsAt
      (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a))
      (keptColumnsAt D.k D.t D.halfGap)))
  let : IsEmpty O.TwistIndex := ⟨nofun⟩
  obtain ⟨d, h_triangle, h_moduli⟩ := D.exists_isTriangle false
  have h := ThetaLift.normalizedChainVolumeReciprocal_mul_normDet_sq_eq
    (E := D.E) (V := D.TargetForm)
    (Row := D.RowIndex) (Tail := Fin D.t) (level := D.M * D.N) (m := D.m) (t := D.t) (k := D.k) {w | D.IsChosen w} D.untwistedLiftChar D.Θ lift T
    (fun a ↦ exchangePair (jOf a)) (fun a ↦ mainPairReciprocalAtVacuumPoint hq₂ y₀ (jOf a)) A
    R S
    h_triangle (h_moduli rfl) D.TargetForm.subtypeₗᵢ C matrixCard
    (fun ϑ i x y ↦ SiegelWeil.cosetTerm (Fintype.card (D.GridIndex false 0 1))
      (D.gridChar ϑ true i (D.GridIndex false 0 1)) (triangleModulus false ϑ).places.conjClosureᶜ
      x.val y.val.val)
    (fun i hi ϑ x y ↦ (D.triangleFirstLiftRallis_spec false i hi ϑ y.val).2 x.val)
    (fun i _ ϑ x y ↦ D.hasSum_inner_rallisOperator (ϑ.pow (i + 1)) (i + 1) (D.spaceY 0) x y.val)
    O (fun ϑ ↦ D.descentPair ϑ 1) (fun _ ↦ Equiv.refl _) (fun _ _ ↦ rfl)
    rfl (fun _ ↦ rfl) (fun _ ↦ ⟨rfl, rfl, rfl⟩) weylCard O.chosenFactor
    (fun ϑ x y ↦ D.inner_lowerChainAtLevel ϑ x.val y.val)
    (fun ϑ ↦ calc
      Nat.card ((D.descentPair ϑ 1).levelModulus 0).ResidueRing =
        Nat.card (D.twistModulus ϑ 0).ResidueRing := rfl
      _ = ϑ.normQ := by
        simpa only [Data.twistModulus, Data.levelPlaces, ClassField.TameChar.normQ,
          Fintype.card_eq_nat_card, pow_zero, one_mul] using
          LevelPlaces.card_levelModulus_ofFamilyAndFinset
            (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) ϑ.Q
            (D.levelPlaces ϑ.toTameChar).apart 0)
    (fun ϑ ↦ (D.descentPair ϑ 1).gramFactor_div_card)
    h_target.pos (fun j ↦ (D.targetDim_eq_finrank_goodForm_spaceW (jOf j)).symm)
    (fun w ↦ (D.lowerChainAtLevel_injective w).comp D.TargetForm.injective_subtype)
    (fun w i ↦ (h_stage w i).1) (fun w i ↦ (h_stage w i).2)
    (fun i ↦ (D.adjoint_singleLift_comp_eq (index i)).1) D.quotientPair
    (fun n i ↦ ThetaLift.quotientPair_character D.chiZero D.chiM D.gap i n.val)
    (fun _ ↦ rfl) (fun n w ↦ D.chiMLocal_zpow_ne_one_iff_isChosen (n.val : ℤ)
      (by grind [n.2]) (by grind [n.2]) w)
    (fun a i ↦ by cases i <;> rfl) (FinPlace.finite_divisors_of_mul_star_eq_natCast D.piM_mul_star)
    (fun w ↦ ClassField.TameChar.disjoint_divides_Q w.toTameChar D.piM D.piM_mul_star)
    (fun a i w ↦
      let hp := isMainPair_lowerPoint_exchangePair_none (jOf a) i.2
      normalizedMainPairReciprocal_mul_ratio hp (mainPairEmptyRow_hasEmptyRow hp)
        (mainPairTestCoefficient hp hq₂ y₀) (w.powTwist (jOf a)))
    (fun w a ↦ (D.singleLift_injective (j := jOf a) (w.powTwist (jOf a)).toTameChar).comp Subtype.val_injective)
    (fun a ↦ by
      simpa [heckeValueProd, IsChosen, ClassField.Twist.toAutChar_one, ClassField.Twist.Q_one] using h_one (jOf a))
    (fun w a x y ↦ by
      simpa [lift, T, A, jOf, heckeValueProd, IsChosen, ClassField.Twist.toAutChar_one,
        ClassField.Twist.Q_one] using h_inner (jOf a) (w.powTwist (jOf a)) x y)
    ϑ 1
  simpa only [chainVolumeReciprocalAtVacuumPoint, ProductFormula.TwistedLattice.volume,
    targetLattice, AutomorphicForm.LevelPlaces.twistedLatticeOfFreeLevels, lift, T, jOf] using h

end

end New.Data

end
