module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import New.LowerBound.ChainDeterminants.ChainGramForms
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

namespace New.Data

open Finset LinearMap Module

attribute [local instance low] Fintype.ofFinite

section

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]

variable {P : Parameters} (D : Data P)

/-- Let `u : U →ₗ[ℂ] V` be a linear map between finite-dimensional complex inner product spaces `U`
and `V`, and `S` an endomorphism of `U` with `⟪u x, u y⟫ = a ⟪x, S y⟫` for all `x`, `y`. Then
`u.normDet ^ 2`, the volume det(u* u), equals `a ^ finrank ℂ U * S.det`. -/
lemma _root_.New.normDet_sq_eq_pow_mul_det [Module.Finite ℂ U] (u : U →ₗ[ℂ] V) (S : End ℂ U) {a : ℂ}
    (h_gram : ∀ x y : U, inner ℂ (u x) (u y) = a * inner ℂ x (S y)) :
    u.normDet ^ 2 = a ^ finrank ℂ U * S.det := by
  -- The hypothesis says `u* u = a S`; take determinants, using `det (u* u) = normDet u ^ 2`.
  have h_adjoint_comp : u.adjoint ∘ₗ u = a • S :=
    ext fun y ↦ ext_inner_left ℂ fun x ↦ by simp [adjoint_inner_right, inner_smul_right, h_gram]
  simpa [← normDet_sq] using congrArg LinearMap.det h_adjoint_comp

/-- The volume `det(u* u) = u.normDet ^ 2` of the `j`-th lift `u` with character `χ`,
restricted to the good forms on `U(W_j)`. The character is the one used by the lift itself. -/
def singleLiftDeterminant (χ : D.TameChar) (j : ℕ) : ℂ := ((D.goodLift χ j).normDet : ℂ) ^ 2

/-- The volume `chainDeterminant ϑ` = det(u*u) of u = ι_ϑ (`New.Data.lowerChainAtLevel`), the map
from forms of principal level on Y₀ to forms on Y_m, restricted to the target forms (the good forms
on Y₀). -/
def chainDeterminant (ϑ : D.MFoldTwist) : ℂ := ((D.Θ ϑ).normDet : ℂ) ^ 2

/-- For every `m`-fold twist, the chain of theta lifts is injective on the target forms,
since the unrestricted chain and the inclusion of the good forms are both injective. -/
theorem injective_Θ (ϑ : D.MFoldTwist) : Function.Injective (D.Θ ϑ) :=
  (D.lowerChainAtLevel_injective ϑ).comp D.TargetForm.injective_subtype

open scoped ComplexOrder in
/-- For every m-fold twist `ϑ : D.MFoldTwist`, `D.chainDeterminant ϑ` is a positive real number.
This is the volume det(u* u) of the map u = ι_ϑ from forms on Y₀ to forms on Y_m, restricted to the
target forms. So this map is injective. -/
theorem chainDeterminant_pos (ϑ : D.MFoldTwist) : 0 < D.chainDeterminant ϑ := by
  rw [chainDeterminant, ← Complex.ofReal_pow, Complex.zero_lt_real, sq_pos_iff, Ne,
    normDet_eq_zero_iff_ker_ne_bot, not_not, ker_eq_bot]
  exact D.injective_Θ ϑ

/-- For `j : D.LiftIndex`, so `1 ≤ j ≤ m`, there is a constant `A ≠ 0` with the following property.
For every tame character `ϑ`, let `u = D.goodLift ϑ j` be the lift `singleLift` restricted to the
good forms on `W_j = D.spaceW j`. Then its volume `normDet ^ 2 = det(u* u)` is `(A c_Q) ^ targetDim`
times a determinant, where `targetDim` is the dimension of the target forms. That determinant is the
one of `rallisOnGood`, the series of Rallis' formula for the `j`-th lift for `ϑ`, acting as a
spherical Hecke operator on the target forms, the good forms on `Y₀ = D.spaceY 0`. Here `c_Q` is the
constant `ThetaLift.DescentPair.twistFactor` of `D.descentPair ϑ j`, the pair of spaces and the data of
that lift. -/
lemma normDet_goodLift_sq_eq (j : D.LiftIndex) :
    let A := D.singleLiftGramConstant j
    A ≠ 0 ∧ ∀ ϑ : D.TameChar,
      ((D.goodLift ϑ j).normDet : ℂ) ^ 2 =
        (A * (D.descentPair ϑ j).twistFactor) ^ D.targetDim *
          (D.rallisOnGood (D.spaceY 0) ϑ j).det := by
  intro A
  obtain ⟨hA, h_norm⟩ := D.adjoint_singleLift_comp_eq j
  refine ⟨hA, fun ϑ ↦ ?_⟩
  -- The series has the same determinant on the target forms and on the good forms on `W_j`.
  rw [D.targetDim_eq_finrank_goodForm_spaceW j, D.det_rallisOnGood_eq (D.spaceY 0) (D.spaceW j)]
  refine normDet_sq_eq_pow_mul_det _ _ fun x y ↦ ?_
  calc inner ℂ (D.goodLift ϑ j x) (D.goodLift ϑ j y)
      = inner ℂ x.val (((D.singleLift ϑ j).adjoint ∘ₗ D.singleLift ϑ j) y.val) :=
        (adjoint_inner_right (D.singleLift ϑ j) x.val (D.singleLift ϑ j y.val)).symm
    _ = A * (D.descentPair ϑ j).twistFactor * inner ℂ x (D.rallisOnGood (D.spaceW j) ϑ j y) := by
        rw [h_norm, LinearMap.smul_apply, inner_smul_right]
        rfl

/-- The product, in the order `j = 1, …, m`, of the operators `rallisOnGood` on the target forms for
the twists `ϑ ^ j` and the indices `j`. The `j`-th one is the series of Rallis' formula for the
`j`-th lift at `ϑ ^ j`, which acts as a spherical Hecke operator. -/
def rallisProduct (ϑ : D.MFoldTwist) : End ℂ D.TargetForm :=
  ((List.range D.m).map fun i : ℕ ↦ D.rallisOnGood (D.spaceY 0) (ϑ.pow (i + 1)) (i + 1)).prod

/-- The squared norm of the weighted chain of lifts. The triangle of lifts is a triangular array of
spaces of forms, with theta lifts `triangleLift` from position `(i, n)` to position `(i, n + 1)`;
the flag `false` picks one of the two triangles, the one whose characters are twisted by powers of
`ϑ`. The chain of its first `m` lifts from `Y₀`, each times its weight `triangleGLCard`
(`Exchange.weightedChain`), is taken on the target forms. Its Gram form is `κ ϑ` times a ratio of
group orders, divided by the `m`-th power of the number of matrices modulo `D.twistModulus ϑ 1`
indexed by `D.Y 1 × D.RowIndex`, times the form of `New.Data.rallisProduct`. Here
`triangleGLCard false ϑ n` is the order of the general linear group in the `n`-th place of the
triangle over the residue ring of its modulus, and `D.twistModulus ϑ 1` is the product of the chosen
places and the places of the twist. The statement `HasAbsUpToSomeNormPower κ f` says
`‖κ ϑ‖² = C (normQ ϑ)^k (f ϑ)²` with `C` and `k` independent of `ϑ`; here `f` is the product over
`1 ≤ i < j ≤ m` of `quotientRatio i j`, the ratios of Hecke values of the quotient of the `j`-th and
`i`-th lift characters at `ϑ ^ (j - i)`. -/
lemma exists_inner_weightedChain_eq :
    ∃ κ : D.MFoldTwist → ℂ,
      D.HasAbsUpToSomeNormPower κ (∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j) ∧
      ∀ (ϑ : D.MFoldTwist) (x y : D.TargetForm),
        let u := Exchange.weightedChain (D.triangleGLCard false) (D.triangleLift false) ϑ 0 D.m
        inner ℂ (u x.val.val) (u y.val.val) =
          κ ϑ * (triangleGLCard false ϑ 0 * triangleGLCard false ϑ 1 ^ D.m /
            triangleGLCard false ϑ D.m) /
            (D.triangleFirstLiftMatrixCount false ϑ : ℂ) ^ D.m *
            inner ℂ x (D.rallisProduct ϑ y) := by
  -- By Rallis' formula the Gram form of the first lift in place `i` of the triangle, times
  -- `triangleGLCard false ϑ 0`, is a constant `C i` times the Gram form of the series
  -- `rallisFactor ϑ i` divided by `matrixCard ϑ`. The triangle multiplies these Gram forms.
  let matrixCard (ϑ : D.MFoldTwist) : ℂ := D.triangleFirstLiftMatrixCount false ϑ
  let rallisFactor (ϑ : D.MFoldTwist) (i : ℕ) : End ℂ D.TargetForm :=
    D.rallisOnGood (D.spaceY 0) (ϑ.pow (i + 1)) (i + 1)
  let C := D.triangleFirstLiftRallisFactor false
  have hC_sum (i : ℕ) (hi : i < D.m) (ϑ : D.MFoldTwist)
      (y : D.triangleBase false) (x : D.TriangleForm false 0 0) :
      HasSum (fun γ : D.TriangleCoset false ϑ ↦ C i * D.triangleRallisTerm false ϑ i x y γ)
        (triangleGLCard false ϑ 0 *
          inner ℂ (D.triangleFirstLift false ϑ i x) (D.triangleFirstLift false ϑ i y)) :=
    (D.triangleFirstLiftRallis_spec false i hi ϑ y).2 x
  have h_first (i : ℕ) (hi : i < D.m) (ϑ : D.MFoldTwist) (x : D.PrincipalForm (D.spaceY 0))
      (y : D.TargetForm) :
      triangleGLCard false ϑ 0 *
          inner ℂ (D.triangleLift false ϑ i 0 (D.triangleNegEquiv false i x.val))
            (D.triangleLift false ϑ i 0 (D.triangleNegEquiv false i y.val.val)) =
        C i * inner ℂ x (((matrixCard ϑ)⁻¹ • rallisFactor ϑ i) y).val := by
    have h_series := D.hasSum_inner_rallisOperator (ϑ.pow (i + 1)) (i + 1) (D.spaceY 0) x y.val
    have h_first_series := hC_sum i hi ϑ y.val x.val
    unfold triangleRallisTerm at h_first_series
    rw [← D.triangleFirstLift_apply false ϑ i x.val,
      ← D.triangleFirstLift_apply false ϑ i y.val.val,
      h_first_series.unique ((h_series.div_const (matrixCard ϑ)).mul_left (C i)),
      div_eq_inv_mul, ← inner_smul_right]
    rfl
  obtain ⟨d, h_triangle, h_moduli⟩ := D.exists_isTriangle false
  obtain ⟨κ, hκ, h_inner⟩ := h_triangle.exists_inner_weightedChain_eq (h_moduli rfl)
    (fun ϑ i ↦ (matrixCard ϑ)⁻¹ • rallisFactor ϑ i) (fun i ↦ HasAbsUpToSomeNormPower.const (C i))
      h_first D.m 0 (zero_add D.m)
  refine ⟨κ, hκ, fun ϑ x y ↦ ?_⟩
  have h_prod : ((List.range' 0 D.m).map fun i ↦ (matrixCard ϑ)⁻¹ • rallisFactor ϑ i).prod =
      (matrixCard ϑ)⁻¹ ^ D.m • D.rallisProduct ϑ := by
    simpa [rallisProduct, rallisFactor, Function.comp_def, ← List.range_eq_range'] using
      (List.smul_prod ((List.range D.m).map (rallisFactor ϑ)) (matrixCard ϑ)⁻¹).symm
  rw [div_eq_mul_inv _ (matrixCard ϑ ^ D.m), mul_assoc _ (matrixCard ϑ ^ D.m)⁻¹, ← inv_pow,
    ← inner_smul_right, ← LinearMap.smul_apply, ← h_prod]
  exact h_inner ϑ x.val y

/-- The twist-independent part of the final Gram coefficient is
`card (WeylIndex (D.Y D.m) D.columnsY) * D.lastLevelIndexConstant *
  (D.descentPair .one 1).chosenFactor ^ D.m`.
The three factors are the dimension at the last node, the fixed part of the level index, and the
contribution of the chosen places. -/
def chainGramIndexConstant : ℂ :=
  Fintype.card (WeylIndex (D.Y D.m) D.columnsY) * D.lastLevelIndexConstant *
    (D.descentPair .one 1).chosenFactor ^ D.m

/-- The factor that takes the weighted-chain Gram coefficient to the last level is
`D.chainGramIndexConstant * (Nat.card (D.twistModulus ϑ 0).ResidueRing) ^
  D.lastLevelIndexExponent`.
The general linear group orders in the level index cancel those in the weighted-chain formula. The
remaining `(D.descentPair ϑ 1).twistFactor ^ D.m` appears separately in `exists_inner_chain_eq`. -/
def chainGramIndexFactor (ϑ : D.MFoldTwist) : ℂ :=
  D.chainGramIndexConstant * Nat.card (D.twistModulus ϑ 0).ResidueRing ^ D.lastLevelIndexExponent

/-- The squared norm of the last-level factor is the squared norm of
`D.chainGramIndexConstant` times the modulus norm to the power
`2 * D.lastLevelIndexExponent`. -/
lemma chainGramIndexFactor_spec : D.HasAbsUpToSomeNormPower D.chainGramIndexFactor 1 :=
  .of_norm_sq_eq_mul_card_zpow 0 (‖D.chainGramIndexConstant‖ ^ 2)
    (D.lastLevelIndexExponent * 2) fun ϑ ↦ by
      simp [chainGramIndexFactor, mul_pow, zpow_mul]

/-- The coefficient of the chain Gram form at the last level is the weighted-chain coefficient
times the change-of-level factor. This product was formed inside `exists_inner_chain_eq`. -/
def chainGramCoefficient (κ : D.MFoldTwist → ℂ) (ϑ : D.MFoldTwist) : ℂ :=
  κ ϑ * D.chainGramIndexFactor ϑ

/-- Transfer the absolute-value formula and the weighted Gram form to the last level for the
supplied coefficient `κ`. -/
private lemma chainGramCoefficient_spec {κ : D.MFoldTwist → ℂ}
    (hκ : D.HasAbsUpToSomeNormPower κ (∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j))
    (h_weighted : ∀ (ϑ : D.MFoldTwist) (x y : D.TargetForm),
      let u := Exchange.weightedChain (D.triangleGLCard false) (D.triangleLift false) ϑ 0 D.m
      inner ℂ (u x.val.val) (u y.val.val) =
        κ ϑ * (triangleGLCard false ϑ 0 * triangleGLCard false ϑ 1 ^ D.m /
          triangleGLCard false ϑ D.m) /
          (D.triangleFirstLiftMatrixCount false ϑ : ℂ) ^ D.m *
          inner ℂ x (D.rallisProduct ϑ y)) :
    D.HasAbsUpToSomeNormPower (D.chainGramCoefficient κ)
      (∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j) ∧
    ∀ (ϑ : D.MFoldTwist) (x y : D.TargetForm), inner ℂ (D.Θ ϑ x) (D.Θ ϑ y) =
      D.chainGramCoefficient κ ϑ * (D.descentPair ϑ 1).twistFactor ^ D.m *
        inner ℂ x (D.rallisProduct ϑ y) := by
  -- The index of the last level is `γ * N ^ l * gramFactor ^ m * N_m / (N_0 * N_1 ^ m)`, with `N`
  -- the norm of the modulus and `N_n` the orders `triangleGLCard`.
  have h_index := D.lastLevelIndexFactors_spec
  set γ := D.lastLevelIndexConstant
  set l := D.lastLevelIndexExponent
  simp only [Fintype.card_eq_nat_card] at h_index
  refine ⟨?_, fun ϑ x y ↦ ?_⟩
  · have h_value : D.chainGramCoefficient κ = κ * D.chainGramIndexFactor := rfl
    simpa [h_value] using hκ.mul D.chainGramIndexFactor_spec
  · let matrixCard : ℂ := D.triangleFirstLiftMatrixCount false ϑ
    -- On the target the inner product is the index times a dimension times the Petersson product.
    have h_chain : inner ℂ (D.Θ ϑ x) (D.Θ ϑ y) =
        stdLevelIndex (lastLevel ϑ.toTameChar) * Fintype.card (WeylIndex (D.Y D.m) D.columnsY) *
          (κ ϑ * (triangleGLCard false ϑ 0 * triangleGLCard false ϑ 1 ^ D.m /
            triangleGLCard false ϑ D.m) / matrixCard ^ D.m * inner ℂ x (D.rallisProduct ϑ y)) := by
      rw [← h_weighted ϑ x y]
      exact D.inner_lowerChainAtLevel ϑ x.val y.val
    -- The chosen places and the ranks do not depend on `ϑ`.
    have h_factor : (D.descentPair ϑ 1).gramFactor / matrixCard =
        (D.descentPair .one 1).chosenFactor * (D.descentPair ϑ 1).twistFactor :=
      (D.descentPair ϑ 1).gramFactor_div_card
    -- The orders `triangleGLCard` cancel.
    rw [h_chain, h_index, (div_eq_iff (NeZero.out : matrixCard ≠ 0)).1 h_factor]
    simp [chainGramCoefficient, chainGramIndexFactor, chainGramIndexConstant, γ, l, matrixCard, mul_pow, field]
    have h_order (n : ℕ) := triangleGLCard_cast_ne_zero false ϑ n
    apply (div_eq_iff (mul_ne_zero (mul_ne_zero (h_order D.m) (h_order 0))
      (pow_ne_zero _ (h_order 1)))).2
    ring

/-- The Gram form of the chain. For an `m`-fold twist `ϑ` let `Θ = D.Θ ϑ` be the chain of lifts from
forms on `Y₀` to forms on `Y_m`, restricted to the target forms. There are numbers `c ϑ`, a real `C`
(possibly `0`) and an integer `k` such that for all `ϑ`
* `‖c ϑ‖ ^ 2 = C (Nm Q) ^ k (∏_{1 ≤ i < j ≤ m} quotientRatio i j ϑ) ^ 2` (`HasAbsUpToSomeNormPower`),
* `⟪Θ x, Θ y⟫ = c ϑ * c_Q ^ m * ⟪x, R y⟫` for all target forms `x` and `y`.

Here `Q` is the set of places of `ϑ` and `Nm Q = ϑ.normQ` the product of their norms `q_w`. The
operator `R = D.rallisProduct ϑ` is the product over `1 ≤ j ≤ m` of the series of Rallis' formula
for the `j`-th lift at `ϑ ^ j`. The number `c_Q = (D.descentPair ϑ 1).twistFactor` is
`(Nm Q) ^ (r t) ∏_{w ∈ Q} ∏_{t < i ≤ t + r} (1 - q_w ^ (-i))`, and `quotientRatio i j ϑ` is the
product of the ratios of Hecke values of the quotient of the `j`-th and `i`-th lift characters at
`ϑ ^ (j - i)`.
The proof uses `lastLevelIndexFactors`. -/
theorem exists_inner_chain_eq :
    ∃ c : D.MFoldTwist → ℂ,
      D.HasAbsUpToSomeNormPower c (∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j) ∧
      ∀ (ϑ : D.MFoldTwist) (x y : D.TargetForm), inner ℂ (D.Θ ϑ x) (D.Θ ϑ y) =
        c ϑ * (D.descentPair ϑ 1).twistFactor ^ D.m * inner ℂ x (D.rallisProduct ϑ y) := by
  obtain ⟨κ, hκ, h_weighted⟩ := D.exists_inner_weightedChain_eq
  exact ⟨D.chainGramCoefficient κ, D.chainGramCoefficient_spec hκ h_weighted⟩

/-- Let `ij = (i, j)` be a pair with `1 ≤ i < j ≤ m` and `χ_j = D.untwistedLiftChar j` the character
of the `j`-th lift without twist. Then `quotientRatio i j`, the product of the ratios of Hecke
values of `χ_j / χ_i`, is a ramified ratio: for some fixed `1 ≤ n ≤ m` and some ramified pair (a
character ramified at the chosen places and an integer `z`, the ratios taken at `1, …, z`), its
value at a twist `ϑ` is the product of the ratios of Hecke values of that pair at `ϑ ^ n`. -/
lemma isRamifiedRatio_of_mem_sigma {ij : Σ _ : ℕ, ℕ}
    (hij : ij ∈ (Ioc 0 D.m).sigma fun i : ℕ ↦ Ioc i D.m) :
    D.IsRamifiedRatio (D.quotientRatio ij.1 ij.2) := by
  obtain ⟨h_lt, h_le⟩ : ij.1 < ij.2 ∧ ij.2 ≤ D.m := mem_Ioc.1 (mem_sigma.1 hij).2
  exact isRamifiedRatio_quotientRatio h_lt h_le

/-- The number of pairs `1 ≤ i < j ≤ m` is `m.choose 2`.
The former name `card_sigma_Ioc_le` referred to the bound by the square of the interval size. -/
lemma card_sigma_Ioc (m : ℕ) : #((Ioc 0 m).sigma fun i : ℕ ↦ Ioc i m) = m.choose 2 := by
  simp only [Finset.card_sigma, Nat.card_Ioc, Nat.choose_two_right, ← Finset.sum_range_id]
  refine Finset.sum_bij (fun i _ ↦ m - i) ?_ ?_ ?_ ?_
  · intro i hi
    have := mem_Ioc.1 hi
    exact mem_range.2 (by omega)
  · intro i hi j hj hij
    have := (mem_Ioc.1 hi).2
    have := (mem_Ioc.1 hj).2
    omega
  · intro j hj
    have := mem_range.1 hj
    exact ⟨m - j, mem_Ioc.2 (by omega), by omega⟩
  · simp

/-- At the trivial twist the product of the ratios `quotientRatio i j` over `1 ≤ i < j ≤ m` is
`1`. -/
lemma prod_quotientRatio_one :
    ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j 1 = 1 := by
  rw [prod_sigma']
  exact prod_eq_one fun x hx ↦ (D.isRamifiedRatio_of_mem_sigma hx).apply_one

/-- At every m-fold twist `ϑ : D.MFoldTwist`, the product of the ratios `D.quotientRatio i j ϑ` over
`1 ≤ i < j ≤ m` is nonnegative. -/
lemma prod_quotientRatio_nonneg (ϑ : D.MFoldTwist) :
    0 ≤ ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ := by
  rw [prod_sigma']
  exact prod_nonneg fun x hx ↦ (D.isRamifiedRatio_of_mem_sigma hx).nonneg ϑ

/-- Let `c` satisfy `HasAbsUpToSomeNormPower c f`, that is `‖c ϑ‖² = C (normQ ϑ)^k (f ϑ)²` with `C` and
`k` independent of `ϑ`, where `f` is the product of the ratios of Hecke values `quotientRatio i j`
over `1 ≤ i < j ≤ m`, and let `c 1 ≠ 0`. Then `‖c ϑ / c 1‖` is `normQ ϑ ^ (e / 2)` times the product
of the `quotientRatio i j ϑ`, for an integer `e` independent of the twist `ϑ`. -/
lemma HasAbsUpToNormPower.norm_div_eq_mul_prod_quotientRatio {D : Data P}
    {c : D.MFoldTwist → ℂ} {k : ℤ}
    (h_modulus : D.HasAbsUpToNormPower c
      (∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j) k)
    (hc : c 1 ≠ 0) (ϑ : D.MFoldTwist) :
    ‖c ϑ / c 1‖ = (ϑ.normQ : ℝ) ^ (k / 2 : ℝ) *
      ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ := by
  simpa only [Finset.prod_apply] using h_modulus.norm_div_eq
    (by simp [prod_quotientRatio_one]) (by simp [prod_quotientRatio_nonneg]) hc ϑ

/-- **Norm of the chain.** For an `m`-fold twist `ϑ` let `Θ = D.Θ ϑ` be the chain of lifts from
forms on `Y₀` to forms on `Y_m`, restricted to the target forms. There are a constant `C > 0`, an
integer `e` and numbers `c ϑ` such that for all `ϑ`
* `‖c ϑ‖ = C (Nm Q) ^ (e / 2) ∏_{1 ≤ i < j ≤ m} quotientRatio i j ϑ`, and
* `Θ* Θ = c ϑ * c_Q ^ m * R`.

Here `Q` is the set of places of `ϑ` and `Nm Q = ϑ.normQ` the product of their norms `q_w`. The
operator `R = D.rallisProduct ϑ` is the product over `1 ≤ j ≤ m` of the series of Rallis' formula
for the `j`-th lift at `ϑ ^ j`. The number `c_Q = (D.descentPair ϑ 1).twistFactor` is
`(Nm Q) ^ (r t) ∏_{w ∈ Q} ∏_{t < i ≤ t + r} (1 - q_w ^ (-i))`, and `quotientRatio i j ϑ` is the
product of the ratios of Hecke values of the quotient of the `j`-th and `i`-th lift characters at
`ϑ ^ (j - i)`. -/
theorem exists_adjoint_chain_comp_eq_smul_rallisProduct (D : Data P) :
    ∃ (C : ℝ) (e : ℤ) (c : D.MFoldTwist → ℂ),
      0 < C ∧
      (∀ ϑ : D.MFoldTwist, ‖c ϑ‖ = C * ((ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
        ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ)) ∧
      ∀ ϑ : D.MFoldTwist, (D.Θ ϑ).adjoint ∘ₗ D.Θ ϑ =
        (c ϑ * (D.descentPair ϑ 1).twistFactor ^ D.m) • D.rallisProduct ϑ := by
  -- The Gram form of the chain gives the operator identity. If `c 1 ≠ 0`, divide by `c 1` to get
  -- the modulus of `c`; if `c 1 = 0`, the target forms are zero and any factor serves.
  obtain ⟨c, ⟨e, h_modulus⟩, h_gram⟩ := D.exists_inner_chain_eq
  let ratio (ϑ : D.MFoldTwist) : ℝ := ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ
  by_cases hc_one : c 1 = 0
  · have h_forms_zero (y : D.TargetForm) : y = 0 := by
      have h_inner : inner ℂ (D.Θ 1 y) (D.Θ 1 y) = 0 := by
        rw [h_gram, hc_one, zero_mul, zero_mul]
      have h_image : D.Θ 1 y = 0 := inner_self_eq_zero.1 h_inner
      exact (map_eq_zero_iff (D.Θ 1) (D.injective_Θ 1)).1 h_image
    have h_end (S : End ℂ D.TargetForm) : S = 0 := LinearMap.ext fun y ↦ h_forms_zero (S y)
    have h_norm (ϑ : D.MFoldTwist) :
        ‖(ratio ϑ : ℂ)‖ = 1 * ((ϑ.normQ : ℝ) ^ ((0 : ℤ) / 2 : ℝ) * ratio ϑ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (D.prod_quotientRatio_nonneg ϑ), Int.cast_zero,
        zero_div, Real.rpow_zero, one_mul, one_mul]
    refine ⟨1, 0, fun ϑ ↦ ratio ϑ, one_pos, h_norm, fun ϑ ↦ ?_⟩
    rw [h_end ((D.Θ ϑ).adjoint ∘ₗ D.Θ ϑ), h_end (D.rallisProduct ϑ), smul_zero]
  · have h_div := h_modulus.norm_div_eq_mul_prod_quotientRatio hc_one
    have h_pos : 0 < ‖c 1‖ := norm_pos_iff.2 hc_one
    have h_norm (ϑ : D.MFoldTwist) :
        ‖c ϑ‖ = ‖c 1‖ * ((ϑ.normQ : ℝ) ^ (e / 2 : ℝ) * ratio ϑ) :=
      calc ‖c ϑ‖ = ‖c 1‖ * (‖c ϑ‖ / ‖c 1‖) := (mul_div_cancel₀ ‖c ϑ‖ h_pos.ne').symm
        _ = ‖c 1‖ * ((ϑ.normQ : ℝ) ^ (e / 2 : ℝ) * ratio ϑ) := by rw [← norm_div, h_div]
    have h_inner (ϑ : D.MFoldTwist) (x y : D.TargetForm) :
        inner ℂ x (((D.Θ ϑ).adjoint ∘ₗ D.Θ ϑ) y) =
          inner ℂ x (((c ϑ * (D.descentPair ϑ 1).twistFactor ^ D.m) • D.rallisProduct ϑ) y) := by
      rw [comp_apply, adjoint_inner_right, h_gram, LinearMap.smul_apply, inner_smul_right]
    refine ⟨‖c 1‖, e, c, h_pos, h_norm, fun ϑ ↦ ?_⟩
    exact LinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ h_inner ϑ x y

/-- Divide out the product of the single-lift constants from the chain constant. -/
def chainDeterminantFactor (C : ℝ) (A : Fin D.m → ℂ) : ℝ :=
  C * ‖∏ i, A i‖⁻¹

/-- There are a constant `C > 0` and an integer `e` such that for every `m`-fold twist `ϑ` `det (Θ*
Θ) = (C (Nm Q) ^ (e / 2) ∏_{1 ≤ i < j ≤ m} quotientRatio i j ϑ) ^ d ∏_{1 ≤ j ≤ m} λ_j`. Here
`Θ = D.Θ ϑ` is the chain of lifts from forms on `Y₀` to forms on `Y_m`, restricted to the target
forms (the good forms on `Y₀`, of dimension `d = D.targetDim`), and `det (Θ* Θ)` is
`D.chainDeterminant ϑ`. The factor
`λ_j = D.singleLiftDeterminant (ϑ.pow j) j` is `det (u* u)` for the `j`-th single lift `u` at `ϑ ^ j` on the good forms (`goodLift`), `Nm Q = ϑ.normQ` is the product of the
norms of the places of `ϑ`, and `quotientRatio i j ϑ` is the product of the ratios of Hecke values
of the quotient of the `j`-th and `i`-th lift characters at `ϑ ^ (j - i)`. -/
lemma exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant :
    ∃ (C : ℝ) (e : ℤ), 0 < C ∧ ∀ ϑ : D.MFoldTwist,
      D.chainDeterminant ϑ =
        ((C * ((ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
            ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ) : ℝ) : ℂ) ^ D.targetDim *
          ∏ j ∈ Icc 1 D.m, D.singleLiftDeterminant (ϑ.pow j) j := by
  -- Take determinants in the norms of the chain and of the single lifts. The determinants of the
  -- series and the factor `c_Q` cancel.
  obtain ⟨C, e, c, hC, hc, h_chain⟩ := D.exists_adjoint_chain_comp_eq_smul_rallisProduct
  let index (i : Fin D.m) : D.LiftIndex := ⟨i + 1, by simp⟩
  let A (i : Fin D.m) := D.singleLiftGramConstant (index i)
  have hA_prod : ∏ i, A i ≠ 0 := prod_ne_zero_iff.2 fun i _ ↦ (D.normDet_goodLift_sq_eq (index i)).1
  refine ⟨D.chainDeterminantFactor C A, e, by unfold chainDeterminantFactor; positivity, fun ϑ ↦ ?_⟩
  unfold chainDeterminantFactor
  let cQ : ℂ := (D.descentPair ϑ 1).twistFactor
  let rallisDet (i : ℕ) : ℂ := (D.rallisOnGood (D.spaceY 0) (ϑ.pow (i + 1)) (i + 1)).det
  -- The powers of `ϑ` have the same modulus `Q`, hence the same `c_Q`.
  have h_liftDet (i : Fin D.m) :
      D.singleLiftDeterminant (ϑ.pow (i + 1)) (i + 1) = (A i * cQ) ^ D.targetDim * rallisDet i :=
    (D.normDet_goodLift_sq_eq (index i)).2 (ϑ.pow (i + 1))
  have h_det : (D.rallisProduct ϑ).det = ∏ i : Fin D.m, rallisDet i := by
    simp [rallisProduct, rallisDet, map_list_prod, Function.comp_def, prod_range,
      ← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
  have h_prod : ∏ j ∈ Icc 1 D.m, D.singleLiftDeterminant (ϑ.pow j) j = ∏ i : Fin D.m,
    D.singleLiftDeterminant (ϑ.pow (i + 1)) (i + 1) := by
    rw [← prod_range fun i ↦ D.singleLiftDeterminant (ϑ.pow (i + 1)) (i + 1), range_eq_Ico,
      prod_Ico_add' (fun j ↦ D.singleLiftDeterminant (ϑ.pow j) j) 0 D.m 1,
      zero_add, Ico_add_one_right_eq_Icc]
  have h_eq : D.chainDeterminant ϑ =
      (c ϑ * (∏ i, A i)⁻¹) ^ D.targetDim * ∏ j ∈ Icc 1 D.m, D.singleLiftDeterminant (ϑ.pow j) j := by
    calc D.chainDeterminant ϑ = ((D.Θ ϑ).adjoint ∘ₗ D.Θ ϑ).det := by
          simpa [chainDeterminant] using (D.Θ ϑ).normDet_sq
      _ = (c ϑ * cQ ^ D.m) ^ D.targetDim * ∏ i : Fin D.m, rallisDet i := by
        rw [h_chain, det_smul, h_det]
      _ = (c ϑ * (∏ i, A i)⁻¹) ^ D.targetDim * ∏ i, ((A i * cQ) ^ D.targetDim * rallisDet i) := by
        simp_rw [prod_mul_distrib, prod_pow, prod_mul_distrib, Fin.prod_const]
        rw [← mul_assoc, ← mul_pow]
        field_simp
      _ = _ := by simp_rw [h_prod, h_liftDet]
  -- The determinants are squares of real numbers, so they equal their norms.
  rw [mul_right_comm, ← hc]
  simpa [chainDeterminant, singleLiftDeterminant] using congrArg (fun z : ℂ ↦ (‖z‖ : ℂ)) h_eq


end

end New.Data

end
