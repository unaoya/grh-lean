module

public import AutomorphicTheory.AutomorphicForm.Adelic.TraceFormula.OrbitalUnfolding
public import Representations.DiscreteSeries.StationaryPeriod
public import New.YoungDiagram.Grids.SteepNumbering
public import New.LowerBound.AuxiliaryForms.DeepLevelPeriods
public import Representations.DiscreteSeries.SteepParameters
public import New.YoungDiagram.Indices.RowIndices
public import New.AutomorphicForm.Levels.ChosenLevel
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import New.NumberTheory.Sizes.ArithmeticScaleBounds
public import New.Setting.Sizes.ScaleAndTowerBounds
public import New.NumberTheory.Twists.TameCharacters
public import New.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import New.YoungDiagram.Weights.Weights
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import New.YoungDiagram.Grids.Parameters
public import New.LowerBound.GridPaths.PathData
public import New.ThetaLift.LowerRow.RowChain -- shake: keep

/-!
# Decay and majorants for deep-level restriction

The local coefficient bounds control their product at the infinite places.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

open PoincareMap

section DeepLevelTest

open New MeasureTheory Matrix Finset Fintype Norms.L2Operator ComplexConjugate Space DiscreteSeries
  U

variable {P : Parameters} {D : Data P} (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]
  {s : n → ℤˣ} {V : Space D.E n s} (A : ℕ) {L N : ℕ}

open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange ThetaLift.Exchange UnitaryGroups.Exchange Weil.Exchange in
/-- A Lipschitz bound under left translation for the product over the infinite places `w` of the
conjugate matrix coefficients `(l w).dsCoeff`. The parameters `l w` are integer vectors with entries
bounded by `L` and large gaps: entries of `l w / 2` with different signs differ by at least
`500 n³ + 4 A`. If `β` bounds `2000 (card n + L + 1)⁶` and the number `D.f` of infinite places and
`u` is a real point within `δ` of `1`, the values at `u⁻¹ * z` and `z` differ by at most `β² δ`. -/
lemma New.Exchange.norm_prod_conj_dsCoeff_inv_mul_sub_le {β δ : ℝ}
    {l : NumberField.InfinitePlace D.E → HCParam s}
    (h_gap : ∀ w : NumberField.InfinitePlace D.E, (l w).HasLargeGap (4 * A))
    (hl : ∀ (w : NumberField.InfinitePlace D.E) (i : n), |l w i| ≤ L)
    (hβ : 2000 * (card n + L + 1) ^ 6 ≤ β) (hfβ : D.f ≤ β) {u : GInf D.E s} (hu : dist u 1 ≤ δ)
    (z : GInf D.E s) :
    ‖∏ w : NumberField.InfinitePlace D.E, conj ((l w).dsCoeff ((u⁻¹ * z) w)) -
      ∏ w : NumberField.InfinitePlace D.E, conj ((l w).dsCoeff (z w))‖ ≤ β * (β * δ) := by
  -- The local Lipschitz constant is `100 * (card n + L + 1)^5`, absorbed by the bound on `β`.
  -- There are at most `β` factors, each of norm at most `1`.
  have β_nonneg : 0 ≤ β := hβ.trans' (by positivity)
  have δ_nonneg : 0 ≤ δ := dist_nonneg.trans hu
  let c (g : GInf D.E s) (w : NumberField.InfinitePlace D.E) : ℂ := conj ((l w).dsCoeff (g w))
  have factor_le (w : NumberField.InfinitePlace D.E) : ‖c (u⁻¹ * z) w - c z w‖ ≤ β * δ := by
    have const_le : (100 * (card n + L + 1) ^ 5 : ℝ) ≤ β := hβ.trans' (mod_cast by lia)
    -- `conj (dsCoeff g) = dsCoeff g⁻¹`, and `dsCoeff` is Lipschitz under right translation.
    calc ‖c (u⁻¹ * z) w - c z w‖
      _ = ‖(l w).dsCoeff ((z w)⁻¹ * u w : USign s) - (l w).dsCoeff ((z w)⁻¹ : USign s)‖ := by
        simp_rw [c, ← dsCoeff_inv (h_gap w), Pi.mul_apply, Pi.inv_apply, _root_.mul_inv_rev,
          inv_inv]
      _ ≤ 100 * (card n + L + 1) ^ 5 * ‖(u w : Matrix n n ℂ) - 1‖ :=
        norm_dsCoeff_sub_le (hg := h_gap w) (hl w) _ _
      _ ≤ β * δ := by
        gcongr
        exact (dist_eq_norm _ _).symm.trans_le ((dist_le_pi_dist u 1 w).trans hu)
  have sub_le : ‖c (u⁻¹ * z) - c z‖ ≤ β * δ := (pi_norm_le_iff_of_nonempty _).2 factor_le
  have norm_le_one (g : GInf D.E s) : ‖c g‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonempty _).2 fun w ↦ by simp [c, norm_dsCoeff_le_one (h_gap w)]
  -- `prodMap` is the product map `c ↦ ∏ w, c w`, multilinear of norm `1`.
  let prodMap : ContinuousMultilinearMap ℂ (fun _ : NumberField.InfinitePlace D.E ↦ ℂ) ℂ :=
    .mkPiAlgebra ℂ (NumberField.InfinitePlace D.E) ℂ
  calc ‖prodMap (c (u⁻¹ * z)) - prodMap (c z)‖
    _ ≤ ‖prodMap‖ * D.f * max ‖c (u⁻¹ * z)‖ ‖c z‖ ^ (D.f - 1) * ‖c (u⁻¹ * z) - c z‖ :=
      prodMap.norm_image_sub_le _ _
    _ ≤ ‖prodMap‖ * β * 1 ^ (D.f - 1) * (β * δ) := by
      grw [norm_le_one, norm_le_one, max_self, hfβ, sub_le]
    _ = β * (β * δ) := by simp [prodMap]

open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange ThetaLift.Exchange UnitaryGroups.Exchange Weil.Exchange in
/-- The type kernel is the product of the formal degrees times the product of the conjugate
matrix coefficients with both translating points equal to the identity. -/
lemma New.Exchange.typeKernel_eq_formalDegreeProduct_mul {E n : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ}
    (l : NumberField.InfinitePlace E → HCParam s) (g : GInf E s) :
    typeKernel l s g =
      (∏ w : NumberField.InfinitePlace E, ((l w).formalDegree : ℂ)) *
        translatedCoeff l 1 1 g := by
  simp [typeKernel, dsKernel, translatedCoeff, Finset.prod_mul_distrib]

variable {n A} {β m : ℝ}

open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange ThetaLift.Exchange UnitaryGroups.Exchange Weil.Exchange in
/-- The size conditions of the vanishing criterion for a space of rank `card n` over the field `D.E`
of the data `D`. The exponent `A` dominates the rank, the exponent `N` of a lower bound
`v * β ^ (-N)`, with `v` a volume, for local pairings of matrix coefficients, and the real
dimension; `β` dominates the constants, among them the cusp constant
`cuspConst D.E n D.cyclotomicConductor` and the bound `L` of the parameters; `m` is at least a large
power of `β`; and the generator of the deep level is large against `m` at every infinite place `w`,
with embedding `Φ w`. The radius `m` is a real number, not the number `D.m` of lifts. -/
structure New.Exchange.HasDeepLevelSizes (D : Data P) (n : Type) [Fintype n] (A L N : ℕ)
    (β m : ℝ) : Prop where
  /-- `A` is large against the square of the rank. -/
  rank_sq_lt : 8 * (card n + 1) ^ 2 < A
  /-- `A` exceeds the exponent `N` of the lower bound for the local pairings. -/
  exponent_lt : N < A
  /-- `A` exceeds by `2` or more the real dimension of a space of rank `card n + 1` over `E ⊗ ℝ`. -/
  dim_le : 2 * D.f * (card n + 1) + 2 ≤ A
  /-- `β` bounds the constant of the cusp estimate: `D.M` is the level and `cuspConst` depends on
  the rank and on the number `D.cyclotomicConductor` in the different of `D.E`. -/
  cuspConst_sq_le : D.M * cuspConst D.E n D.cyclotomicConductor ^ 2 ≤ β
  /-- `β` bounds `2000 * (card n + L + 1)^6`, which controls both the local Lipschitz constant
  and the polynomial factor in the integral of the local tail. -/
  rank_pow_le : 2000 * (card n + L + 1) ^ 6 ≤ β
  /-- `β` bounds the number of infinite places. -/
  places_le : D.f ≤ β
  /-- `m` is at least a large power of `β`. -/
  pow_le : β ^ (20 * A * (D.f + 1)) ≤ m
  /-- The level is deep: its generator is large at every infinite place. -/
  pow_le_norm_gridLevelGen : ∀ w : NumberField.InfinitePlace D.E,
    m ^ (3 * card n + 2) ≤ ‖Φ w D.gridLevelGen.val‖

section Sizes
omit [Nonempty n]

section

omit [DecidableEq n]

open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange ThetaLift.Exchange UnitaryGroups.Exchange Weil.Exchange in
lemma New.Exchange.HasDeepLevelSizes.sixteen_le
    (h_size : Exchange.HasDeepLevelSizes D n A L N β m) : 16 ≤ β :=
  h_size.rank_pow_le.trans' (mod_cast by lia)

open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange ThetaLift.Exchange UnitaryGroups.Exchange Weil.Exchange in
/-- The size conditions for the deep level force the constant `β` to be at most the radius `m`,
which is at least a power of `β`. -/
lemma New.Exchange.HasDeepLevelSizes.beta_le_m (h_size : Exchange.HasDeepLevelSizes D n A L N β m) :
    β ≤ m := by
  have one_le : 1 ≤ β := by linarith [h_size.sixteen_le]
  have hA : N < A := h_size.exponent_lt
  exact (le_self_pow₀ one_le (by lia)).trans h_size.pow_le

open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange ThetaLift.Exchange UnitaryGroups.Exchange Weil.Exchange in
/-- The comparison of constants behind `integral_typeKernelMajorant_le`. Of the size conditions for
the deep level it uses `8 (card n + 1)² < A`, `N < A`, `2000 (card n + L + 1)⁶ ≤ β` and
`β ^ (20 A (D.f + 1)) ≤ m`. The left side is the `D.f`-th power of the local integral bound
`integral_tail_le`. In the denominator, `16 * β` is used in the halving estimate, and
`(β ^ N * (2 * β) ^ (3 * A)) ^ D.f` accounts for the local period and growth estimates. -/
lemma New.Exchange.HasDeepLevelSizes.pow_places_le_div
    (h_size : Exchange.HasDeepLevelSizes D n A L N β m) :
    (8 * (2000 * (card n + L + 1) ^ 6) ^ (2 * card n ^ 2) * 2 ^ (2 * A)) ^ D.f ≤
      m / (16 * β) / (β ^ N * (2 * β) ^ (3 * A)) ^ D.f := by
  have hA : 8 * (card n + 1) ^ 2 < A := h_size.rank_sq_lt
  have hN : N < A := h_size.exponent_lt
  have hβ₁₆ : 16 ≤ β := h_size.sixteen_le
  have exponent_le : 1 + 2 * card n ^ 2 + 2 * A + (N + 2 * (3 * A)) ≤ 20 * A := by nlinarith
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  calc
    _ ≤ (β * β ^ (2 * card n ^ 2) * β ^ (2 * A)) ^ D.f * (β ^ N * (β * β) ^ (3 * A)) ^ D.f *
        (β * β) := by
      gcongr
      exacts [by linarith, h_size.rank_pow_le, by linarith, by linarith]
    _ = β ^ ((1 + 2 * card n ^ 2 + 2 * A + (N + 2 * (3 * A))) * D.f + 2) := by ring
    _ ≤ β ^ (20 * A * (D.f + 1)) :=
      pow_le_pow_right₀ (by linarith) (by nlinarith [Nat.mul_le_mul_right D.f exponent_le])
    _ ≤ m := h_size.pow_le

end

open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange ThetaLift.Exchange UnitaryGroups.Exchange Weil.Exchange in
/-- Under the size conditions `HasDeepLevelSizes`, `D.M * κ²` is at most `β ≤ m`. Here
`κ = cuspConst D.E n D.cyclotomicConductor` is the constant of the cusp estimate
`IsForm.norm_le_of_firstMinimum_lt`. So where `V.firstMinimum` is at least the threshold
`(m⁻² / (D.M κ²)) ^ card n` of that estimate, `m² ≤ m ^ (3 card n + 2) * V.firstMinimum`. -/
lemma New.Exchange.HasDeepLevelSizes.sq_le_pow_mul_firstMinimum
    (h_size : Exchange.HasDeepLevelSizes D n A L N β m)
    (h_large : (m⁻¹ ^ 2 / (D.M * cuspConst D.E n D.cyclotomicConductor ^ 2)) ^ card n ≤
      V.firstMinimum) :
    m ^ 2 ≤ m ^ (3 * card n + 2) * V.firstMinimum := by
  have m_ge : 16 ≤ m := h_size.sixteen_le.trans h_size.beta_le_m
  have const_le : D.M * cuspConst D.E n D.cyclotomicConductor ^ 2 ≤ m :=
    h_size.cuspConst_sq_le.trans h_size.beta_le_m
  have const_pos : 0 < D.M * cuspConst D.E n D.cyclotomicConductor ^ 2 := by
    grw [← one_le_cuspConst]
    simp [NeZero.pos]
  calc m ^ 2
    _ = m ^ (3 * card n + 2) * (m⁻¹ ^ 2 / m) ^ card n := by
      rw [show m⁻¹ ^ 2 / m = (m ^ 3)⁻¹ by field, inv_pow, ← pow_mul, pow_add]
      field
    _ ≤ m ^ (3 * card n + 2) * V.firstMinimum := by grw [← h_large, const_le]

end Sizes

open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange ThetaLift.Exchange UnitaryGroups.Exchange Weil.Exchange in
/-- The function `u ↦ ∏_w deg(l w) (2 / ‖u w‖) ^ (2 A)` on the real points, with `deg` the formal
degree. It is a majorant of `‖typeKernel l s‖` that keeps half of its decay when the parameters
`l w` have large gaps for `4 A`. -/
noncomputable def New.Exchange.typeKernelMajorant (l : NumberField.InfinitePlace D.E → HCParam s)
    (A : ℕ) (u : GInf D.E s) : ℝ :=
  ∏ w : NumberField.InfinitePlace D.E, (l w).formalDegree * (2 / ‖(u w).val.val‖) ^ (2 * A)

-- Keeps definitional checks from unfolding the finite sums.
open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange ThetaLift.Exchange UnitaryGroups.Exchange Weil.Exchange in
/-- Let the parameters `l w` have large gaps for `4 A` and entries bounded by `L`. Then
`typeKernelMajorant l A`, the product over the infinite places `w` of the formal degree of `l w`
times `(2 / ‖u w‖) ^ (2 A)`, is integrable over the real points `u`. Under the size conditions for
the deep level, where `β` dominates the constants, `β ^ N` is the loss in the local pairings and
`m` is at least a large power of `β`, its integral is at most
`m / (16 β) / (β ^ N (2 β) ^ (3 A)) ^ D.f`, with `D.f` the number of infinite places. -/
lemma New.Exchange.integral_typeKernelMajorant_le {l : NumberField.InfinitePlace D.E → HCParam s}
    (h_size : HasDeepLevelSizes D n A L N β m)
    (h_gap : ∀ w : NumberField.InfinitePlace D.E, (l w).HasLargeGap (4 * A))
    (hl : ∀ (w : NumberField.InfinitePlace D.E) (i : n), |l w i| ≤ L) :
    Integrable (typeKernelMajorant l A) ∧
    ∫ u : GInf D.E s, typeKernelMajorant l A u ≤
      m / (16 * β) / (β ^ N * (2 * β) ^ (3 * A)) ^ D.f := by
  have hA : 8 * (card n + 1) ^ 2 < A := h_size.rank_sq_lt
  let factor (w : NumberField.InfinitePlace D.E) (g : USign s) : ℝ :=
    (l w).formalDegree * (2 / ‖(g : Matrix n n ℂ)‖) ^ (2 * A)
  let C : ℝ := 8 * (2000 * (card n + L + 1) ^ 6) ^ (2 * card n ^ 2) * 2 ^ (2 * A)
  have tail (w : NumberField.InfinitePlace D.E) :
      Integrable (factor w) ∧ ∫ g : USign s, factor w g ≤ C :=
    integral_tail_le (hg := h_gap w) (hl w) (2 * A) (by lia)
  refine ⟨.fintype_prod fun w ↦ (tail w).left, ?_⟩
  calc ∫ u : GInf D.E s, ∏ w, factor w (u w)
    _ = ∏ w, ∫ g : USign s, factor w g := integral_fintype_prod_volume_eq_prod factor
    _ ≤ C ^ D.f := (prod_le_prod₀ (fun w _ ↦ by positivity [formalDegree_pos (h_gap w)])
      fun w _ ↦ (tail w).right).trans_eq (by rw [prod_const, card_univ])
    _ ≤ m / (16 * β) / (β ^ N * (2 * β) ^ (3 * A)) ^ D.f := h_size.pow_places_le_div

open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange ThetaLift.Exchange UnitaryGroups.Exchange Weil.Exchange in
/-- The kernel `typeKernel l s` varies slowly. Let the parameters `l w` have large gaps for `4 A`
and entries bounded by `L`, and assume the size conditions `HasDeepLevelSizes D n A L N β m`: `β`
dominates the constants and `m` is at least a large power of `β`. For a real point `u` within
`m⁻¹ ^ 2` of `1`, the values of the kernel at `u⁻¹ * z` and `z` differ by at most `β / m` times the
sum of the values at these points of `typeKernelMajorant l A`, the function
`u ↦ ∏ w, deg(l w) (2 / ‖u w‖) ^ (2 A)` with `deg` the formal degree. -/
lemma New.Exchange.norm_typeKernel_inv_mul_sub_le {l : NumberField.InfinitePlace D.E → HCParam s}
    (h_size : HasDeepLevelSizes D n A L N β m)
    (h_gap : ∀ w : NumberField.InfinitePlace D.E, (l w).HasLargeGap (4 * A))
    (hl : ∀ (w : NumberField.InfinitePlace D.E) (i : n), |l w i| ≤ L)
    {u : GInf D.E s} (hu : dist u 1 ≤ m⁻¹ ^ 2) (z : GInf D.E s) :
    ‖typeKernel l s (u⁻¹ * z) - typeKernel l s z‖ ≤
      (typeKernelMajorant l A (u⁻¹ * z) + typeKernelMajorant l A z) * (β / m) := by
  have hβ₁₆ : 16 ≤ β := h_size.sixteen_le
  have m_ge : 16 ≤ m := hβ₁₆.trans h_size.beta_le_m
  let deg : ℝ := ∏ w, (l w).formalDegree
  let ψ (g : GInf D.E s) : ℂ := ∏ w, conj ((l w).dsCoeff (g w))
  let decay (g : GInf D.E s) : ℝ := ∏ w, (2 / ‖(g w : Matrix n n ℂ)‖) ^ (2 * A)
  have deg_pos : 0 < deg := prod_pos fun w _ ↦ formalDegree_pos (h_gap w)
  have kernel_eq (g : GInf D.E s) : typeKernel l s g = deg * ψ g := by
    simpa [translatedCoeff, deg, ψ] using typeKernel_eq_formalDegreeProduct_mul l g
  have majorant_eq (g : GInf D.E s) : typeKernelMajorant l A g = deg * decay g := prod_mul_distrib
  have ψ_le (g : GInf D.E s) : ‖ψ g‖ ≤ decay g ^ 2 :=
    calc ‖ψ g‖
      _ = ∏ w, ‖(l w).dsCoeff (g w)‖ := by simp only [ψ, norm_prod, RCLike.norm_conj]
      _ ≤ ∏ w, (2 / ‖(g w : Matrix n n ℂ)‖) ^ (4 * A) := by
        gcongr with w
        exact norm_dsCoeff_le_pow (h_gap w) le_add_self (g w)
      _ = decay g ^ 2 := by simp only [decay, ← prod_pow, ← pow_mul]; ring_nf
  have lipschitz : ‖ψ (u⁻¹ * z) - ψ z‖ ≤ β * (β * m⁻¹ ^ 2) :=
    norm_prod_conj_dsCoeff_inv_mul_sub_le n A h_gap hl h_size.rank_pow_le h_size.places_le hu z
  have ψ_sub_le : ‖ψ (u⁻¹ * z) - ψ z‖ ≤ (decay (u⁻¹ * z) + decay z) * (β / m) := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    calc ‖ψ (u⁻¹ * z) - ψ z‖ ^ 2
      _ ≤ β * (β * m⁻¹ ^ 2) * (decay (u⁻¹ * z) ^ 2 + decay z ^ 2) := by
        rw [sq ‖_‖]
        nth_grw 1 [lipschitz, norm_sub_le, ψ_le, ψ_le]
      _ ≤ β * (β * m⁻¹ ^ 2) * (decay (u⁻¹ * z) + decay z) ^ 2 := by
        gcongr
        exact pow_add_pow_le (by positivity) (by positivity) two_ne_zero
      _ = ((decay (u⁻¹ * z) + decay z) * (β / m)) ^ 2 := by ring
  calc ‖typeKernel l s (u⁻¹ * z) - typeKernel l s z‖
    _ = deg * ‖ψ (u⁻¹ * z) - ψ z‖ := by
      rw [kernel_eq, kernel_eq, ← mul_sub, norm_mul, Complex.norm_of_nonneg deg_pos.le]
    _ ≤ deg * ((decay (u⁻¹ * z) + decay z) * (β / m)) := by gcongr
    _ = _ := by rw [majorant_eq, majorant_eq, ← mul_add, mul_assoc]

end DeepLevelTest
