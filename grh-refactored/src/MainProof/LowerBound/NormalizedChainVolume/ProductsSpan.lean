module

public import KeyTheorems.ChainVolume.ComparisonOperators.ProductsSpan
public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.KernelClassPairing
public import AutomorphicTheory.Weil.YoungDiagram.Grids.DescentCentres
public import MainProof.Data.GridCentres
public import MainProof.LowerBound.NormalizedChainVolume.IndexCounts
public import MainProof.Data.PrincipalForms
public import MainProof.Data.TwistLevelPlaces
public import MainProof.Data.GradedLiftSpaces
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaLift.SingleLifts.SignedBlockDescentPair
public import AutomorphicTheory.ThetaLift.SingleLifts.DescentPairOfData
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import KeyTheorems.PoincareMap.DiscreteSeries.ArchimedeanCells.ComplexPlace
public import KeyTheorems.ChainVolume.ComparisonOperators.ThetaKernelIsolation
public import AutomorphicTheory.ThetaLift.Weil.HolomorphicTheta.SparseThetaSums
public import AutomorphicTheory.ThetaLift.DiscreteSeries.Holomorphic.ModelFunction
public import AutomorphicTheory.ThetaLift.DiscreteSeries.Holomorphic.PeaksAwayFromCusp
public import MainProof.Data.ComparisonData
public import KeyTheorems.ChainVolume.CarrierForms.ClassSumExchanges
public import KeyTheorems.ChainVolume.CarrierForms.FirstFactorBounds
public import AutomorphicTheory.ThetaLift.SiegelWeil.RallisInner.Reproduction
public import MainProof.Data.CharacterLiftNorm -- shake: keep
public import MainProof.LowerBound.NormalizedChainVolume.LineCoordinates
public import AutomorphicTheory.AutomorphicForm.General.ClassCount

/-!
# Products span

For admissible data D (`AdmissibleData`) and 1 ≤ j ≤ m, let 𝖥_i = `AdmissibleData.traceDatumCarrierPeriod j i` be the functions
on the unitary group of W_j = `AdmissibleData.spaceW j`, one for each choice i, and let θ° be the theta
kernel of (W_j, V°). A good form (`AdmissibleData.GoodForm`) is a form of principal level at the chosen
places in the image of the idempotent `AdmissibleData.e₀`. We show that a good form y on W_j with
∫ y(g) 𝖥_i(g) θ°(g, ·) dg = 0 for all i is zero.

We write λ₁(g) for the first minimum `UnitaryGroups.Space.firstMinimum` of the lattice at g, cut off at 1, |h|
for the largest operator norm `ThetaLift.Rows.maxOpNorm` of a real point h, and m_u for the basic
holomorphic function `DiscreteSeries.holMinorsPi` of a weight u, a quotient of products of minors. A peak
(`ThetaLift.Rows.IsPeak`) of a bounded function is a point where its modulus exceeds half of the supremum.
Suppose y ≠ 0. The peaks of y are not deep in a cusp, and the proof has four steps.

1. The integral 𝖥^g of the carrier times a kernel on (S, W̃) times m_u₁ over the real group of S is
   a combination of the 𝖥_i (`ThetaLift.Rows.exists_sum_thetaKernelPeriod_eq_integral_of_pairedDetProd`).
2. For every combination 𝖥 of the 𝖥_i, the integral of y 𝖥 m_u° over the real group at any point is
   zero (`ThetaLift.Rows.integral_mul_sum_eq_zero_of_staircase_class_pairing`).
3. At every peak g, 𝖥^g(g h) approximates the fixed carrier coefficient integral 𝖥⁰(h),
   with 𝖥⁰(1) ≠ 0 and error controlled by `carrierPeriodApproximationError`.
4. The real test integral and the mean over peaks give vanishing
   (`DiscreteSeries.eq_zero_of_orthogonal_staircase_class_pairing`).

Steps 1 and 3 use only the carrier and the point where the approximation is taken.

## Main definitions and results

* `ThetaLift.Rows.averagedKernelDatum_error_le_of_separation` estimates the error between
  the theta kernel at `(g h, g' h')` and the Weil matrix coefficient `c_Q(h, h')` for the datum
  `averagedKernelDatum` at `g, g'` and a principal square modulus.
* `ThetaLift.Rows.IsPeak.le_firstMinimum_of_mem_rapidOfLevel` bounds the first minimum at
  a peak of a holomorphic form. For the carrier the bound is λ₁(g₁) ≥ (5 b √b)^(−1/2).
* `ThetaLift.Rows.kernelClassPairing`: the pairing of a form on V°, given by its values at the classes,
  with the kernel θ°.

Notions from other files:
* `AdmissibleData.b`: The large scale b of the data, the weight at the b-places, as a real number.
* `ThetaLift.kernelSeparationExponent`: The number n_* = 2ft³, where f is the number of infinite places of E and t = 5r.
* `AdmissibleData.SecondFactorIndex`: The index set of V°: the r indices of W_j and t − 9m − 1 − r further
  ones.
* `Exchange.CarrierIndex`: The index set of the space S of signature (2m, m).
* `AdmissibleData.conjHolomorphicWeight`, `AdmissibleData.kernelWeight`: The weights u of the conjugate of y and
  u° of θ° on W_j. The 𝖥_i have the weight u − u°.

## Relation to the literature

For a finite family of choices with small integral data, a good form on U(W_j) orthogonal to all
products of the twist-free theta forms with theta kernels of the complementary block is zero. This
makes the map Θ° on good forms injective. It is a basis problem, the spanning of a space of forms by
theta series (Eichler, The basis problem for modular forms and the traces of the Hecke operators,
1973; Waldspurger, Engendrement par des séries thêta de certains espaces de formes modulaires,
1978/79; Böcherer, Siegel modular forms and theta series, 1989). It is known that stable-range theta
kernels reach all forms, that maxima of forms avoid the cusps, and that products span for GL(2).
Related work: J.-S. Li, Non-vanishing theorems for the cohomology of certain arithmetic quotients,
1992; Poor–Yuen, Linear dependence among Siegel modular forms, 2000; Khuri-Makdisi, Moduli
interpretation of Eisenstein series, 2012.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift Weil ChainVolume

@[expose] public section

open Selmer

open Exchange

open Exchange

open ThetaLift.Rows Rows

open ThetaLift.Rows

open Exchange

namespace AdmissibleData

/-!
## Approximation by combinations of the 𝖥_i away from the cusps

Here S is the space of signature (2m, m), W̃ = W_j ⊕ (E^j)⁻ ⊕ E^(3m−j) is `AdmissibleData.paddedSpace`,
W♭ = E^(6m+1), and P = `Exchange.paddedMinorProd` is the fixed polynomial on (S, W̃).
-/

section NaturalFormNear

open NumberField Matrix MvPolynomial Finset Norms.L2Operator Rows Fock WeilData Fintype Prod Sum

variable {P : Parameters} {D : AdmissibleData P} (j : D.LiftIndex)

local notation "rowSpace" => signedSpace D.E (D.signsW j)

local notation "untwistedSquareModulus" =>
  AutomorphicForm.LevelPlaces.levelModulus (D.levelPlaces ClassField.TameChar.one) 2 false

local notation "rowNumbering" =>
  Equiv.trans (rowBasisNumber (D.n 0) D.m) (finCongr D.card_rowIndex)

local notation "rowOfNumber" => indexOfNumber rowNumbering (D.k_pos.trans_le D.k_le_r)

local notation "paddedMinorPolynomial" =>
  paddedMinorProd (paddedNegativeRow D.m j D.k rowOfNumber) (fun h : Fin (D.posRank j) ↦ (paddedPositiveRow D.m j (D.posRank j) rowOfNumber) h)
    (fun τ ↦ card (Exchange.DetIndex (fun h : Fin (D.posRank j) ↦ ThetaLift.DescentPair.colsPlus (untwistedDescentPair j) τ h) D.reducedHalfGap) + card (FirstFactorIndex D.RowIndex D.m j) + D.m)
    (fun τ h ↦ ThetaLift.DescentPair.colsPlus (untwistedDescentPair j) τ h)

local notation "paddedRowsSpec" =>
  paddedRows_injective_and_signs rowNumbering (D.signsW j) rfl D.k_pos j.property.left j.property.right D.r_add_one

-- The remaining minors are counted by the diagram columns, the first-factor rank and m.
local notation "paddedDegreeAt" =>
  (fun w : D.Φ ↦ paddedMinorDegreeAt D.m
    (fun h : Fin (D.posRank j) ↦ ThetaLift.DescentPair.colsPlus (untwistedDescentPair j) w h)
    (card (Exchange.DetIndex
      (fun h : Fin (D.posRank j) ↦ ThetaLift.DescentPair.colsPlus (untwistedDescentPair j) w h)
      D.reducedHalfGap) + card (FirstFactorIndex D.RowIndex D.m j) + D.m))

local notation "paddedTotalDegree" => (∑ w : D.Φ, paddedDegreeAt w)

-- The flat kernel has weight (−Δ′; 6m + 1) at every place. The coefficient weights
-- depend on the column count μ₁⁺ of the descent pair: (Δ′; μ₁⁺ + r + 2m) for the
-- holomorphic factor and (0; μ₁⁺ + rank(W̃ ⊕ W♭) + 2m) for the antiholomorphic factor.
local notation "flatWeight" =>
  (fun _ : D.Φ ↦ carrierBlockWeight (m := D.m) (-D.reducedHalfGap) (6 * D.m + 1))

local notation "detColumns" =>
  (fun w : D.Φ ↦ card (Exchange.DetIndex
    (fun h : Fin (D.posRank j) ↦ ThetaLift.DescentPair.colsPlus (untwistedDescentPair j) w h)
    D.reducedHalfGap))

local notation "holWeight" =>
  (fun w : D.Φ ↦ carrierBlockWeight (m := D.m) D.reducedHalfGap (detColumns w + D.r + 2 * D.m))

local notation "antiWeight" =>
  (fun w : D.Φ ↦ carrierBlockWeight (m := D.m) 0
    (detColumns w + card (FirstFactorIndex D.RowIndex D.m j) + 2 * D.m))

/-- The character `carrierChar D.chiZero D.m D.t D.k D.gap j` of the kernels on `(S, W̃)` and `(S, W̃ ⊕ W♭)` has weight
`m - μ₁⁺`, with `μ₁⁺ = #(DetIndex j w)` at the place `w`, and trivial tame part. -/
private lemma carrierChar_hasWeight_sub_card :
    (carrierChar D.chiZero D.m D.t D.k D.gap j).HasWeight (fun w : D.Φ ↦ D.m - card (Exchange.DetIndex (fun h : Fin (D.posRank j) ↦ (untwistedDescentPair j).colsPlus w h) D.reducedHalfGap)) 1 := by
  have h_weight (w : D.Φ) :
      (D.m : ℤ) - card (Exchange.DetIndex (fun h : Fin (D.posRank j) ↦ (untwistedDescentPair j).colsPlus w h) D.reducedHalfGap) = (D.m + firstFactorCharExp D.t D.k j : ℕ) - D.liftWeight j w := by
    have h_det := firstFactorChar_weight_eq_neg_card_detIndex j w
    push_cast
    omega
  simpa only [h_weight] using
    (Exchange.carrierChar_hasWeight D.m D.t D.k D.gap j D.chiZero_hasWeight
      (fun τ ↦ by simpa only [Nat.zero_add] using D.liftWeight_add 0 τ j))

/-- The space `W̃ = W_j ⊕ (E^j)⁻ ⊕ E^(3 m - j)`. -/
noncomputable abbrev paddedSpace : Space D.E (D.RowIndex ⊕ (PadIndex D.m j)) ((padSigns D.m j (D.signsW j))) :=
  (rowSpace).sum ((stdSpace D.E (Fin j)).neg.sum (stdSpace D.E (Fin (2 * D.m + (D.m - j)))))

/-- The product of the carrier and row first-minimum bounds is at least `b⁻¹³`. -/
private lemma inv_pow_le_carrierRowMinimumBounds :
    (D.b ^ 13)⁻¹ ≤ (√(5 * D.b * √D.b))⁻¹ * (√(5 * D.b * D.b ^ 23))⁻¹ :=
  D.le_of_hasLogBound

/-!
## The proof that products span

The good form is called `F`. By the reproducing formula `ThetaLift.Rows.reproducing_formula_modKernel`,
the vanishing pairings give a vanishing integral over the real group.
-/

/-! ## Standard data -/

/-- The carrier tail bound uses the rank of the carrier and the parameter bound
`2 * ⌊5 * D.b⌋₊ + card (CarrierIndex D.m)` at every infinite place. -/
private noncomputable def carrierHolomorphicMinorTailIntegralBound (D : AdmissibleData P) : ℝ :=
  holomorphicMinorTailIntegralBound (card (CarrierIndex D.m))
    (kernelSeparationExponent D.f D.t)
    (fun _ : D.Φ ↦ 2 * ⌊5 * D.b⌋₊ + card (CarrierIndex D.m))

local notation "paddedKernelApproximationError" =>
  separatedLatticeKernelErrorCoefficient paddedTotalDegree
    (2 * kernelSeparationExponent D.f D.t) (D.b ^ 6)

/-- The relative error of the carrier periods is twice the kernel error times the carrier
holomorphic minor tail integral bound. -/
private noncomputable def carrierPeriodApproximationError : ℝ :=
  2 * paddedKernelApproximationError * carrierHolomorphicMinorTailIntegralBound D

local notation "paddedMinorFactorCount(" w ")" =>
  detColumns w + card (FirstFactorIndex D.RowIndex D.m j) + D.m

/-- The standard row rank satisfies `9 * D.m + 3 ≤ card D.RowIndex`, the extra rank
needed for the first factor in the carrier splitting. -/
lemma nine_mul_m_add_three_le_card_rowIndex (D : AdmissibleData P) :
    9 * D.m + 3 ≤ card D.RowIndex := by
  rw [D.card_rowIndex]
  have h_rank := D.r_add_one
  have h_m := D.two_le_m
  have h_k := D.hundred_mul_m_le_k
  omega

/-- The row rank and the padding satisfy `card D.RowIndex + 3 * D.m ≤ D.t`. -/
private lemma card_rowIndex_add_three_mul_m_le_t (D : AdmissibleData P) :
    card D.RowIndex + 3 * D.m ≤ D.t := by
  rw [D.card_rowIndex]
  grind

/-- The separation gap and the ambient rank satisfy `holomorphicKernelGap f t + t ≤ halfGap`. -/
private lemma holomorphicKernelGap_add_t_le_halfGap (D : AdmissibleData P) :
    holomorphicKernelGap D.f D.t + D.t ≤ D.halfGap := by
  rw [holomorphicKernelGap, kernelSeparationExponent_eq]
  exact D.nat_le_of_hasLogBound

/-- Twice the number of padded minor factors at `w` is at most `5 * D.b`. -/
private lemma two_mul_paddedMinorFactorCount_le (w : D.Φ) :
    (2 * paddedMinorFactorCount(w) : ℕ) ≤ 5 * D.b := by
  have h_weight : paddedMinorFactorCount(w) ≤ D.liftWeight j w := by
    refine Exchange.card_detIndex_of_positiveColumnCounts_add_firstFactorIndex_add_le_liftWeightAt
      D.RowIndex (weight := D.weight w) D.k_pos j.property.1 j.2.2 D.k_even
      D.k_add_t_add_one_le_halfGap ?_
    rw [D.card_rowIndex, D.t_eq_five_mul_r]
    have := D.hundred_mul_m_le_k
    have := D.k_le_r
    have := D.k_pos
    omega
  grw [h_weight]
  grind [liftWeight_le_two_mul_b]

/-- The total degree of the padded minor polynomial is at most `D.b * √D.b`. -/
private lemma paddedTotalDegree_le :
    ((paddedTotalDegree : ℕ) : ℝ) ≤ D.b * √D.b := by
  have h_scale : (card D.Φ : ℝ) * (2 * (D.m : ℝ) * (5 * D.b)) ≤ D.b * √D.b := by
    simpa using D.le_of_hasLogBound
  exact (Exchange.sum_paddedMinorDegreeAt_le (m := D.m) (extra := D.reducedHalfGap)
    (fun w (h : Fin (D.posRank j)) ↦ (untwistedDescentPair j).colsPlus w h)
    (card (FirstFactorIndex D.RowIndex D.m j)) (two_mul_paddedMinorFactorCount_le j)).trans h_scale

/-- The product of the carrier tail bounds is nonnegative. -/
private lemma carrierHolomorphicMinorTailIntegralBound_nonneg (D : AdmissibleData P) :
    0 ≤ carrierHolomorphicMinorTailIntegralBound D := by
  unfold carrierHolomorphicMinorTailIntegralBound holomorphicMinorTailIntegralBound
    formalDegreeTailIntegralBound
  positivity

/-- The base `b` of the standard data is at least `2^25`. -/
private lemma two_pow_twentyFive_le_b (D : AdmissibleData P) : (2 : ℝ) ^ 25 ≤ D.b :=
  D.le_of_hasLogBound

/-- The standard rank bound `t` is at least `14`. -/
private lemma fourteen_le_t (D : AdmissibleData P) : 14 ≤ D.t :=
  D.nat_le_of_hasLogBound

/-- The standard upper bound for the formal-degree factor is
`2000 * (t + (2 * (5 * b) + t) + 1)^6 ≤ b^7`. -/
private lemma formalDegreeFactor_le_b_pow_seven (D : AdmissibleData P) :
    (2000 * ((D.t : ℝ) + (2 * (5 * D.b) + D.t) + 1) ^ 6 : ℝ) ≤ D.b ^ 7 :=
  D.le_of_hasLogBound

/-- The tail bound for rank `n ≤ t` and entry bound `2 * ⌊5b⌋₊ + n` is at most `b^d`
at the standard parameters. -/
private lemma holomorphicMinorTailIntegralBound_const_le_pow (D : AdmissibleData P) {n : ℕ}
    (hn : n ≤ D.t) :
    holomorphicMinorTailIntegralBound n (kernelSeparationExponent D.f D.t)
      (fun _ : D.Φ ↦ 2 * ⌊5 * D.b⌋₊ + n) ≤ D.b ^ kernelSeparationExponent D.f D.t := by
  apply holomorphicMinorTailIntegralBound_le_pow hn
    (two_pow_twentyFive_le_b D) (fourteen_le_t D) (formalDegreeFactor_le_b_pow_seven D)
  intro τ
  push_cast
  grw [Nat.floor_le (by positivity), hn]

/-- At the standard parameters, the carrier tail bound is at most `b^d`. -/
private lemma carrierHolomorphicMinorTailIntegralBound_le_pow (D : AdmissibleData P) :
    carrierHolomorphicMinorTailIntegralBound D ≤ D.b ^ kernelSeparationExponent D.f D.t := by
  have h_rank : card (CarrierIndex D.m) ≤ D.t := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    have := card_rowIndex_add_three_mul_m_le_t D
    omega
  exact holomorphicMinorTailIntegralBound_const_le_pow D h_rank

/-- At degree at most `b * √b`, the base of the kernel error is at most `(b^10)⁻¹`. -/
private lemma kernelApproximationBase_le_inv_b_pow_ten (D : AdmissibleData P) :
    100 * (D.b * √D.b + 2 * (2 * kernelSeparationExponent D.f D.t : ℕ)) /
      (D.b ^ 6) ^ 2 ≤ (D.b ^ 10)⁻¹ := by
  rw [kernelSeparationExponent_eq]
  exact D.le_of_hasLogBound

/-- The carrier period error is at most `2 * (b^(19*d))⁻¹`. -/
private lemma carrierPeriodApproximationError_le :
    carrierPeriodApproximationError j ≤ 2 * (D.b ^ (19 * kernelSeparationExponent D.f D.t))⁻¹ := by
  have h_paddedError :
      paddedKernelApproximationError ≤ (D.b ^ (20 * kernelSeparationExponent D.f D.t))⁻¹ := by
    unfold separatedLatticeKernelErrorCoefficient
    calc
      _ ≤ ((D.b ^ 10)⁻¹) ^ (2 * kernelSeparationExponent D.f D.t) := by
        grw [paddedTotalDegree_le j, kernelApproximationBase_le_inv_b_pow_ten D]
      _ = _ := by rw [inv_pow, ← pow_mul]; ring_nf
  unfold carrierPeriodApproximationError
  calc
    _ ≤ 2 * (D.b ^ (20 * kernelSeparationExponent D.f D.t))⁻¹ *
        D.b ^ kernelSeparationExponent D.f D.t := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left h_paddedError (by positivity))
        (carrierHolomorphicMinorTailIntegralBound_le_pow D)
        (carrierHolomorphicMinorTailIntegralBound_nonneg D) (by positivity)
    _ = _ := by
      have hb : 0 < D.b := by positivity
      field_simp
      ring

open ComplexConjugate Parameters Submodule DescentPair
open scoped Matrix

variable {j}

/-- `(4 * Γ + 1) * carrierPeriodApproximationError j < 1` for the row tail bound `Γ`. -/
private lemma carrierPeriodApproximationError_mul_rowTail_lt_one (j : D.LiftIndex)
    (h_rank : card D.RowIndex ≤ D.t) (h_error_nonneg : 0 ≤ carrierPeriodApproximationError j) :
    let Γ := holomorphicMinorTailIntegralBound (card D.RowIndex) (kernelSeparationExponent D.f D.t)
      (fun _ : D.Φ ↦ 2 * ⌊5 * D.b⌋₊ + card D.RowIndex)
    (4 * Γ + 1) * carrierPeriodApproximationError j < 1 := by
  intro Γ
  have hΓ_le : Γ ≤ D.b ^ kernelSeparationExponent D.f D.t :=
    holomorphicMinorTailIntegralBound_const_le_pow D h_rank
  have hb : 10 < D.b := D.lt_of_hasLogBound
  have hd : 0 < kernelSeparationExponent D.f D.t :=
    kernelSeparationExponent_pos (Fintype.card_pos (α := D.Φ)) D.t_odd.pos
  have h_pow : 10 < D.b ^ kernelSeparationExponent D.f D.t :=
    hb.trans_le (le_self_pow₀ (by linarith) hd.ne')
  calc
    _ ≤ (4 * D.b ^ kernelSeparationExponent D.f D.t + 1) *
        (2 * (D.b ^ (19 * kernelSeparationExponent D.f D.t))⁻¹) := by
      gcongr
      exact carrierPeriodApproximationError_le j
    _ < 1 := by
      rw [← mul_assoc, mul_inv_lt_iff₀ (by positivity), one_mul, mul_comm 19, pow_mul D.b]
      calc
        _ < (D.b ^ kernelSeparationExponent D.f D.t) ^ 2 := by nlinarith
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)

/-- A fixed coefficient `F₀` approximates combinations of carrier periods at every row point
whose first minimum is at least `(√(5 * b * b^23))⁻¹`. Its value at `1` is nonzero; the
relative error is small enough for the peak estimate with the row tail bound `Γ`. -/
theorem exists_uniformCarrierPeriodApproximation (bases : Exchange.ShortRowBases D.m D.piM)
    (h_rank : card D.RowIndex ≤ D.t) :
    let Γ := holomorphicMinorTailIntegralBound (card D.RowIndex) (kernelSeparationExponent D.f D.t)
      (fun _ : D.Φ ↦ 2 * ⌊5 * D.b⌋₊ + card D.RowIndex)
    ∃ (F₀ : GInf D.E (D.signsW j) → ℂ) (C error : ℝ), F₀ 1 ≠ 0 ∧
      (∀ h, ‖F₀ h‖ ≤ C) ∧ (4 * Γ + 1) * error < 1 ∧
      ∀ g : UnitaryGroups.G D.E (D.signsW j), (√(5 * D.b * D.b ^ 23))⁻¹ ≤ ((rowSpace).move g).firstMinimum →
        ∃ c : Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM untwistedSquareModulus → ℂ,
          ∀ h : GInf D.E (D.signsW j),
            ‖(∑ i, c i * traceDatumCarrierPeriod (bases := bases) j i (g * (h, 1))) - F₀ h‖ ≤
              (error * ‖F₀ 1‖) * maxOpNorm h ^ (6 * kernelSeparationExponent D.f D.t) := by
  intro Γ
  let trivialTwist : ClassField.Twist D.E (D.M * D.N) := 1
  have h_tame := Exchange.isTameFor_twistedPower j trivialTwist (D.twistModulus trivialTwist.toTameChar 2)
      D.chiM_hasWeight (places_twistModulus (D := D) trivialTwist.toTameChar)
      ((D.levelPlaces trivialTwist.toTameChar).nonempty_levelModulus_places 2 true)
      (D.chiMLocal_zpow_ne_one_iff_isChosen j (by grind) (by grind))
      (Set.disjoint_right.2 fun _ hw ↦
        (ClassField.TameChar.normQ_mem_and_notMem_level_factors
          trivialTwist.toTameChar D.piM D.piM_mul_star (Or.inl hw)).2.1)
  obtain ⟨φ_level, o, ho, φ_hol⟩ :=
    carrierForm_mem_rapidOfLevel_and_isAdelicHol D.m_even h_tame
  have h_carrierGap (w : D.Φ) :
      HasHolGap (1 ⊕ᵥ -1) (0 ⊕ᵥ 3 * D.m : CarrierIndex D.m → ℤ) 1 := by
    simp [HasHolGap]
    grind
  have h_carrierWeight (w : D.Φ) :
      ∀ i : CarrierIndex D.m, |((0 ⊕ᵥ 3 * D.m : CarrierIndex D.m → ℤ) i : ℝ)| ≤ 5 * D.b := by
    simpa [Real.exp_nonneg] using D.le_of_hasLogBound
  have h_carrierLevel := φ_level (P.sqrtNegDInE D.towerExp)
  obtain ⟨g₁, g₁_peak⟩ := exists_isPeak_of_mem_rapidOfLevel h_carrierLevel carrierForm_ne_zero
  have g₁_min := g₁_peak.le_firstMinimum_of_mem_rapidOfLevel (A := 5 * D.b) (A' := √D.b)
    h_carrierLevel ho h_carrierGap h_carrierWeight D.le_of_hasLogBound D.le_of_hasLogBound
    P.star_sqrtNegDInE (by
      simpa [Nat.zero_lt_of_lt P.sixty_four_lt_d] using D.le_of_hasLogBound) φ_hol
  -- At points in the row group with the required first minimum, compare the padded kernel
  -- with the fixed Weil coefficient. Supply the class-sum expansion independently.
  let S := signedSpace D.E (1 ⊕ᵥ -1 : CarrierIndex D.m → ℤˣ)
  let ι : UnitaryGroups.G D.E (D.signsW j) →*
      UnitaryGroups.G D.E (padSigns D.m j (D.signsW j)) :=
    G.sum.comp (MonoidHom.inl _ _)
  let e (h : GInf D.E (D.signsW j)) : GInf D.E (padSigns D.m j (D.signsW j)) :=
    (G.sum ((h, 1), 1)).1
  let X : Set (UnitaryGroups.G D.E (D.signsW j)) :=
    {g | (√(5 * D.b * D.b ^ 23))⁻¹ ≤ ((rowSpace).move g).firstMinimum}
  obtain ⟨h_carrierRank, h_paddedRank⟩ :=
    Exchange.card_carrier_and_padded_le j.property.2 (card_rowIndex_add_three_mul_m_le_t D)
  have h_gap := holomorphicKernelGap_add_t_le_halfGap D
  have h_weights (w : D.Φ) := carrierBlockWeights_bounds_of_halfGap o
    (rank := card (FirstFactorIndex D.RowIndex D.m j)) (detCount := detColumns w)
    h_gap D.t_odd.pos (by
      have h_count : D.reducedHalfGap ≤ detColumns w := by
        simp only [Exchange.DetIndex, Fintype.card_sum, Fintype.card_fin]
        omega
      exact h_count)
  have u₁_dom : ∀ w, IsKDominant (1 ⊕ᵥ -1) o (flatWeight w) :=
    fun w ↦ (h_weights w).1
  have u₁_gap : ∀ w, HasHolGap (1 ⊕ᵥ -1) (flatWeight w) (holomorphicKernelGap D.f D.t) :=
    fun w ↦ (h_weights w).2.1
  let κ (w : D.Φ) : ℕ := paddedMinorFactorCount(w)
  have u₃_le (w : D.Φ) (i : CarrierIndex D.m) : |(antiWeight w i : ℝ)| ≤ 5 * D.b :=
    ((h_weights w).2.2.2.2 i).trans (two_mul_paddedMinorFactorCount_le j w)
  obtain ⟨⟨h_neg_inj, h_pos_inj⟩, h_neg_rows, h_pos_rows⟩ := paddedRowsSpec
  have h_flat : flatWeight =
      fun _ ↦ (-D.reducedHalfGap ⊕ᵥ card (FlatIndex D.m) : CarrierIndex D.m → ℤ) := by
    ext w (_ | _) <;> simp [carrierBlockWeight]
  let f (x : GInf D.E (1 ⊕ᵥ -1 : CarrierIndex D.m → ℤˣ)) := carrierForm D.E D.m (g₁ * (x, 1))
  let negRows := paddedNegativeRow D.m j D.k rowOfNumber
  let posRows (k : Fin (D.posRank j)) := paddedPositiveRow D.m j (D.posRank j) rowOfNumber k
  let posExponent (w : D.Φ) (k : Fin (D.posRank j)) := (untwistedDescentPair j).colsPlus w k
  let Q := Exchange.paddedMinorProd negRows posRows κ posExponent
  let C := polyMatrixCoeff (1 ⊕ᵥ -1) (padSigns D.m j (D.signsW j))
    (fun _ ↦ D.m) (fun w ↦ D.m - detColumns w) Q
  let a : AutChar D.E := upsilonU1 ^ D.m
  let χ := carrierChar D.chiZero D.m D.t D.k D.gap j
  let Ψ (g : X) := ThetaLift.Rows.averagedKernelDatum (S := S) (paddedSpace j)
    a χ untwistedSquareModulus Q g₁ (ι g.val)
  let K (g : X) (x : GInf D.E (1 ⊕ᵥ -1 : CarrierIndex D.m → ℤˣ))
      (y : GInf D.E (padSigns D.m j (D.signsW j))) :=
    modKernel S (paddedSpace j) a χ untwistedSquareModulus (Ψ g) Q
      (g₁ * (x, 1)) (ι g.val * (y, 1))
  obtain ⟨hC_ne, hC_le⟩ := DiscreteSeries.polyMatrixCoeff_ne_zero_and_norm_le
    (1 ⊕ᵥ -1) (padSigns D.m j (D.signsW j)) (fun _ ↦ (D.m : ℤ))
    (fun w ↦ D.m - detColumns w) Q
    (Exchange.paddedMinorProd_ne_zero κ posExponent h_neg_inj (fun k ↦ h_pos_inj k))
  have h_pad : 1 ≤ (((stdSpace D.E (Fin j)).neg.sum
      (stdSpace D.E (Fin (2 * D.m + (D.m - j))))).move 1).firstMinimum := by
    rw [← G.sum.map_one]
    exact (le_inf (Space.one_le_firstMinimum fun _ _ ↦ rfl)
      (Space.one_le_firstMinimum fun _ _ ↦ rfl)).trans inf_le_firstMinimum_sum
  have h_minimum (g : X) :
      (D.b ^ 13)⁻¹ ≤ (S.move g₁).firstMinimum * ((paddedSpace j).move (ι g.val)).firstMinimum := by
    have h_row := (rowSpace).firstMinimum_move_le_sum_of_one_le _ g.val 1 h_pad
    exact inv_pow_le_carrierRowMinimumBounds.trans
      (mul_le_mul g₁_min (g.property.trans h_row) (by positivity) Space.firstMinimum_pos.le)
  have h_approx (g : X) (x : GInf D.E (1 ⊕ᵥ -1 : CarrierIndex D.m → ℤˣ))
      (y : GInf D.E (padSigns D.m j (D.signsW j))) :
      ‖K g x y - C x y‖ ≤ paddedKernelApproximationError *
        (maxOpNorm x * maxOpNorm y) ^ (6 * kernelSeparationExponent D.f D.t) * ‖C 1 1‖ :=
    ThetaLift.Rows.averagedKernelDatum_error_le_of_separation
      untwistedSquareModulus D.piM (D.ideal_untwistedModulus_eq_span (c := 2)) D.piM_mul_star
      P.q₁_mul_alpha_mem P.conductor_mem_differentIdeal
      (ρ := D.b ^ 6) (minimumBound := (D.b ^ 13)⁻¹) (by positivity)
      (fun τ ↦ by simpa [P.phi_weilData_j] using D.le_of_hasLogBound)
      S (paddedSpace j) h_carrierRank h_paddedRank (hasWeight_upsilonU1_pow D.m) (carrierChar_hasWeight_sub_card j)
      (Q := Q) (d := paddedTotalDegree) (by
        intro r y
        simpa only [Q, paddedMinorDegreeAt, Fintype.card_fin, κ, posExponent] using
          Exchange.eval_smul_paddedMinorProd negRows posRows κ posExponent r y)
      (g := g₁) (g' := ι g.val) (h_minimum g) x y
  have h_sum (g : X) :
      ∃ c : Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM untwistedSquareModulus → ℂ,
        ∀ h, ∑ i, c i * traceDatumCarrierPeriod (bases := bases) j i (g.val * (h, 1)) =
          ∫ x, f x * K g x (e h) * holMinorsPi (1 ⊕ᵥ -1) flatWeight x := by
    obtain ⟨c, hc⟩ := ThetaLift.Rows.exists_sum_thetaKernelPeriod_eq_integral_of_pairedDetProd
      (d := D.reducedHalfGap) ho S (paddedSpace j) untwistedSquareModulus
      (D.ideal_untwistedModulus_eq_span (c := 2))
      ((D.levelPlaces ClassField.TameChar.one).nonempty_levelModulus_places 2 false)
      (hasWeight_upsilonU1_pow D.m) (carrierChar_hasWeight_sub_card j) (Ψ g) Q
      (UnitaryGroups.Space.classBasisRows bases) (fun c ↦ by simp [UnitaryGroups.Space.classBasisRows])
      (carrierForm D.E D.m) g₁ (φ_level (D.piM ^ 2))
      (integrable_holMinorsPi (t := D.t) h_carrierRank
        ⟨ho, fun τ ↦ (congrFun h_flat τ) ▸ u₁_dom τ,
          fun τ ↦ (congrFun h_flat τ) ▸ u₁_gap τ⟩)
    refine ⟨c, fun h ↦ ?_⟩
    have h_point : ι (g.val * (h, 1)) = ι g.val * (e h, 1) := by
      rw [map_mul]
      exact congrArg (ι g.val * ·) (Prod.ext rfl ((U.sum Matrix.fromBlocks_one).map_one))
    refine (hc (ι (g.val * (h, 1)))).trans ?_
    simp only [h_point, ← h_flat, K, f, Ψ]
    rfl
  let carrierDegree : D.Φ → ℕ := fun _ ↦ 2 * ⌊5 * D.b⌋₊ + card (CarrierIndex D.m)
  have h_carrierDegree (τ : D.Φ) (i : CarrierIndex D.m) :
      |2 * antiWeight τ i + twoRho (-o) ⊤ i| ≤ carrierDegree τ :=
    abs_two_mul_add_twoRho_le_of_abs_le o (antiWeight τ) i (u₃_le τ i)
  have hε : 0 ≤ paddedKernelApproximationError := by
    unfold separatedLatticeKernelErrorCoefficient
    positivity
  have h_dom₂ (w : D.Φ) : IsKDominant (1 ⊕ᵥ -1) o (holWeight w) := by
    simp [carrierBlockWeight, IsKDominant]
  have h_weight : antiWeight =
      (fun _ ↦ (0 ⊕ᵥ 3 * D.m : (CarrierIndex D.m) → ℤ)) + flatWeight +
        holWeight := by
    ext w (_ | _) <;>
      simp [carrierBlockWeight, -card_sum,
        Exchange.card_firstFactorIndex (R := D.RowIndex) j.2.2, D.card_rowIndex]
    omega
  have h_neg_before : Exchange.negCount (D.signsW j) = D.m - j :=
    DiscreteSeries.negCount_signsWAt_of_rank_add_one D.basisNumber D.r_add_one j.2.1 j.2.2
  have h_neg : Exchange.negCount ((padSigns D.m j (D.signsW j))) = D.m := by
    simp [padSigns_eq_sum, h_neg_before, j.2.2]
  let ν (w : D.Φ) : ℕ := ∑ k : Fin (D.posRank j), (untwistedDescentPair j).colsPlus w k
  -- Entry by entry, `holWeight` is the weight `(-ν; rank W̃ - m) + μ₁⁺` and
  -- `antiWeight` is the weight `(0; κ + m)`.
  have h_holWeight : holWeight = fun (w : D.Φ) (i : (CarrierIndex D.m)) ↦
      if (1 ⊕ᵥ -1 : _ → ℤˣ) i = 1 then (-ν w + (D.m - (D.m - detColumns w)) : ℤ)
      else (card (D.RowIndex ⊕ PadIndex D.m j) - D.m : ℕ) + (D.m - (D.m - detColumns w)) := by
    ext w (_ | _)
    · simp [ν, carrierBlockWeight]
    · have hj : (j : ℕ) ≤ D.m := j.2.2
      simp [carrierBlockWeight, ↓card_rowIndex]
      omega
  have h_antiWeight : antiWeight = fun (w : D.Φ) (i : (CarrierIndex D.m)) ↦
      if (1 ⊕ᵥ -1 : _ → ℤˣ) i = 1 then (0 : ℤ) else κ w + D.m := by
    ext w (_ | _)
    · simp [carrierBlockWeight]
    · simp [κ, carrierBlockWeight]
      ring
  have h_reproduction := DiscreteSeries.integral_mul_paddedMinorProd_coefficient
    (s := padSigns D.m j (D.signsW j)) (f := f) (u₁ := flatWeight)
    negRows posRows κ posExponent h_neg_rows (fun k ↦ h_pos_rows k)
    (fun _ ↦ D.m) (fun w ↦ D.m - detColumns w) ho (φ_hol g₁) u₁_dom
  dsimp only at h_reproduction
  rw [h_neg, ← h_holWeight, ← h_antiWeight] at h_reproduction
  obtain ⟨h_coefficient_ne, h_coefficient_bound, h_period_approx⟩ :=
    DiscreteSeries.coefficientIntegral_spec_of_kernel_approximation
      (t := D.t) (f := f) h_carrierRank
      ⟨ho, fun w ↦ (h_weights w).2.2.1, fun w ↦ (h_weights w).2.2.2.1⟩
      ⟨ho, u₁_dom, u₁_gap⟩ h_carrierDegree
      (φ_hol g₁).continuous (by simpa only [f, mk_one_one, mul_one] using g₁_peak.ne_zero)
      (fun x ↦ by simpa only [f, mk_one_one, mul_one] using g₁_peak.norm_le (g₁ * (x, 1)))
      C (fun y ↦ by dsimp only [C]; fun_prop [polyMatrixCoeff])
      hC_ne hC_le e (by simp [e, mk_one_one])
      (maxOpNorm_blockSumOne_le (-1 ⊕ᵥ 1 : PadIndex D.m j → ℤˣ))
      (h_reproduction
        (fun w ↦ by rw [← congrFun h_holWeight w]; exact h_dom₂ w)
        (fun w ↦ by rw [← congrFun h_antiWeight w]; exact (h_weights w).2.2.1)
        h_weight)
      K (fun i g h ↦ traceDatumCarrierPeriod (bases := bases) j i (g.val * (h, 1)))
      (fun _ _ ↦ by dsimp only [K]; fun_prop [modKernel]) hε h_approx h_sum
  have h_error_nonneg : 0 ≤ carrierPeriodApproximationError j := by
    unfold carrierPeriodApproximationError
    exact mul_nonneg (mul_nonneg (by positivity) hε)
      (carrierHolomorphicMinorTailIntegralBound_nonneg D)
  let F₀ (h : GInf D.E (D.signsW j)) :=
    DiscreteSeries.weightedCoefficientIntegral f C (holMinorsPi (1 ⊕ᵥ -1) flatWeight) (e h)
  let bound := DiscreteSeries.weightedCoefficientIntegralBound (f 1) (C 1 1)
    (carrierHolomorphicMinorTailIntegralBound D) (∫ h, ‖holMinorsPi (1 ⊕ᵥ -1) antiWeight h‖ ^ 2)
  refine ⟨F₀, bound, carrierPeriodApproximationError j, h_coefficient_ne, h_coefficient_bound,
    carrierPeriodApproximationError_mul_rowTail_lt_one j h_rank h_error_nonneg, ?_⟩
  exact fun g hg ↦ h_period_approx ⟨g, hg⟩

end NaturalFormNear

open NumberField Matrix MvPolynomial Finset Norms.L2Operator Rows Fock WeilData Fintype Prod Sum

variable {P : Parameters} {D : AdmissibleData P}

local notation "untwistedSquareModulus" =>
  AutomorphicForm.LevelPlaces.levelModulus (D.levelPlaces ClassField.TameChar.one) 2 false

end AdmissibleData
