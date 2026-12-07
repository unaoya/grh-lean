module

public import KeyTheorems.ChainVolume.ComparisonOperators.ProductsSpan
import KeyTheorems.ChainVolume.ComparisonOperators.CarrierPeriodApproximation
public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.KernelClassPairing
public import AutomorphicTheory.Weil.YoungDiagram.Grids.DescentCentres
public import MainProof.Data.GridCentres
public import MainProof.Data.IndexCounts
public import MainProof.Data.PrincipalForms
public import MainProof.Data.ChosenPlaces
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
public import MainProof.Data.Sizes.Ranks
public import KeyTheorems.ChainVolume.CarrierForms.ClassSumExchanges
public import KeyTheorems.ChainVolume.CarrierForms.FirstFactorBounds
public import AutomorphicTheory.ThetaLift.SiegelWeil.RallisInner.Reproduction
public import MainProof.Data.CharacterLiftNorm -- shake: keep
public import MainProof.LowerBound.NormalizedChainVolume.LineCoordinates
public import AutomorphicTheory.AutomorphicForm.General.ClassCount
public import MainProof.Data.Defs
public import MainProof.Data.ExchangeModuli
public import MainProof.Data.RowIndices
public import MainProof.Data.Sizes.Field
public import MainProof.Data.Sizes.LevelPrimes
public import MainProof.Data.Sizes.LiftIndices
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Scales
public import MainProof.Data.Sizes.Weights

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

local notation "detColumns" =>
  (fun w : D.Φ ↦ card (Exchange.DetIndex
    (fun h : Fin (D.posRank j) ↦ ThetaLift.DescentPair.colsPlus (untwistedDescentPair j) w h)
    D.reducedHalfGap))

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
  rw [D.card_rowIndex, D.t_eq_five_mul_r]
  have hm := D.hundred_mul_m_le_k
  have hk := D.k_le_r
  omega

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
  have hj : (j : ℕ) ≤ 2 * D.m := j.property.2.trans (by omega)
  have hb : 0 < D.b := HasLogBound.pos D
  calc
    _ ≤ 2 * (D.liftWeight j w : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 h_weight
    _ ≤ 2 * (2 * D.b) := mul_le_mul_of_nonneg_left (D.liftWeight_le_two_mul_b hj w) (by norm_num)
    _ ≤ _ := by linarith only [hb]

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
  rw [carrierHolomorphicMinorTailIntegralBound.eq_def, holomorphicMinorTailIntegralBound.eq_def]
  refine mul_nonneg (pow_nonneg (by norm_num) _) (Finset.prod_nonneg fun w _ ↦ ?_)
  rw [formalDegreeTailIntegralBound.eq_def]
  exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg
    (mul_nonneg (by norm_num) (pow_nonneg
      (add_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) zero_le_one) _)) _))
    (pow_nonneg (by norm_num) _)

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
  grw [Nat.floor_le (mul_nonneg (by norm_num) (HasLogBound.pos D).le), hn]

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
    rw [separatedLatticeKernelErrorCoefficient.eq_def]
    calc
      _ ≤ ((D.b ^ 10)⁻¹) ^ (2 * kernelSeparationExponent D.f D.t) := by
        grw [paddedTotalDegree_le j, kernelApproximationBase_le_inv_b_pow_ten D]
      _ = _ := by rw [inv_pow, ← pow_mul]; ring_nf
  rw [carrierPeriodApproximationError.eq_def]
  calc
    _ ≤ 2 * (D.b ^ (20 * kernelSeparationExponent D.f D.t))⁻¹ *
        D.b ^ kernelSeparationExponent D.f D.t := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left h_paddedError (by norm_num))
        (carrierHolomorphicMinorTailIntegralBound_le_pow D)
        (carrierHolomorphicMinorTailIntegralBound_nonneg D)
        (mul_nonneg (by norm_num) (inv_nonneg.2 (pow_nonneg (HasLogBound.pos D).le _)))
    _ = _ := by
      have hb : 0 < D.b := HasLogBound.pos D
      field_simp
      ring

open ComplexConjugate Parameters Submodule DescentPair
open scoped Matrix

variable {j}

/-- The holomorphic minor tail bound for the row space. -/
noncomputable abbrev rowHolomorphicMinorTailIntegralBound : ℝ :=
  holomorphicMinorTailIntegralBound (card D.RowIndex) (kernelSeparationExponent D.f D.t)
    (fun _ : D.Φ ↦ 2 * ⌊5 * D.b⌋₊ + card D.RowIndex)

/-- `(4 * Γ + 1) * carrierPeriodApproximationError j < 1` for the row tail bound `Γ`. -/
private lemma carrierPeriodApproximationError_mul_rowTail_lt_one (j : D.LiftIndex)
    (h_rank : card D.RowIndex ≤ D.t) (h_error_nonneg : 0 ≤ carrierPeriodApproximationError j) :
    (4 * D.rowHolomorphicMinorTailIntegralBound + 1) * carrierPeriodApproximationError j < 1 := by
  have hΓ_le : D.rowHolomorphicMinorTailIntegralBound ≤ D.b ^ kernelSeparationExponent D.f D.t :=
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
      rw [← mul_assoc, mul_inv_lt_iff₀ (pow_pos ((show (0 : ℝ) < 10 by norm_num).trans hb) _), one_mul, mul_comm 19, pow_mul D.b]
      calc
        _ < (D.b ^ kernelSeparationExponent D.f D.t) ^ 2 := by nlinarith
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)

/-- At the untwisted squared level, the carrier character is tame. -/
private lemma untwistedCarrier_isTameFor (j : D.LiftIndex) :
    IsTameFor (D.twistModulus ClassField.TameChar.one 2)
      (D.chiM.twistedPower j (ClassField.TameChar.one : ClassField.TameChar D.E (D.M * D.N))) 0
      ((D.twistModulus ClassField.TameChar.one 2).charOfTamePart
        (ThetaLift.liftTamePart D.chiMLocal
          (ClassField.TameChar.one : ClassField.TameChar D.E (D.M * D.N)) j)) := by
  let trivialTwist : ClassField.Twist D.E (D.M * D.N) := 1
  have hj_pos : 0 < (j : ℕ) := j.property.1
  have hj_le : (j : ℕ) ≤ D.m := j.property.2
  exact Exchange.isTameFor_twistedPower j trivialTwist (D.twistModulus trivialTwist.toTameChar 2)
      D.chiM_hasWeight (places_twistModulus (D := D) trivialTwist.toTameChar)
      ((D.levelPlaces trivialTwist.toTameChar).nonempty_levelModulus_places 2 true)
      (D.chiMLocal_zpow_ne_one_iff_isChosen j (by exact_mod_cast hj_pos.ne') (by
        exact_mod_cast hj_le.trans (show D.m ≤ 8 * D.m by omega)))
      (Set.disjoint_right.2 fun _ hw ↦
        (ClassField.TameChar.normQ_mem_and_notMem_level_factors
          trivialTwist.toTameChar D.piM D.piM_mul_star (Or.inl hw)).2.1)

/-- The carrier weights satisfy the holomorphic gap condition. -/
private lemma carrierApproximation_hasHolGap (D : AdmissibleData P) :
    HasHolGap (1 ⊕ᵥ -1) (0 ⊕ᵥ 3 * D.m : CarrierIndex D.m → ℤ) 1 := by
  simp [HasHolGap]
  have hm := D.two_le_m
  omega

/-- The size of the carrier weights fits the standard peak bound. -/
private lemma carrierApproximation_weight_le (D : AdmissibleData P) :
    ∀ i : CarrierIndex D.m, |((0 ⊕ᵥ 3 * D.m : CarrierIndex D.m → ℤ) i : ℝ)| ≤ 5 * D.b := by
  simpa [Real.exp_nonneg] using D.le_of_hasLogBound

/-- A fixed coefficient `F₀` approximates combinations of carrier periods at every row point
whose first minimum is at least `(√(5 * b * b^23))⁻¹`. Its value at `1` is nonzero; the
relative error is small enough for the peak estimate with the row tail bound `Γ`. -/
theorem exists_uniformCarrierPeriodApproximation (bases : Exchange.ShortRowBases D.m D.piM)
    (h_rank : card D.RowIndex ≤ D.t) :
    ∃ (F₀ : GInf D.E (D.signsW j) → ℂ) (C error : ℝ), F₀ 1 ≠ 0 ∧
      (∀ h, ‖F₀ h‖ ≤ C) ∧ (4 * D.rowHolomorphicMinorTailIntegralBound + 1) * error < 1 ∧
      ∀ g : UnitaryGroups.G D.E (D.signsW j), (√(5 * D.b * D.b ^ 23))⁻¹ ≤ ((rowSpace).move g).firstMinimum →
        ∃ c : Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM untwistedSquareModulus → ℂ,
          ∀ h : GInf D.E (D.signsW j),
            ‖(∑ i, c i * traceDatumCarrierPeriod (bases := bases) j i (g * (h, 1))) - F₀ h‖ ≤
              (error * ‖F₀ 1‖) * maxOpNorm h ^ (6 * kernelSeparationExponent D.f D.t) := by
  have hb : 0 < D.b := HasLogBound.pos D
  obtain ⟨φ_level, o, ho, φ_hol⟩ :=
    carrierForm_mem_rapidOfLevel_and_isAdelicHol D.m_even (untwistedCarrier_isTameFor j)
  have h_carrierLevel := φ_level (P.sqrtNegDInE D.towerExp)
  obtain ⟨g₁, g₁_peak⟩ := exists_isPeak_of_mem_rapidOfLevel h_carrierLevel carrierForm_ne_zero
  have g₁_min := g₁_peak.le_firstMinimum_of_mem_rapidOfLevel (A := 5 * D.b) (A' := √D.b)
    h_carrierLevel ho (fun _ ↦ carrierApproximation_hasHolGap D)
    (fun _ ↦ carrierApproximation_weight_le D) D.le_of_hasLogBound D.le_of_hasLogBound
    P.star_sqrtNegDInE (by
      simpa [Nat.zero_lt_of_lt P.sixty_four_lt_d] using D.le_of_hasLogBound) φ_hol
  let ι : UnitaryGroups.G D.E (D.signsW j) →*
      UnitaryGroups.G D.E (padSigns D.m j (D.signsW j)) :=
    G.sum.comp (MonoidHom.inl _ _)
  let X : Set (UnitaryGroups.G D.E (D.signsW j)) :=
    {g | (√(5 * D.b * D.b ^ 23))⁻¹ ≤ ((rowSpace).move g).firstMinimum}
  obtain ⟨h_carrierRank, h_paddedRank⟩ :=
    Exchange.card_carrier_and_padded_le j.property.2 (card_rowIndex_add_three_mul_m_le_t D)
  obtain ⟨⟨h_neg_inj, h_pos_inj⟩, h_neg_rows, h_pos_rows⟩ := paddedRowsSpec
  have h_neg : Exchange.negCount (D.signsW j) = D.m - j :=
    DiscreteSeries.negCount_signsWAt_of_rank_add_one D.basisNumber D.r_add_one j.2.1 j.2.2
  have h_pad : 1 ≤ (((stdSpace D.E (Fin j)).neg.sum
      (stdSpace D.E (Fin (2 * D.m + (D.m - j))))).move 1).firstMinimum := by
    rw [← G.sum.map_one]
    exact (le_inf (Space.one_le_firstMinimum fun _ _ ↦ rfl)
      (Space.one_le_firstMinimum fun _ _ ↦ rfl)).trans inf_le_firstMinimum_sum
  have h_minimum (g : UnitaryGroups.G D.E (D.signsW j)) (hg : g ∈ X) :
      (D.b ^ 13)⁻¹ ≤ ((signedSpace D.E (1 ⊕ᵥ -1 : CarrierIndex D.m → ℤˣ)).move g₁).firstMinimum *
        ((paddedSpace j).move (ι g)).firstMinimum := by
    have h_row := (rowSpace).firstMinimum_move_le_sum_of_one_le _ g 1 h_pad
    exact inv_pow_le_carrierRowMinimumBounds.trans
      (mul_le_mul g₁_min (hg.trans h_row) (inv_nonneg.2 (Real.sqrt_nonneg _)) Space.firstMinimum_pos.le)
  obtain ⟨F₀, bound, h_coefficient_ne, h_coefficient_bound, h_period_approx⟩ :=
    ThetaLift.Rows.exists_uniformCarrierPeriodApproximation_of_paddedMinorProd
      (m := D.m) (j := (j : ℕ)) (k := D.k) (positive := D.posRank j) (halfGap := D.halfGap) (t := D.t)
      (rowSpace) rowOfNumber (fun w h ↦ (untwistedDescentPair j).colsPlus w h)
      j.2.2 D.t_odd.pos (holomorphicKernelGap_add_t_le_halfGap D)
      h_carrierRank h_paddedRank h_neg h_neg_inj (fun h ↦ h_pos_inj h) h_neg_rows (fun h ↦ h_pos_rows h)
      untwistedSquareModulus D.piM bases (D.ideal_untwistedModulus_eq_span (c := 2))
      ((D.levelPlaces ClassField.TameChar.one).nonempty_levelModulus_places 2 false)
      D.piM_mul_star P.q₁_mul_alpha_mem P.conductor_mem_differentIdeal
      (ρ := D.b ^ 6) (minimumBound := (D.b ^ 13)⁻¹) (A := 5 * D.b) (pow_pos hb _)
      (fun τ ↦ by simpa [P.phi_weilData_j] using D.le_of_hasLogBound)
      (carrierChar_hasWeight_sub_card j) o ho (φ_level _) φ_hol
      (two_mul_paddedMinorFactorCount_le j) g₁ g₁_peak X h_minimum
  have hε : 0 ≤ paddedKernelApproximationError := by
    rw [separatedLatticeKernelErrorCoefficient.eq_def]
    positivity
  have h_error_nonneg : 0 ≤ carrierPeriodApproximationError j := by
    rw [carrierPeriodApproximationError.eq_def]
    exact mul_nonneg (mul_nonneg (by norm_num) hε) (carrierHolomorphicMinorTailIntegralBound_nonneg D)
  refine ⟨F₀, bound, carrierPeriodApproximationError j, h_coefficient_ne, h_coefficient_bound,
    carrierPeriodApproximationError_mul_rowTail_lt_one j h_rank h_error_nonneg, ?_⟩
  intro g hg
  exact h_period_approx g hg


end NaturalFormNear

open NumberField Matrix MvPolynomial Finset Norms.L2Operator Rows Fock WeilData Fintype Prod Sum

variable {P : Parameters} {D : AdmissibleData P}

local notation "untwistedSquareModulus" =>
  AutomorphicForm.LevelPlaces.levelModulus (D.levelPlaces ClassField.TameChar.one) 2 false

end AdmissibleData
