module

public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.KernelClassPairing
public import AutomorphicTheory.ThetaLift.SingleLifts.DescentPairOfData
public import KeyTheorems.PoincareMap.DiscreteSeries.ArchimedeanCells.ComplexPlace
public import KeyTheorems.ChainVolume.ComparisonOperators.ThetaKernelIsolation
public import KeyTheorems.Exchange.DefiniteSpace.CarrierClassSumIntegrals
public import KeyTheorems.Exchange.DefiniteSpace.CarrierHeckeIndices
public import KeyTheorems.Exchange.DefiniteSpace.DeterminantKernels
public import KeyTheorems.Exchange.DefiniteClassSums
public import KeyTheorems.Exchange.DefiniteSpace.ClassSumConjugation
public import KeyTheorems.ChainVolume.ComparisonGeometry.ComparisonData
public import AutomorphicTheory.ThetaLift.SiegelWeil.RallisInner.Reproduction
public import AutomorphicTheory.ThetaLift.PairLifts.CharacterLiftNorm
public import AutomorphicTheory.ThetaLift.SingleLifts.AdjointThetaLift
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import KeyTheorems.ChainVolume.ComparisonGeometry.LineCoordinates
public import AutomorphicTheory.AutomorphicForm.General.ClassCount

/-! # Padded products of carrier minors -/

open Analysis AutomorphicForm ClassField DiscreteSeries FormalSeries MatrixAlgebra NumberFields SchurModule ThetaLift UnitaryGroups Weil

@[expose] public section

open ChainVolume

open Weil

open ThetaLift

open Exchange

open Exchange

open ThetaLift.Rows Rows ThetaLift.Rows

namespace ThetaLift.Rows
open ThetaLift.Rows Rows

open Matrix Norms.L2Operator ThetaLift.Rows Rows NumberField

/-- Adjoining an identity block does not increase the archimedean operator norm. -/
lemma maxOpNorm_blockSumOne_le {E n p : Type} [Field E] [NumberField E] [IsCMField E]
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype p] [DecidableEq p]
    [Nonempty p] {s : n → ℤˣ} (t : p → ℤˣ) (y : GInf E s) :
    maxOpNorm (G.sum ((y, 1), (1 : G E t))).1 ≤ maxOpNorm y := by
  simp [G.sum, U.sum, pi_norm_le_iff_of_nonempty, one_le_maxOpNorm,
    norm_le_pi_norm (fun w ↦ (y w).1.1)]

end ThetaLift.Rows

namespace Exchange

/-- `carrierBlockWeight p q` is `p` on the positive block and `q` on the negative block. -/
def carrierBlockWeight {m : ℕ} (positive negative : ℤ) : CarrierIndex m → ℤ :=
  Sum.elim (fun _ ↦ positive) (fun _ ↦ negative)

open DiscreteSeries Sum in
/-- Constant weights on the two sign blocks are dominant. The difference
between the two weights gives the gap between the blocks. -/
private lemma carrierBlockWeight_isKDominant_and_hasHolGap {m gap : ℕ}
    (order : CarrierIndex m → ℤ) {p q : ℤ} (h_gap : p + gap ≤ q) :
    let signs : CarrierIndex m → ℤˣ := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
    IsKDominant signs order (carrierBlockWeight (m := m) p q) ∧
      HasHolGap signs (carrierBlockWeight (m := m) p q) gap := by
  dsimp only
  constructor <;> rintro (i | i) (j | j) <;> simp_all [carrierBlockWeight]

open Matrix in
/-- The reduced half gap controls both block weights, and the rank and determinant
counts bound the absolute values in the antiholomorphic weight. -/
lemma carrierBlockWeights_bounds_of_halfGap
    {m rank gap halfGap t detCount : ℕ} (order : CarrierIndex m → ℤ)
    (h_gap : gap + t ≤ halfGap) (ht : 0 < t)
    (h_count : halfGap - (t + 1) / 2 ≤ detCount) :
    let Δ := halfGap - (t + 1) / 2
    let flat := carrierBlockWeight (m := m) (-(Δ : ℤ)) (6 * m + 1)
    let anti := carrierBlockWeight (m := m) 0 (detCount + rank + 2 * m : ℕ)
    IsKDominant (1 ⊕ᵥ -1) order flat ∧ HasHolGap (1 ⊕ᵥ -1) flat gap ∧
      IsKDominant (1 ⊕ᵥ -1) order anti ∧ HasHolGap (1 ⊕ᵥ -1) anti gap ∧
      ∀ i, |(anti i : ℝ)| ≤ (2 * (detCount + rank + m) : ℕ) := by
  intro Δ flat anti
  have h_reduced : gap ≤ Δ := by dsimp [Δ]; omega
  have h_flat := carrierBlockWeight_isKDominant_and_hasHolGap order (gap := gap)
    (p := -(Δ : ℤ)) (q := 6 * m + 1) (by omega)
  have h_anti := carrierBlockWeight_isKDominant_and_hasHolGap order (gap := gap)
    (p := 0) (q := (detCount + rank + 2 * m : ℕ)) (by omega)
  refine ⟨h_flat.1, h_flat.2, h_anti.1, h_anti.2, ?_⟩
  rintro (i | i)
  · simp [anti, carrierBlockWeight]
    positivity
  · change |((detCount + rank + 2 * m : ℕ) : ℝ)| ≤ (2 * (detCount + rank + m) : ℕ)
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (show detCount + rank + 2 * m ≤ 2 * (detCount + rank + m) by omega)

/-- Each column contributes a minor of size `2 * m`, and the remaining minors have size `m`. -/
def paddedMinorDegreeAt {I : Type*} [Fintype I] (m : ℕ) (columns : I → ℕ)
    (remainingMinors : ℕ) : ℕ :=
  (∑ h, 2 * m * columns h) + m * remainingMinors

open Finset in
/-- The positive minors contribute at most twice the degree of the remaining minors. -/
private lemma paddedMinorDegreeAt_le_three_mul_detIndex_add
    {p extra m : ℕ} (cols : Fin p → ℕ) (rank : ℕ) :
    let count := Fintype.card (DetIndex cols extra) + rank + m
    paddedMinorDegreeAt m cols count ≤ 3 * m * count := by
  intro count
  have h_cols : (∑ h, cols h) ≤ Fintype.card (DetIndex cols extra) := by simp
  have h_count : (∑ h, cols h) ≤ count := h_cols.trans (by dsimp [count]; omega)
  rw [paddedMinorDegreeAt, ← Finset.mul_sum]
  calc
    _ ≤ (2 * m) * count + m * count := Nat.add_le_add_right (Nat.mul_le_mul_left _ h_count) _
    _ = _ := by ring

open Finset in
/-- The total degree of the padded minor product is bounded by the number of
places times `2 * m * B` when twice the remaining minor count is at most `B`
at every place. -/
lemma sum_paddedMinorDegreeAt_le {I : Type*} [Fintype I] {p extra m : ℕ}
    (cols : I → Fin p → ℕ) (rank : ℕ) {B : ℝ}
    (h_count : ∀ w, ((2 * (Fintype.card (DetIndex (cols w) extra) + rank + m) : ℕ) : ℝ) ≤ B) :
    let count (w : I) := Fintype.card (DetIndex (cols w) extra) + rank + m
    ((∑ w, paddedMinorDegreeAt m (cols w) (count w) : ℕ) : ℝ) ≤
      Fintype.card I * (2 * (m : ℝ) * B) := by
  intro count
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _ : I, 2 * (m : ℝ) * B := by
      refine sum_le_sum fun w _ ↦ ?_
      have h_deg : paddedMinorDegreeAt m (cols w) (count w) ≤ 2 * m * (2 * count w) := by
        calc
          _ ≤ 3 * m * count w := paddedMinorDegreeAt_le_three_mul_detIndex_add
            (m := m) (extra := extra) (cols w) rank
          _ ≤ (2 * m * 2) * count w := Nat.mul_le_mul_right _ (by omega)
          _ = _ := Nat.mul_assoc _ _ _
      have h_real : (paddedMinorDegreeAt m (cols w) (count w) : ℝ) ≤
          2 * (m : ℝ) * ((2 * count w : ℕ) : ℝ) := by
        exact_mod_cast h_deg
      exact h_real.trans (mul_le_mul_of_nonneg_left (h_count w) (by positivity))
    _ = _ := by simp [nsmul_eq_mul]

open Function

/-- The selected minor rows are injective and retain their signs after padding. -/
theorem paddedRows_injective_and_signs {R : Type*} {m j k r : ℕ}
    (number : R ≃ Fin r) (sign : R → ℤˣ) (hsign : sign = signsWAt number k j)
    (hk : 0 < k) (hj : 1 ≤ j) (hjm : j ≤ m) (hr : r + 1 = k + m) :
    let rowAt := indexOfNumber number (by omega)
    ((paddedNegativeRow m j k rowAt).Injective ∧
      ∀ h : ℕ, (paddedPositiveRow m j (positiveRankAt k j) rowAt h).Injective) ∧
      (∀ a : Fin m, padSigns m j sign (paddedNegativeRow m j k rowAt a) = -1) ∧
      ∀ (h : ℕ) (a : Fin (2 * m)),
        padSigns m j sign (paddedPositiveRow m j (positiveRankAt k j) rowAt h a) = 1 := by
  subst sign
  dsimp only
  unfold Function.Injective paddedNegativeRow paddedPositiveRow
  refine ⟨⟨fun a b ↦ ?_, fun h a b ↦ ?_⟩, fun a ↦ ?_, fun h a ↦ ?_⟩
  all_goals split_ifs
  all_goals simp [signsWAt, indexOfNumber, indexOfCappedNumber]
  all_goals grind

open Matrix MvPolynomial Sum Rows Finset in
/-- The padded minor product is nonzero when each of the two families uses distinct rows
within each minor. -/
lemma paddedMinorProd_ne_zero
    {Φ n a b h : Type} [Fintype Φ] [Fintype h]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {negativeRows : b → n} {positiveRows : h → a → n}
    (negativeExponent : Φ → ℕ) (positiveExponent : Φ → h → ℕ)
    (h_neg : negativeRows.Injective) (h_pos : ∀ k, (positiveRows k).Injective) :
    paddedMinorProd negativeRows positiveRows negativeExponent positiveExponent ≠ 0 := by
  simp [paddedMinorProd, prod_eq_zero_iff, h_neg, h_pos, inl_injective, inr_injective]

open NumberField Matrix MvPolynomial Sum Fock Rows Finset Fintype in
/-- Each factor in the padded minor product uses all columns of its sign.
The substitution attached to the real unitary action scales the product by the
two principal minors to the corresponding total exponents. -/
private lemma linSubst_paddedMinorProd
    {E n a b c : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c]
    {s : n → ℤˣ} (negativeRows : b → n) (positiveRows : c → a → n)
    (negativeExponent : InfinitePlace E → ℕ) (positiveExponent : InfinitePlace E → c → ℕ)
    (h_neg : ∀ i, s (negativeRows i) = -1) (h_pos : ∀ k i, s (positiveRows k i) = 1)
    (u : GInf E (1 ⊕ᵥ -1 : a ⊕ b → ℤˣ)) :
    let Q := paddedMinorProd negativeRows positiveRows negativeExponent positiveExponent
    linSubst (complexLinearPart (pairHomInf (s' := s) (u⁻¹, 1))) Q =
      (∏ τ : InfinitePlace E,
        principalMinor (u τ).1.1 (fun k ↦ (1 ⊕ᵥ -1 : a ⊕ b → ℤˣ) k = 1) ^
          (∑ i, positiveExponent τ i) *
        principalMinor (u τ).1.1 (fun k ↦ (1 ⊕ᵥ -1 : a ⊕ b → ℤˣ) k = -1) ^
          negativeExponent τ) • Q := by
  simp [paddedMinorProd, prod_pow_eq_pow_sum, -card_sum,
    linSubst_variableMinor (h_pos _) inl_injective,
    linSubst_variableMinor h_neg inr_injective, smul_pow, prod_smul, smul_smul]

open Matrix MvPolynomial Sum Rows Finset Fintype in
/-- Scaling all matrix entries scales each of the two families of minors by its
size, and scales their product by the sum of the degrees. -/
lemma eval_smul_paddedMinorProd
    {Φ n a b c : Type} [Fintype Φ] [Fintype c]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (negativeRows : b → n) (positiveRows : c → a → n)
    (negativeExponent : Φ → ℕ) (positiveExponent : Φ → c → ℕ)
    (r : ℝ) (y : Φ × n × (a ⊕ b) → ℂ) :
    let Q := paddedMinorProd negativeRows positiveRows negativeExponent positiveExponent
    Q.eval (r • y) =
      r ^ (∑ τ, ((∑ k, card a * positiveExponent τ k) + card b * negativeExponent τ)) * Q.eval y := by
  have h_minor {p : Type} [Fintype p] [DecidableEq p] (τ : Φ)
      (row : p → n) (col : p → a ⊕ b) :
      (variableMinor τ row col).eval (r • y) =
        r ^ card p * (variableMinor τ row col).eval y := by
    simp only [variableMinor, RingHom.map_det]
    rw [← Matrix.det_smul]
    congr 1
    ext i j
    simp [RingHom.mapMatrix_apply, Algebra.smul_def]
  simp only [paddedMinorProd, map_prod, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun τ _ ↦ ?_
  simp only [map_mul, map_pow, map_prod, h_minor, mul_pow, prod_mul_distrib, pow_add,
    ← pow_mul, prod_pow_eq_pow_sum]
  ring

open Finset Fintype in
/-- The carrier has rank `3 * m` and the padded rows have this many extra indices. -/
lemma card_carrier_and_padded_le {R : Type} [Fintype R] {m j t : ℕ}
    (hj : j ≤ m) (h_rank : card R + 3 * m ≤ t) :
    card (CarrierIndex m) ≤ t ∧ card (R ⊕ PadIndex m j) ≤ t := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

open Fintype in
/-- If there is room for the fixed padding and the row basis, the first-factor
padding and the second-factor indices have the prescribed total rank. -/
lemma card_padIndex_sum_flatIndex_sum_secondFactorIndex_eq {R : Type} [Fintype R]
    {m j t : ℕ} (hj : j ≤ m) (h_rank : card R + 9 * m + 1 ≤ t) :
    card (PadIndex m j ⊕ FlatIndex m ⊕ SecondFactorIndex R m t (card R)) = t := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

open NumberField Matrix MvPolynomial Sum Fock Rows Finset Fintype in
/-- If the rows of each family of minors have the designated sign, the product
uses only variables whose row and column have the same sign. -/
private lemma paddedMinorProd_mem_supported_of_signs
    {E n a b c : Type} [Field E] [CMType E] [Fintype c]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {s : n → ℤˣ} (negativeRows : b → n) (positiveRows : c → a → n)
    (negativeExponent : InfinitePlace E → ℕ) (positiveExponent : InfinitePlace E → c → ℕ)
    (h_neg : ∀ i, s (negativeRows i) = -1) (h_pos : ∀ k i, s (positiveRows k i) = 1) :
    paddedMinorProd negativeRows positiveRows negativeExponent positiveExponent ∈ supported ℂ
      {p | realSigns E (homSigns (1 ⊕ᵥ -1 : a ⊕ b → ℤˣ) s) p = 1} := by
  simp (maxDischargeDepth := 9) [paddedMinorProd, variableMinor, det_apply', prod_mem,
    mul_mem, pow_mem, sum_mem, h_neg, h_pos, pairSign]

open NumberField Matrix Sum Fock Rows Finset Fintype ThetaLift.Rows ComplexConjugate in
/-- The Weil coefficient of the padded minor product factors as a holomorphic minor quotient
times the conjugate of another. The exponents are determined by the product and the two ranks. -/
private lemma polyMatrixCoeff_paddedMinorProd_eq_holMinorsPi_mul_conj
    {E n a b c : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c]
    {s : n → ℤˣ} (negativeRows : b → n) (positiveRows : c → a → n)
    (negativeExponent : InfinitePlace E → ℕ) (positiveExponent : InfinitePlace E → c → ℕ)
    (h_neg : ∀ i, s (negativeRows i) = -1) (h_pos : ∀ k i, s (positiveRows k i) = 1)
    (γ e : InfinitePlace E → ℤ) (u : GInf E (1 ⊕ᵥ -1 : a ⊕ b → ℤˣ)) :
    let sign : a ⊕ b → ℤˣ := 1 ⊕ᵥ -1
    let Q := paddedMinorProd negativeRows positiveRows negativeExponent positiveExponent
    polyMatrixCoeff sign s γ e Q u 1 = polyMatrixCoeff sign s γ e Q 1 1 *
      holMinorsPi sign (fun w i ↦
        if sign i = 1 then -((∑ k, positiveExponent w k : ℕ) : ℤ) + (NumberFields.Exchange.negCount s - e w)
        else (card n - NumberFields.Exchange.negCount s : ℕ) + (NumberFields.Exchange.negCount s - e w)) u *
      conj (holMinorsPi sign (fun w i ↦
        if sign i = 1 then 0 else negativeExponent w + NumberFields.Exchange.negCount s) u) := by
  exact polyMatrixCoeff_eq_holMinorsPi_mul_conj _ s _
    (paddedMinorProd_mem_supported_of_signs negativeRows positiveRows
      negativeExponent positiveExponent h_neg h_pos) γ e
    (linSubst_paddedMinorProd negativeRows positiveRows negativeExponent positiveExponent h_neg h_pos) u

end Exchange

end
