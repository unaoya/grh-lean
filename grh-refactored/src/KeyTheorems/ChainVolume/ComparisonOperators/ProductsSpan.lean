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

/-!
# Products of carrier periods

Padded products of minors give explicit carrier coefficients. Integration
against the holomorphic minor functions turns the approximation of the
kernel into an approximation of linear combinations of periods. The
orthogonality of the products of these periods then gives vanishing.

## Relation to the literature

Source: undetermined.
-/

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

open Exchange

namespace ThetaLift.Rows
open ThetaLift.Rows Rows

open NumberField Matrix MvPolynomial Finset Norms.L2Operator ThetaLift.Rows Rows Fock WeilData Fintype Prod Sum

/-- `(q / π²) * α * z` is integral at the finite adeles for any integral adele `z`
whose reduction modulo the ideal `(π²)` vanishes, provided `q * α` is integral. -/
private lemma mul_alpha_mul_mem_integralAdeles_of_reduction_eq_zero
    {E : Type} [Field E] [CMType E] [WeilData E] (𝔪 : Modulus E) (π : 𝓞 E)
    {q : ℕ} (h_principal : 𝔪.ideal = Ideal.span {π ^ 2})
    (hπ_sq : algebraMap (𝓞 E) E (π ^ 2) ≠ 0)
    (h_alpha : (q : 𝔸f E) * α.val ∈ Ô E) (z : Ô E) (hz : 𝔪.reduction z = 0) :
    algebraMap E (𝔸f E) (q / algebraMap (𝓞 E) E (π ^ 2)) *
      (α.val * z.val) ∈ Ô E := by
  rw [Modulus.reduction_eq_zero_iff, h_principal, Ideal.map_span,
    Set.image_singleton, Ideal.mem_span_singleton] at hz
  obtain ⟨y, rfl⟩ := hz
  have h_cancel : algebraMap E (𝔸f E) (q / algebraMap (𝓞 E) E (π ^ 2)) *
      (algebraMap (𝓞 E) (Ô E) (π ^ 2) : Ô E) = q := by
    have h_embed : ((algebraMap (𝓞 E) (Ô E) (π ^ 2) : Ô E) : 𝔸f E) =
        algebraMap E (𝔸f E) (algebraMap (𝓞 E) E (π ^ 2)) := rfl
    rw [h_embed, ← map_mul, div_mul_cancel₀ _ hπ_sq, map_natCast]
  rw [MulMemClass.coe_mul, mul_left_comm α.val, ← mul_assoc, h_cancel, ← mul_assoc]
  exact mul_mem h_alpha y.prop

/-- `‖Φ w (q / π²)‖ = q / M` at every infinite place when `π * star π = M`. -/
private lemma norm_div_square_eq_div_of_mul_star
    {E : Type} [Field E] [CMType E] [WeilData E] (π : 𝓞 E)
    {q M : ℕ} (h_normPi : π * star π = M) (w : InfinitePlace E) :
    ‖Φ w (q / algebraMap (𝓞 E) E (π ^ 2))‖ = (q : ℝ) / M := by
  simpa [sq, -Nat.cast_mul] using
    congrArg (fun x : 𝓞 E ↦ (q : ℝ) / ‖Φ w (x : E)‖) h_normPi

/-- The first minimum of `Hom(V, V')` is at least
`minimumBound / (6 * conductor * (f * t)^2 * t * t)` when `minimumBound` bounds the
product of the two minima from below and `t` bounds both ranks. Here `f` counts the infinite places. -/
private lemma div_le_firstMinimum_hom_of_rank_le
    {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] [Nonempty n] [Nonempty n'] {s : n → ℤˣ} {s' : n' → ℤˣ}
    (V : Space E n s) (V' : Space E n' s') {conductor t : ℕ} [NeZero conductor]
    (h_diff : (conductor : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E))
    (h_rank : card n ≤ t) (h_rank' : card n' ≤ t) {minimumBound : ℝ}
    (h_min : minimumBound ≤ V.firstMinimum * V'.firstMinimum) :
    minimumBound / (6 * conductor * (Core.numInfPlaces E * t : ℝ) ^ 2 * t * t) ≤
      (V.hom V').firstMinimum := by
  have h_cond : conductor ≠ 0 := NeZero.ne _
  have ht_pos : 0 < t := Fintype.card_pos.trans_le h_rank
  have h_product : 0 ≤ V.firstMinimum * V'.firstMinimum :=
    mul_nonneg V.firstMinimum_pos.le V'.firstMinimum_pos.le
  refine (div_le_div_of_nonneg_right h_min (by positivity)).trans ?_
  grw [← firstMinimum_mul_le_hom _ h_diff, Space.shortBasisConst, h_rank, h_rank', h_rank]
  simp [Nat.cast_mul]

/-- `(100 * (d + 2 * q) / ρ^2)^q` is the coefficient of the kernel approximation error for
degree `d`, separation distance `ρ`, and exponent `q`. The factor `100` comes from the sparse
lattice sum estimate. -/
noncomputable def separatedLatticeKernelErrorCoefficient (d q : ℕ) (ρ : ℝ) : ℝ :=
  (100 * (d + 2 * (q : ℕ)) / ρ ^ 2) ^ q

/-- If the homomorphism lattice in the principal-square construction is `ρ`-separated,
the kernel error has coefficient `(100 * (d + 2 * q) / ρ^2)^q`, where `q` is twice the
separation exponent. The factor `100` comes from the sparse lattice sum estimate. -/
theorem averagedKernelDatum_error_le_of_separation
    {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] [Nonempty n] [Nonempty n'] {s : n → ℤˣ} {s' : n' → ℤˣ}
    (𝔪 : Modulus E) (π : 𝓞 E) {M q conductor t : ℕ} [NeZero M] [NeZero q] [NeZero conductor]
    (h_principal : 𝔪.ideal = Ideal.span {π ^ 2}) (h_normPi : π * star π = M)
    (h_alpha : (q : 𝔸f E) * α.val ∈ Ô E)
    (h_diff : (conductor : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E))
    {ρ minimumBound : ℝ} (hρ : 0 < ρ)
    (h_scale : ∀ w : InfinitePlace E, ρ * ((q : ℝ) / M) ≤
      √(2 * .pi * (Φ w WeilData.j).im) *
        (minimumBound / (6 * conductor * (Core.numInfPlaces E * t : ℝ) ^ 2 * t * t)))
    (V : Space E n s) (V' : Space E n' s') (h_rank : card n ≤ t) (h_rank' : card n' ≤ t)
    {χ χ' : AutChar E} {γ e : InfinitePlace E → ℤ} {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (hχ : χ.HasWeight γ ψ) (hχ' : χ'.HasWeight e ψ') {Q : MvPolynomial (InfinitePlace E × n' × n) ℂ} {d : ℕ}
    (hQ : ∀ (r : ℝ) (y : InfinitePlace E × n' × n → ℂ), Q.eval (r • y) = r ^ d * Q.eval y)
    {g : UnitaryGroups.G E s} {g' : UnitaryGroups.G E s'}
    (h_min : minimumBound ≤ (V.move g).firstMinimum * (V'.move g').firstMinimum) :
    let Ψ := averagedKernelDatum (S := V) V' χ χ' 𝔪 Q g g'
    ∀ (h : GInf E s) (h' : GInf E s'),
      ‖modKernel V V' χ χ' 𝔪 Ψ Q (g * (h, 1)) (g' * (h', 1)) -
          polyMatrixCoeff s s' γ e Q h h'‖ ≤
        separatedLatticeKernelErrorCoefficient d
          (2 * kernelSeparationExponent (Core.numInfPlaces E) t) ρ *
          (maxOpNorm h * maxOpNorm h') ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t) *
          ‖polyMatrixCoeff s s' γ e Q 1 1‖ := by
  -- The scale `c = q / π ^ 2` clears the denominators of `α` times the ideal of the modulus.
  let c : E := q / algebraMap (𝓞 E) E (π ^ 2)
  have hπ : π ≠ 0 := by
    intro h
    have hM : (M : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
    exact hM (by simpa [h] using h_normPi.symm)
  have hπ_sq : algebraMap (𝓞 E) E (π ^ 2) ≠ 0 :=
    fun h ↦ pow_ne_zero 2 hπ (RingOfIntegers.coe_injective h)
  have h_int : ∀ z : Ô E, 𝔪.reduction z = 0 →
      algebraMap E (𝔸f E) c * (α.val * z.val) ∈ Ô E :=
    mul_alpha_mul_mem_integralAdeles_of_reduction_eq_zero 𝔪 π h_principal hπ_sq h_alpha
  have h_sep (w : InfinitePlace E) : ρ * ‖Φ w c‖ ≤
      √(2 * .pi * (Φ w WeilData.j).im) * ((V.move g).hom (V'.move g')).firstMinimum := by
    have h_norm : ‖Φ w c‖ = (q : ℝ) / M := norm_div_square_eq_div_of_mul_star π h_normPi w
    rw [h_norm]
    exact (h_scale w).trans (mul_le_mul_of_nonneg_left
      (div_le_firstMinimum_hom_of_rank_le (V.move g) (V'.move g') h_diff h_rank h_rank' h_min)
      (Real.sqrt_nonneg _))
  have h_dim : card (InfinitePlace E × n' × n) < 2 * kernelSeparationExponent (Core.numInfPlaces E) t := by
    have ht : 0 < t := Fintype.card_pos.trans_le h_rank
    have hf : 0 < Core.numInfPlaces E := Fintype.card_pos
    have h_card : card (InfinitePlace E × n' × n) ≤ Core.numInfPlaces E * (t * t) := by
      simp only [card_prod, Core.numInfPlaces]
      gcongr
    refine h_card.trans_lt ?_
    rw [kernelSeparationExponent_eq, Nat.mul_left_comm 2]
    have h_pow : t ^ 2 ≤ t ^ 3 := by
      rw [pow_succ t 2]
      exact Nat.le_mul_of_pos_right _ ht
    have hp : 0 < t ^ 3 := pow_pos ht 3
    exact Nat.mul_lt_mul_of_pos_left (by rw [← pow_two]; omega) hf
  have hΨ := averagedKernelDatum_spec (g := g) V' hχ hχ'
    (div_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne q)) hπ_sq) h_int g' ρ
    (2 * kernelSeparationExponent (Core.numInfPlaces E) t) hρ h_sep h_dim Q rfl d hQ
  dsimp only
  intro h h'
  refine (hΨ h h').trans_eq ?_
  have h_exponent : 3 * (2 * kernelSeparationExponent (Core.numInfPlaces E) t) =
      6 * kernelSeparationExponent (Core.numInfPlaces E) t := by omega
  simp only [separatedLatticeKernelErrorCoefficient, polyMatrixCoeff, Prod.mk_one_one, map_one,
    one_apply_eq_self, h_exponent, mul_pow]
  ring

/-- Reproduce the integral against a theta kernel using periods of the kernel
on the sum with a definite complement. The coefficient for a complementary
datum and a residue matrix is the product of its reproducing coefficient
and the finite Fourier coefficient of the two-block datum. -/
private theorem exists_sum_thetaKernelPeriod_eq_integral_of_reproducing
    {E n n' nf I : Type} [Field E] [CMType E] [WeilData E] [Fintype I]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype nf] [DecidableEq nf]
    {s : n → ℤˣ} {s' : n' → ℤˣ}
    (S : Space E n s) (T : Space E n' s') (𝔪 : Modulus E) (a b : AutChar E)
    (Ψ : Matrix n' n 𝔪.ResidueRing → ℂ) (δ : Matrix nf n 𝔪.ResidueRing → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (Q : I → MvPolynomial (InfinitePlace E × nf × n) ℂ) (v : I → Gf E nf)
    (φ : UnitaryGroups.G E s → ℂ) (g₀ : UnitaryGroups.G E s)
    (u : InfinitePlace E → n → ℤ) (level : 𝓞 E) :
    let θ₁ (g : UnitaryGroups.G E s') (x : UnitaryGroups.G E s) :=
      modKernel S T a b 𝔪 Ψ P x g
    let θ₂ (r : I) (x : UnitaryGroups.G E s) :=
      modKernelStdSpace S a 1 𝔪 δ (Q r) x (v r)
    let θ (i : Matrix n (n' ⊕ nf) 𝔪.ResidueRing × I) (g : UnitaryGroups.G E s')
        (x : UnitaryGroups.G E s) :=
      modKernel S (T.sum (stdSpace E nf)) a b 𝔪 (traceChar i.1)
        (carrierTracePolynomial P (Q i.2)) x (G.sum (g, (1, v i.2)))
    (∃ c : I → ℂ, ∀ ψ ∈ rapidOfLevel S level,
      ∫ h : GInf E s, ψ (g₀ * (h, 1)) * holMinorsPi s u h =
        ∑ r, c r * ∫ x, ψ x * θ₂ r x ∂S.quotMeasure) →
    (∀ g, φ * θ₁ g ∈ rapidOfLevel S level) →
    (∀ i g, φ * θ i g ∈ rapidOfLevel S level) →
    ∃ c : Matrix n (n' ⊕ nf) 𝔪.ResidueRing × I → ℂ, ∀ g,
      ∑ i, c i * (∫ x, φ x * θ i g x ∂S.quotMeasure) =
        ∫ h : GInf E s, φ (g₀ * (h, 1)) * θ₁ g (g₀ * (h, 1)) * holMinorsPi s u h := by
  intro θ₁ θ₂ θ h_repro h_level₁ h_level
  obtain ⟨c, h_repro⟩ := h_repro
  let f : Matrix n (n' ⊕ nf) 𝔪.ResidueRing → ℂ :=
    matrixFourierCoefficients 𝔪.primAddChar (fun z ↦ Ψ z.toRows₁ * δ z.toRows₂)
  have h_fourier : ∑ Λ, f Λ • traceChar Λ = fun z ↦ Ψ z.toRows₁ * δ z.toRows₂ :=
    sum_smul_addChar_trace_eq 𝔪.isPrimitive_primAddChar _
  have h_seesaw (r : I) (g : UnitaryGroups.G E s') (x : UnitaryGroups.G E s) :
      θ₁ g x * θ₂ r x = ∑ Λ, f Λ * θ (Λ, r) g x := by
    simp only [θ₁, θ₂, θ]
    rw [← modKernel_sum_right, ← h_fourier, mul_one]
    simp only [← modKernelBilin_apply, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, carrierTracePolynomial]
  have h_pairing (r : I) (g : UnitaryGroups.G E s') :
      ∫ x, (φ * θ₁ g) x * θ₂ r x ∂S.quotMeasure =
        ∑ Λ, f Λ * ∫ x, φ x * θ (Λ, r) g x ∂S.quotMeasure := by
    simp only [Pi.mul_apply, mul_assoc, h_seesaw]
    exact integral_mul_sum_const_mul fun Λ ↦ h_level (Λ, r) g
  refine ⟨fun i ↦ c i.2 * f i.1, fun g ↦ ?_⟩
  calc
    _ = ∑ r, c r * ∑ Λ, f Λ * ∫ x, φ x * θ (Λ, r) g x ∂S.quotMeasure := by
      simp only [mul_sum, ← mul_assoc]
      exact sum_prod_type_right _
    _ = ∑ r, c r * ∫ x, (φ * θ₁ g) x * θ₂ r x ∂S.quotMeasure := by simp only [h_pairing]
    _ = _ := (h_repro (φ * θ₁ g) (h_level₁ g)).symm

/-- Reproduce the integral of a theta kernel by adding the definite companion
and expanding its paired determinants in the basis of each principal class. -/
theorem exists_sum_thetaKernelPeriod_eq_integral_of_pairedDetProd
    {E n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n'] [DecidableEq n']
    {m d : ℕ} {s' : n' → ℤˣ} {o : CarrierIndex m → ℤ}
    (ho : IsPosFirstOrder (1 ⊕ᵥ -1 : CarrierIndex m → ℤˣ) o)
    (S : Space E (CarrierIndex m) (1 ⊕ᵥ -1)) (T : Space E n' s')
    (𝔪 : Modulus E) {level : 𝓞 E} [Fact (level ≠ 0)]
    (h_modulus : 𝔪.ideal = Ideal.span {level}) (h_places : Nonempty 𝔪.places)
    {a b : AutChar E} {γ e : InfinitePlace E → ℤ} (ha : a.HasWeight γ 1) (hb : b.HasWeight e 1)
    (Ψ : Matrix n' (CarrierIndex m) 𝔪.ResidueRing → ℂ)
    (P : MvPolynomial (InfinitePlace E × n' × CarrierIndex m) ℂ)
    (Y : StdClasses (principalLevel (FlatIndex m) level) → Matrix (FlatIndex m) (FlatIndex m) E)
    (hY : ∀ c, IsUnit (Y c))
    (φ : UnitaryGroups.G E (1 ⊕ᵥ -1 : CarrierIndex m → ℤˣ) → ℂ) (g₀ : UnitaryGroups.G E (1 ⊕ᵥ -1 : CarrierIndex m → ℤˣ))
    (h_rapid : φ ∈ rapidOfLevel S level)
    (h_int : MeasureTheory.Integrable (holMinorsPi (1 ⊕ᵥ -1 : CarrierIndex m → ℤˣ)
      (fun _ : InfinitePlace E ↦ (-d ⊕ᵥ card (FlatIndex m) : CarrierIndex m → ℤ)))) :
    let u := fun _ : InfinitePlace E ↦ (-d ⊕ᵥ card (FlatIndex m) : CarrierIndex m → ℤ)
    let I := StdClasses (principalLevel (FlatIndex m) level) ×
      (InfinitePlace E → Fin d → Fin (2 * m) → FlatIndex m)
    let Q (i : I) := Exchange.carrierClassMinorProduct i.2 (Y i.1)
    let θ (i : Matrix (CarrierIndex m) (n' ⊕ FlatIndex m) 𝔪.ResidueRing × I)
        (g : UnitaryGroups.G E s') (x : UnitaryGroups.G E (1 ⊕ᵥ -1 : CarrierIndex m → ℤˣ)) :=
      modKernel S (T.sum (stdSpace E (FlatIndex m))) a b 𝔪 (traceChar i.1)
        (carrierTracePolynomial P (Q i.2)) x (G.sum (g, (1, i.2.1.out)))
    ∃ c : Matrix (CarrierIndex m) (n' ⊕ FlatIndex m) 𝔪.ResidueRing × I → ℂ, ∀ g,
      ∑ i, c i * (∫ x, φ x * θ i g x ∂S.quotMeasure) =
        ∫ h : GInf E (1 ⊕ᵥ -1 : CarrierIndex m → ℤˣ),
          φ (g₀ * (h, 1)) * modKernel S T a b 𝔪 Ψ P (g₀ * (h, 1)) g * holMinorsPi _ u h := by
  intro u I Q θ
  have h_rank : 2 * card (CarrierIndex m) < card (FlatIndex m) := by
    simp only [CarrierIndex, FlatIndex, card_sum, Fintype.card_fin]
    omega
  obtain ⟨inc⟩ : Nonempty (CarrierIndex m ↪ FlatIndex m) :=
    Function.Embedding.nonempty_of_card_le (by omega)
  obtain ⟨Q_ne, Q_hol⟩ := prod_variableMinor_mem_holomorphicData (E := E) ho
    (Function.Embedding.inl.trans inc) d γ
  have h_dom (τ : InfinitePlace E) : IsKDominant (1 ⊕ᵥ -1 : CarrierIndex m → ℤˣ) o (u τ) := by
    simp [u, IsKDominant]
  exact exists_sum_thetaKernelPeriod_eq_integral_of_reproducing S T 𝔪 a b Ψ
    (Pi.single (inclMatrix 𝔪.ResidueRing inc) 1) P Q (fun i ↦ i.1.out) φ g₀ u level
    (reproducing_formula_modKernel ho h_modulus h_places S ha .one h_dom h_int
      h_rank inc Q_ne Q_hol (fun p rows ↦ Q (p, rows))
      (fun p ↦ realPairWeil_mem_span_pairedDetProd _ (hY p) _ _) g₀)
    (fun _ ↦ mul_modKernel_mem_rapidOfLevel h_modulus (hb := hb) (fun _ _ ↦ rfl) h_rapid ..)
    (fun _ _ ↦ mul_modKernel_mem_rapidOfLevel h_modulus (hb := hb) (fun _ _ ↦ rfl) h_rapid ..)

/-- The definite-group translates of the Fock polynomial of a Weyl vector
are in the span of the Fock images of the basis minor products. -/
private lemma realPairWeil_fockLetters_mem_span_nablaBasis
    {E n n' : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (s : n → ℤˣ) (ord : n → ℕ) (η : ℤˣ) (γ : InfinitePlace E → ℤ)
    (y : GInf E (1 : n' → ℤˣ)) {κ : InfinitePlace E → ℕ → ℕ}
    (v : WeylIndexFamily (fun _ : InfinitePlace E ↦ n') κ → ℂ) :
    realPairWeil (s := s) (s' := 1) (fun _ ↦ negCount s) γ (1, y)
      (polyVector (realSigns E (homSigns s 1))
        (fockLetters s ord η (toPoly (fun _ ↦ n') κ v))) ∈
      Submodule.span ℂ (Set.range fun i : WeylIndexFamily (fun _ : InfinitePlace E ↦ n') κ ↦
        polyVector (realSigns E (homSigns s 1)) (fockLetters s ord η (nablaBasis ℂ (fun _ ↦ n') κ i))) := by
  rw [realPairWeil_fockLetters]
  simp [toPoly, linearCombination_apply]
  exact Submodule.sum_mem _ fun _ _ ↦ Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

/-- Orthogonality to the class pairings of a definite theta kernel forces the
real reproducing integral to vanish. The polynomial in each reproducing term
is represented by a vector supported at its class. -/
private theorem integral_mul_sum_eq_zero_of_kernelClassPairing
    {E n n' I J V : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype I] [Fintype J]
    [AddCommMonoid V] [StarAddMonoid V] [Module ℂ V]
    {s : n → ℤˣ} {o : n → ℤ} {u : InfinitePlace E → n → ℤ}
    {𝔪 : Modulus E} {N : 𝓞 E} [Fact (N ≠ 0)]
    (ho : IsPosFirstOrder s o) (hN : 𝔪.ideal = Ideal.span {N}) (h𝔪 : Nonempty 𝔪.places)
    (S : Space E n s) {a b : AutChar E} {γ' γ : InfinitePlace E → ℤ}
    (ha : a.HasWeight γ' 1) (hb : b.HasWeight γ 1)
    (h_dom : ∀ w, IsKDominant s o (u w)) (h_int : MeasureTheory.Integrable (holMinorsPi s u))
    (h_rank : 2 * Fintype.card n < Fintype.card n') (e : n ↪ n')
    {Q₀ : MvPolynomial (InfinitePlace E × n' × n) ℂ} (hQ₀_ne : Q₀ ≠ 0)
    (hQ₀_hol : polyVector (realSigns E (homSigns s 1)) Q₀ ∈ holomorphicData s 1 o u γ' γ)
    (Q : StdClasses (principalLevel n' N) → J → MvPolynomial (InfinitePlace E × n' × n) ℂ)
    (h_span : ∀ (p : StdClasses (principalLevel n' N)) (y : GInf E 1),
      realPairWeil (s := s) (s' := 1) γ' 0 (1, y) (polyVector (realSigns E (homSigns s 1)) Q₀) ∈
        Submodule.span ℂ (Set.range fun i : J ↦ polyVector (realSigns E (homSigns s 1)) (Q p i)))
    (kernel : UnitaryGroups.G E s → StdClasses (principalLevel n' N) → V →ₗ[ℂ] ℂ)
    (h_kernel : ∀ p i, ∃ v : V, ∀ x,
      kernel x p v = modKernelStdSpace S a b 𝔪
        (Pi.single (inclMatrix 𝔪.ResidueRing e) 1) (Q p i) x p.out)
    (F : UnitaryGroups.G E s → ℂ) (period : I → UnitaryGroups.G E s → ℂ)
    (h_level : ∀ i, F * period i ∈ rapidOfLevel S N)
    (h_orth : ∀ i ζ, ∫ x, F x * period i x * kernelClassPairing kernel ζ x ∂S.quotMeasure = 0)
    (c : I → ℂ) (g : UnitaryGroups.G E s) :
    ∫ h : GInf E s, F (g * (h, 1)) * (∑ i, c i * period i (g * (h, 1))) *
      holMinorsPi s u h = 0 := by
  classical
  obtain ⟨a₀, h_repro⟩ :=
    reproducing_formula_modKernel ho hN h𝔪 S ha hb h_dom h_int h_rank e hQ₀_ne hQ₀_hol Q h_span g
  refine (h_repro _ (mul_sum_mem_rapidOfLevel h_level)).trans
    (sum_eq_zero fun p _ ↦ mul_eq_zero_of_right _ ?_)
  let K (x : UnitaryGroups.G E s) : ℂ :=
    modKernelStdSpace S a b 𝔪 (Pi.single (inclMatrix 𝔪.ResidueRing e) 1) (Q p.1 p.2) x p.1.out
  obtain ⟨v, hv⟩ := h_kernel p.1 p.2
  have h_pair (i : I) :
      ∫ x, F x * (period i * K) x ∂S.quotMeasure = 0 := by
    simpa only [kernelClassPairing_single, star_star, hv, K, Pi.mul_apply, mul_assoc]
      using h_orth i (Pi.single p.1 (star v))
  calc
    _ = ∫ x, F x * ∑ i, c i * (period i * K) x ∂S.quotMeasure := by
      simp [K, mul_assoc, sum_mul]
    _ = ∑ i, c i * ∫ x, F x * (period i * K) x ∂S.quotMeasure := by
      refine integral_mul_sum_const_mul (a := N) fun i ↦ ?_
      rw [← mul_assoc]
      exact mul_modKernel_mem_rapidOfLevel hN (hb := hb) (fun _ _ ↦ rfl) (h_level i) ..
    _ = 0 := by simp only [h_pair, mul_zero, sum_const_zero]

/-- Orthogonality to the definite class pairings in the negative letters forces
the corresponding real integral at the staircase weight to vanish. -/
private theorem integral_mul_sum_eq_zero_of_staircase_class_pairing
    {E n n' I : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype I]
    {s : n → ℤˣ} {o : n → ℤ} {ord : n → ℕ} {l : n → ℤ}
    (ho : IsPosFirstOrder s o)
    (hl : ∀ a b, s a = s b → o a < o b → l a < l b) (hl_inj : l.Injective)
    (ho_count : ∀ a, ord a = #{b : n | s b = s a ∧ s a * l a < s a * l b})
    {κ : InfinitePlace E → ℕ → ℕ}
    (hκ : ∀ τ i, card {a : n // s a = -1} < i → κ τ i = 0)
    (S : Space E n s) (𝔪 : Modulus E) {N : 𝓞 E} [Fact (N ≠ 0)]
    (hN : 𝔪.ideal = Ideal.span {N}) (h𝔪 : Nonempty 𝔪.places)
    {a b : AutChar E} {w : InfinitePlace E → ℤ}
    (ha : a.HasWeight (fun _ ↦ Exchange.negCount s) 1) (hb : b.HasWeight w 1)
    (h_rank : 2 * card n < card n') (e : n ↪ n')
    (F : UnitaryGroups.G E s → ℂ) (period : I → UnitaryGroups.G E s → ℂ)
    (h_level : ∀ i, F * period i ∈ rapidOfLevel S N) :
    let u (τ : InfinitePlace E) := staircaseWeight n' s ord (Pi.single (-1) (κ τ)) (-w τ)
    let kernel (x : UnitaryGroups.G E s) (p : StdClasses (principalLevel n' N)) :=
      negativeColumnInclusionKernel S a b 𝔪 e ord κ x p.out
    (∀ τ, IsKDominant s o (u τ)) →
    MeasureTheory.Integrable (holMinorsPi s u) →
    (∀ i ζ, ∫ x, F x * period i x * kernelClassPairing kernel ζ x ∂S.quotMeasure = 0) →
    ∀ (c : I → ℂ) (g : UnitaryGroups.G E s),
      ∫ h : GInf E s, F (g * (h, 1)) * (∑ i, c i * period i (g * (h, 1))) *
        holMinorsPi s u h = 0 := by
  classical
  intro u kernel h_dom h_int h_orth c g
  let Q := fockLetters s ord (-1) ∘ nablaBasis ℂ (fun _ : InfinitePlace E ↦ n') κ
  obtain ⟨h_top_ne, h_top_hol⟩ :=
    letterPoly_highestVector_mem_holomorphicData (n' := n') (γ := fun _ ↦ Exchange.negCount s) (w := w)
      ho hl hl_inj ho_count (-1) hκ
  refine integral_mul_sum_eq_zero_of_kernelClassPairing ho hN h𝔪 S ha hb h_dom h_int
    h_rank e h_top_ne h_top_hol (fun _ ↦ Q) ?_ kernel ?_ F period h_level h_orth c g
  · intro p y
    simpa only [Q, Function.comp_apply, letterPoly, LinearMap.comp_apply, AlgHom.toLinearMap_apply] using
      realPairWeil_fockLetters_mem_span_nablaBasis s ord (-1) 0 y
        (highestVector κ fun _ i ↦ equivFin n' i)
  · intro p i
    obtain ⟨v, hv⟩ : ∃ v, toPoly _ κ v = nablaBasis ℂ _ _ i :=
      range_toPoly.ge prod_tableauPoly_mem_nabla
    exact ⟨v, fun x ↦ by simp [kernel, Q, letterPoly, hv, nablaBasis, modKernelStdSpace]⟩

end ThetaLift.Rows

namespace DiscreteSeries

open MeasureTheory Matrix Norms.L2Operator NumberField ThetaLift.Rows ThetaLift.Rows Rows

/-- Reproduce the integral of a holomorphic form times the Weil coefficient of a
padded minor product. The signed rows give the coefficient factorization, and
the three holomorphic weights add to the weight of its conjugate factor. -/
theorem integral_mul_paddedMinorProd_coefficient
    {E n a b c : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [Nonempty (a ⊕ b)]
    {s : n → ℤˣ} (negativeRows : b → n) (positiveRows : c → a → n)
    (negativeExponent : InfinitePlace E → ℕ) (positiveExponent : InfinitePlace E → c → ℕ)
    (h_neg : ∀ i, s (negativeRows i) = -1) (h_pos : ∀ k i, s (positiveRows k i) = 1)
    (γ e : InfinitePlace E → ℤ)
    {o : a ⊕ b → ℤ} {w u₁ : InfinitePlace E → a ⊕ b → ℤ}
    {f : GInf E (1 ⊕ᵥ -1 : a ⊕ b → ℤˣ) → ℂ} :
    let sign : a ⊕ b → ℤˣ := 1 ⊕ᵥ -1
    let c₀ (h : GInf E sign) :=
      polyMatrixCoeff sign s γ e (Exchange.paddedMinorProd negativeRows positiveRows
        negativeExponent positiveExponent) h 1
    let u₂ (v : InfinitePlace E) (i : a ⊕ b) : ℤ :=
      if sign i = 1 then -((∑ k, positiveExponent v k : ℕ) : ℤ) +
        (NumberFields.Exchange.negCount s - e v)
      else (Fintype.card n - NumberFields.Exchange.negCount s : ℕ) +
        (NumberFields.Exchange.negCount s - e v)
    let u₃ (v : InfinitePlace E) (i : a ⊕ b) : ℤ :=
      if sign i = 1 then 0 else negativeExponent v + NumberFields.Exchange.negCount s
    IsPosFirstOrder sign o → IsHolOfWeight sign o w f →
    (∀ v, IsKDominant sign o (u₁ v)) → (∀ v, IsKDominant sign o (u₂ v)) →
    (∀ v, IsKDominant sign o (u₃ v)) → u₃ = w + u₁ + u₂ →
    Integrable (fun h ↦ f h * c₀ h * holMinorsPi sign u₁ h) →
    ∫ h, f h * c₀ h * holMinorsPi sign u₁ h =
      (∫ h, ‖holMinorsPi sign u₃ h‖ ^ 2 : ℝ) * (f 1 * c₀ 1) := by
  intro sign c₀ u₂ u₃ ho hf h_dom₁ h_dom₂ h_dom₃ h_weight h_int
  have h_factor (h : GInf E sign) :
      c₀ h = c₀ 1 * holMinorsPi sign u₂ h * starRingEnd ℂ (holMinorsPi sign u₃ h) :=
    Exchange.polyMatrixCoeff_paddedMinorProd_eq_holMinorsPi_mul_conj
      negativeRows positiveRows negativeExponent positiveExponent h_neg h_pos γ e h
  have h_const : IsHolOfWeight sign o u₂ (fun h ↦ c₀ 1 * holMinorsPi sign u₂ h) := by
    simpa only [Finset.sum_singleton] using IsHolOfWeight.sum (T := {()}) (fun _ : Unit ↦ c₀ 1)
      fun _ ↦ isHolOfWeight_holMinorsPi ho h_dom₂
  have h_hol : IsHolOfWeight sign o u₃
      (fun h ↦ f h * holMinorsPi sign u₁ h * (c₀ 1 * holMinorsPi sign u₂ h)) := by
    rw [h_weight]
    exact (hf.mul ho.1 (isHolOfWeight_holMinorsPi ho h_dom₁)).mul ho.1 h_const
  have h_integrand (h : GInf E sign) :
      f h * c₀ h * holMinorsPi sign u₁ h =
        f h * holMinorsPi sign u₁ h * (c₀ 1 * holMinorsPi sign u₂ h) *
          starRingEnd ℂ (holMinorsPi sign u₃ h) := by
    rw [h_factor h]
    ring
  simp only [h_integrand] at h_int ⊢
  simpa using h_hol.integral_mul_conj_holMinorsPi ho h_dom₃ h_int

/-- The first minimum at a peak of a holomorphic form in `rapidOfLevel V a` is at least
`(√(A * A'))⁻¹` under the weight and level bounds. -/
theorem _root_.ThetaLift.Rows.IsPeak.le_firstMinimum_of_mem_rapidOfLevel
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Nonempty n]
    {s : n → ℤˣ} {V : Space E n s} {o : n → ℤ} {u : InfinitePlace E → n → ℤ}
    {F : UnitaryGroups.G E s → ℂ} {g : UnitaryGroups.G E s} (hg : IsPeak F g)
    {a : 𝓞 E} {A A' : ℝ} (hF : F ∈ rapidOfLevel V a) (ho : IsPosFirstOrder s o)
    (h_gap : ∀ w : InfinitePlace E, HasHolGap s (u w) 1)
    (h_wt : ∀ (w : InfinitePlace E) (i : n), |(u w i : ℝ)| ≤ A)
    (hA : 2 ≤ A) (hA' : 1 ≤ A') (ha : star a = -a)
    (ha_im : ∀ w : InfinitePlace E, (Φ w a.val).im ∈ Set.Ioc 0 A')
    (h_hol : IsAdelicHol o u F) : (√(A * A'))⁻¹ ≤ (V.move g).firstMinimum :=
  hg.le_firstMinimum A A' ho h_gap h_wt hA hA' ha ha_im hF.1.1.rat_mul
    (apply_mul_of_mem_rapidOfLevel hF) h_hol

/-- A form vanishes when kernels approximating `K₀` at its peaks have zero weighted integrals
and `(4 * Γ + 1) * error < 1`, where `Γ` is the tail integral bound and `error` multiplies
`‖K₀ 1‖ * maxOpNorm h^(6*d)`. -/
private theorem eq_zero_of_orthogonal_peak_approximations
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Nonempty n]
    {s : n → ℤˣ} {o : n → ℤ} {u u' : InfinitePlace E → n → ℤ}
    (V : Space E n s) {a : 𝓞 E} {A A' : ℝ} {t : ℕ}
    (h_rank : Fintype.card n ≤ t)
    (hu : IsDominantWeightFamilyWithHolomorphicGap s o (holomorphicKernelGap (Core.numInfPlaces E) t) u)
    (hu' : IsDominantWeightFamilyWithHolomorphicGap s o (holomorphicKernelGap (Core.numInfPlaces E) t) u')
    {L : InfinitePlace E → ℕ} (hL : ∀ τ (i : n), |2 * u τ i + twoRho (-o) ⊤ i| ≤ L τ)
    (hu_le : ∀ (τ : InfinitePlace E) (i : n), |(u τ i : ℝ)| ≤ A) (hA : 2 ≤ A)
    (hA' : 1 ≤ A') (ha : star a = -a)
    (ha_im : ∀ τ : InfinitePlace E, (Φ τ a.val).im ∈ Set.Ioc 0 A')
    {F : UnitaryGroups.G E s → ℂ} (hF : F ∈ rapidOfLevel V a) (hF_hol : IsAdelicHol o u F)
    {K₀ : GInf E s → ℂ} {C : ℝ} (hK₀_ne : K₀ 1 ≠ 0)
    (hK₀_le : ∀ h : GInf E s, ‖K₀ h‖ ≤ C) {error : ℝ}
    (h_small :
      (4 * holomorphicMinorTailIntegralBound (Fintype.card n)
        (kernelSeparationExponent (Core.numInfPlaces E) t) L + 1) *
        error < 1) :
    let d := kernelSeparationExponent (Core.numInfPlaces E) t
    (∀ x : UnitaryGroups.G E s, (√(A * A'))⁻¹ ≤ (V.move x).firstMinimum →
      ∃ K : GInf E s → ℂ, IsHolOfWeight s o (u - u') K ∧
        (∀ h, ‖K h - K₀ h‖ ≤
          (error * ‖K₀ 1‖) * maxOpNorm h ^ (6 * d)) ∧
        ∫ h : GInf E s, star (F (x * (h, 1))) * K h * holMinorsPi s u' h = 0) →
    F = 0 := by
  intro d h_approx
  by_contra hF_ne
  obtain ⟨z, hz⟩ := exists_isPeak_of_mem_rapidOfLevel hF hF_ne
  have ht_pos : 0 < t := Fintype.card_pos.trans_le h_rank
  have hf : 0 < Core.numInfPlaces E := Fintype.card_pos
  have h_gap_one (τ : InfinitePlace E) : HasHolGap s (u τ) 1 := by
    intro i j hi hj
    have h_one : (1 : ℤ) ≤ (holomorphicKernelGap (Core.numInfPlaces E) t : ℤ) :=
      by exact_mod_cast one_le_holomorphicKernelGap hf ht_pos
    exact (add_le_add_right h_one _).trans (hu.hasHolGap τ i j hi hj)
  have hK_small : ‖K₀ 1‖ ≤
      (4 * holomorphicMinorTailIntegralBound (Fintype.card n) d L + 1) * (error * ‖K₀ 1‖) :=
    norm_apply_one_le_of_forall_isPeak h_rank hu hu' hL hF.1.1.continuous
      hF_hol hz hK₀_le fun x hx ↦
        h_approx x (hx.le_firstMinimum_of_mem_rapidOfLevel hF hu.isPosFirstOrder h_gap_one hu_le
          hA hA' ha ha_im hF_hol)
  have h_lt := mul_lt_mul_of_pos_right h_small (norm_pos_iff.2 hK₀_ne)
  rw [mul_assoc, one_mul] at h_lt
  exact (not_le_of_gt h_lt) hK_small

open Finset Fintype Fock in
/-- Orthogonality of all period combinations against the staircase kernel forces `F = 0`
when the approximations have relative error `error` and `(4 * Γ + 1) * error < 1`.
Here `Γ` is the holomorphic minor tail integral bound for the weight of `star F`. -/
theorem eq_zero_of_orthogonal_staircase_class_pairing
    {E n n' I : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype n'] [DecidableEq n'] [Fintype I]
    {s : n → ℤˣ} {o : n → ℤ} {ord : n → ℕ} {l : n → ℤ}
    {u : InfinitePlace E → n → ℤ} (S : Space E n s) {a : 𝓞 E} {A A' : ℝ} {t : ℕ}
    (h_rank : card n ≤ t)
    (hu : IsDominantWeightFamilyWithHolomorphicGap s o (holomorphicKernelGap (Core.numInfPlaces E) t) u)
    {L : InfinitePlace E → ℕ} (hL : ∀ τ (i : n), |2 * u τ i + twoRho (-o) ⊤ i| ≤ L τ)
    (hl : ∀ i j, s i = s j → o i < o j → l i < l j) (hl_inj : l.Injective)
    (ho_count : ∀ i, ord i = #{j : n | s j = s i ∧ s i * l i < s i * l j})
    (hu_le : ∀ τ i, |(u τ i : ℝ)| ≤ A) (hA : 2 ≤ A)
    (hA' : 1 ≤ A') (ha : star a = -a)
    (ha_im : ∀ τ : InfinitePlace E, (Φ τ a.val).im ∈ Set.Ioc 0 A')
    {κ : InfinitePlace E → ℕ → ℕ}
    (hκ : ∀ τ i, card {j : n // s j = -1} < i → κ τ i = 0)
    (𝔪 : Modulus E) {N : 𝓞 E} [Fact (N ≠ 0)]
    (hN : 𝔪.ideal = Ideal.span {N}) (h𝔪 : Nonempty 𝔪.places)
    {α β : AutChar E} {w : InfinitePlace E → ℤ}
    (hα : α.HasWeight (fun _ ↦ Exchange.negCount s) 1) (hβ : β.HasWeight w 1)
    (h_rank_kernel : 2 * card n < card n') (z : n ↪ n')
    (F : UnitaryGroups.G E s → ℂ) (period : I → UnitaryGroups.G E s → ℂ)
    (hF : star F ∈ rapidOfLevel S a) (hF_hol : IsAdelicHol o u (star F))
    (h_level : ∀ i, F * period i ∈ rapidOfLevel S N)
    {K₀ : GInf E s → ℂ} {C : ℝ} (hK₀_ne : K₀ 1 ≠ 0)
    (hK₀_le : ∀ h : GInf E s, ‖K₀ h‖ ≤ C) {error : ℝ}
    (h_small :
      (4 * holomorphicMinorTailIntegralBound (card n) (kernelSeparationExponent (Core.numInfPlaces E) t) L + 1) *
        error < 1) :
    let u' (τ : InfinitePlace E) := staircaseWeight n' s ord (Pi.single (-1) (κ τ)) (-w τ)
    let kernel (g : UnitaryGroups.G E s) (p : StdClasses (principalLevel n' N)) :=
      ThetaLift.Rows.negativeColumnInclusionKernel S α β 𝔪 z ord κ g p.out
    let d := kernelSeparationExponent (Core.numInfPlaces E) t
    IsDominantWeightFamilyWithHolomorphicGap s o (holomorphicKernelGap (Core.numInfPlaces E) t) u' →
    (∀ i x, IsHolOfWeight s o (u - u') (fun h : GInf E s ↦ period i (x * (h, 1)))) →
    (∀ i ζ, ∫ g, F g * period i g * kernelClassPairing kernel ζ g ∂S.quotMeasure = 0) →
    (∀ x : UnitaryGroups.G E s, (√(A * A'))⁻¹ ≤ (S.move x).firstMinimum →
      ∃ c : I → ℂ, ∀ h : GInf E s, ‖(∑ i, c i * period i (x * (h, 1))) - K₀ h‖ ≤
        (error * ‖K₀ 1‖) * maxOpNorm h ^ (6 * d)) →
    F = 0 := by
  intro u' kernel d hu' h_hol_period h_orth h_approx
  suffices h_star : star F = 0 from star_eq_zero.1 h_star
  refine eq_zero_of_orthogonal_peak_approximations S h_rank hu hu' hL
    hu_le hA hA' ha ha_im hF hF_hol hK₀_ne hK₀_le h_small ?_
  intro x hx
  obtain ⟨c, hc⟩ := h_approx x hx
  refine ⟨fun h ↦ ∑ i, c i * period i (x * (h, 1)),
    .sum _ fun i ↦ h_hol_period i x, hc, ?_⟩
  simpa only [Pi.star_apply, star_star] using
    ThetaLift.Rows.integral_mul_sum_eq_zero_of_staircase_class_pairing hu.isPosFirstOrder hl hl_inj
      ho_count hκ S 𝔪 hN h𝔪 hα hβ h_rank_kernel z F period h_level hu'.isKDominant
      (integrable_holMinorsPi (t := t) h_rank hu')
      h_orth c x

/-- Integrate a coefficient against the carrier and the weight:
`∫ x, carrier x * coefficient x h * weight x`. -/
noncomputable def weightedCoefficientIntegral {G H : Type*} [MeasureSpace G]
    (carrier : G → ℂ) (coefficient : G → H → ℂ) (weight : G → ℂ) (h : H) : ℂ :=
  ∫ x, carrier x * coefficient x h * weight x

/-- The uniform bound from the peak, the identity coefficient, and the weight is
`2 * ‖peak‖ * ‖coefficient‖ * tailBound * weightNormSq`. -/
noncomputable def weightedCoefficientIntegralBound (peak coefficient : ℂ)
    (tailBound weightNormSq : ℝ) : ℝ :=
  2 * ‖peak‖ * ‖coefficient‖ * tailBound * weightNormSq

/-- The integral of a kernel approximated with error coefficient `ε` yields a period
approximation with error coefficient `2 * ε * Γ`. Here `Γ` bounds the product of the
holomorphic minor tail integrals, and the period error is relative to `‖F₀ 1‖`. -/
theorem coefficientIntegral_spec_of_kernel_approximation
    {E n n' r I X : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype n'] [DecidableEq n']
    [Fintype r] [DecidableEq r] [Fintype I]
    {s : n → ℤˣ} {s' : n' → ℤˣ} {sr : r → ℤˣ} {o : n → ℤ}
    {u v : InfinitePlace E → n → ℤ} {t : ℕ}
    (h_rank : Fintype.card n ≤ t)
    (hu : IsDominantWeightFamilyWithHolomorphicGap s o (holomorphicKernelGap (Core.numInfPlaces E) t) u)
    (hv : IsDominantWeightFamilyWithHolomorphicGap s o (holomorphicKernelGap (Core.numInfPlaces E) t) v)
    {L : InfinitePlace E → ℕ} (hL : ∀ τ (i : n), |2 * u τ i + twoRho (-o) ⊤ i| ≤ L τ)
    -- The translated peak, its coefficient, and restriction to the real group of interest.
    {f : GInf E s → ℂ} (hf : Continuous f) (hf_ne : f 1 ≠ 0)
    (hf_peak : ∀ h, ‖f h‖ ≤ 2 * ‖f 1‖)
    (C : GInf E s → GInf E s' → ℂ) (hC : ∀ h, Continuous (fun x ↦ C x h))
    (hC_ne : C 1 1 ≠ 0) (hC_le : ∀ x h, ‖C x h‖ ≤ ‖C 1 1‖)
    (e : GInf E sr → GInf E s') (e_one : e 1 = 1)
    (e_norm : ∀ h, maxOpNorm (e h) ≤ maxOpNorm h)
    (h_reproduce : Integrable (fun x ↦ f x * C x 1 * holMinorsPi s v x) →
      ∫ x, f x * C x 1 * holMinorsPi s v x =
        (∫ x, ‖holMinorsPi s u x‖ ^ 2 : ℝ) * (f 1 * C 1 1))
    -- Kernel approximation and its expansion in periods.
    (K : X → GInf E s → GInf E s' → ℂ) (period : I → X → GInf E sr → ℂ)
    (hK : ∀ g h, Continuous (fun x ↦ K g x h))
    {ε : ℝ} (hε : 0 ≤ ε)
    (h_near : ∀ g x h, ‖K g x h - C x h‖ ≤
      ε *
        (maxOpNorm x * maxOpNorm h) ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t) *
        ‖C 1 1‖)
    (h_sum : ∀ g, ∃ c : I → ℂ, ∀ h, ∑ i, c i * period i g h =
      ∫ x, f x * K g x (e h) * holMinorsPi s v x) :
    let d := kernelSeparationExponent (Core.numInfPlaces E) t
    let Γ := holomorphicMinorTailIntegralBound (Fintype.card n) d L
    let J : ℝ := ∫ x, ‖holMinorsPi s u x‖ ^ 2
    let F₀ (h : GInf E sr) := weightedCoefficientIntegral f C (holMinorsPi s v) (e h)
    F₀ 1 ≠ 0 ∧
    (∀ h, ‖F₀ h‖ ≤ weightedCoefficientIntegralBound (f 1) (C 1 1) Γ J) ∧
    ∀ g, ∃ c : I → ℂ, ∀ h, ‖∑ i, c i * period i g h - F₀ h‖ ≤
      2 * ε * Γ * ‖F₀ 1‖ * maxOpNorm h ^ (6 * d) := by
  intro d Γ J F₀
  have hJ : 0 < J := integral_norm_holMinorsPi_sq_pos (t := t) h_rank hu
  have hΓ : 0 ≤ Γ := by
    dsimp only [Γ, holomorphicMinorTailIntegralBound, formalDegreeTailIntegralBound]
    positivity
  have h_bound {A : GInf E s → ℂ} {B : ℝ} (hA : Continuous A)
      (hA_le : ∀ x, ‖A x‖ ≤ B * maxOpNorm x ^ (6 * d)) :
      Integrable (fun x ↦ f x * A x * holMinorsPi s v x) ∧
      ‖∫ x, f x * A x * holMinorsPi s v x‖ ≤ 2 * ‖f 1‖ * B * Γ * J := by
    have h_mul (x : GInf E s) :
        ‖f x * A x‖ ≤ 2 * ‖f 1‖ * B * maxOpNorm x ^ (6 * d) := by
      grw [norm_mul, hf_peak, hA_le, ← mul_assoc]
    simpa only [Pi.mul_def, Pi.mul_apply, Γ, J, d] using
      integrable_mul_holMinorsPi h_rank hu hv hL (hf.mul hA) h_mul
  have h_coeff (h : GInf E s') :
      Integrable (fun x ↦ f x * C x h * holMinorsPi s v x) ∧
      ‖∫ x, f x * C x h * holMinorsPi s v x‖ ≤ 2 * ‖f 1‖ * ‖C 1 1‖ * Γ * J :=
    h_bound (hC h) fun x ↦ (hC_le x h).trans
      (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (one_le_maxOpNorm x)))
  have h_one : F₀ 1 = J * (f 1 * C 1 1) := by
    simp only [F₀, weightedCoefficientIntegral, e_one]
    exact h_reproduce (h_coeff 1).1
  refine ⟨by simp [h_one, hJ.ne', hf_ne, hC_ne], fun h ↦ (h_coeff (e h)).2, fun g ↦ ?_⟩
  obtain ⟨c, hc⟩ := h_sum g
  refine ⟨c, fun h ↦ ?_⟩
  let A (x : GInf E s) := K g x (e h) - C x (e h)
  let error := ε * maxOpNorm (e h) ^ (6 * d) * ‖C 1 1‖
  have hA_le (x : GInf E s) : ‖A x‖ ≤ error * maxOpNorm x ^ (6 * d) :=
    (h_near g x (e h)).trans_eq (by dsimp only [error]; rw [mul_pow]; ring)
  obtain ⟨hA_int, hA_bound⟩ := h_bound (A := A) ((hK g (e h)).sub (hC (e h))) hA_le
  have h_diff : (∑ i, c i * period i g h) - F₀ h =
      ∫ x, f x * A x * holMinorsPi s v x := by
    simp only [F₀, weightedCoefficientIntegral]
    rw [hc, sub_eq_iff_eq_add, ← integral_add hA_int (h_coeff (e h)).1]
    simp [A, ← add_mul, ← mul_add]
  have norm_one : ‖F₀ 1‖ = J * (‖f 1‖ * ‖C 1 1‖) := by
    simp [h_one, abs_of_pos hJ]
  calc ‖(∑ i, c i * period i g h) - F₀ h‖
    _ ≤ 2 * ‖f 1‖ * error * Γ * J := by rwa [h_diff]
    _ ≤ 2 * ‖f 1‖ * (ε * maxOpNorm h ^ (6 * d) * ‖C 1 1‖) * Γ * J := by
      unfold error
      grw [e_norm h]
    _ = 2 * ε * Γ * ‖F₀ 1‖ * maxOpNorm h ^ (6 * d) := by
      rw [norm_one]
      ring

end DiscreteSeries

namespace UnitaryGroups.Space

open UnitaryGroups.Rows

/-- Appending a space whose moved lattice has first minimum one cannot lower
the first minimum of the original moved lattice. -/
lemma firstMinimum_move_le_sum_of_one_le
    {E n m : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {s : n → ℤˣ} {t : m → ℤˣ} (S : Space E n s) (T : Space E m t) (g : G E s) (h : G E t)
    (h_min : 1 ≤ (T.move h).firstMinimum) :
    (S.move g).firstMinimum ≤ ((S.sum T).move (G.sum (g, h))).firstMinimum :=
  (le_inf le_rfl ((Space.firstMinimum_le_one (V := S.move g)).trans h_min)).trans
    inf_le_firstMinimum_sum

end UnitaryGroups.Space

namespace ThetaLift.DescentPair

open NumberField Fock Finset Fintype MeasureTheory ThetaLift.Rows

/-- The conjugate of the normalized descent is holomorphic when the Fock data
of the descent pair have the indicated holomorphic weight. -/
private lemma isAdelicHol_star_normalizedDescent
    {E n m : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (O : DescentPair E n m) (order : n → ℤ) (u : InfinitePlace E → n → ℤ)
    {γ e : InfinitePlace E → ℤ} {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
    [AutChar.HasWeight O.charW γ ψ] [AutChar.HasWeight O.charV e ψ']
    (h_hol : ∀ ξ, polyVector (realSigns E (homSigns O.signs 1)) (O.fockPoly ξ) ∈
      holomorphicData O.signs 1 order u γ e)
    (Ξ : O.FormV) :
    IsAdelicHol order u fun g ↦ star (O.normalizedDescent Ξ g) := by
  simpa [normalizedDescent, DescentPair.conjKernel, classSum, Rat.smul_def,
    ↓ finsum_eq_sum_of_fintype] using!
    fun g ↦ .sum _ fun _ ↦ isAdelicHol_pairTheta (h_hol _) g

/-- The fitted parameter determines the holomorphic weight of the conjugate
of a normalized descent. -/
private lemma FitsParams.isAdelicHol_star_normalizedDescent
    {E r n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    {O : DescentPair E r n} {l : InfinitePlace E → r → ℤ}
    (h_fit : O.FitsParams l) (τ₀ : InfinitePlace E) (Ξ : O.FormV) :
    IsAdelicHol (positiveFirstOrder O.signs O.numbering)
      (fun τ ↦ (toHCParam O.signs (-l τ)).lowestKType)
      (fun g ↦ star (O.normalizedDescent Ξ g)) := by
  let _ : O.charW.HasWeight (fun _ ↦ Exchange.negCount O.signs) 1 :=
    WeilData.hasWeight_upsilonU1_pow _
  let _ : O.charV.HasWeight (fun τ ↦ (card n / 2 : ℕ) + O.weight τ) O.tamePart :=
    O.hasWeight.hasWeight_rankTwist
  obtain ⟨⟨P, h_joint, h_top⟩, -⟩ := h_fit.exists_isJointHarmonic
  let pol := polyVector (realSigns E (homSigns O.signs 1)) ∘ₗ O.fockPoly
  refine ThetaLift.DescentPair.isAdelicHol_star_normalizedDescent O _ _ ?_ Ξ
  intro ξ
  exact mem_holomorphicData_of_highestVector pol (fun τ ↦ (h_joint τ).hasGap_row.injective)
    (realPairWeil_fockPoly O)
    (prod_mem_holomorphicData (h_fit.isPosFirstOrder_positiveFirstOrder τ₀)
      (fun τ _ _ h_sign h_order ↦ h_fit.param_lt_of_positiveFirstOrder_lt τ h_sign h_order)
      (fun τ ↦ (h_joint τ).isJointHighest) h_top).2

/-- In the stable range, the adjoint of a principal-level theta lift from
a sharp block is surjective. Hence all principal forms have holomorphic
conjugate of the fitted lowest weight. -/
lemma FitsParams.isAdelicHol_star_principalForm
    {E r n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Nonempty r] [Fintype n] [DecidableEq n]
    {O : DescentPair E r n} {l : InfinitePlace E → r → ℤ}
    [Module.Finite ℂ (O.PrincipalFormW l)] [Module.Finite ℂ O.FormV]
    (h_fit : O.FitsParams l) (τ₀ : InfinitePlace E) (h_stable : 2 * card r < card n)
    (h_level : (∀ i j : r, O.signs i = O.signs j) ∨ Nonempty (O.levelModulus 1).places)
    (F : O.PrincipalFormW l) :
    IsAdelicHol (positiveFirstOrder O.signs O.numbering)
      (fun τ ↦ (toHCParam O.signs (-l τ)).lowestKType)
      (fun g ↦ star ((F.val : G E O.signs → ℂ) g)) := by
  let L := O.thetaLiftAtPrincipalLevel h_fit
  obtain ⟨y, hy⟩ : ∃ y : O.PrincipalFormW l, L.adjoint (L y) = F :=
    (L.adjoint ∘ₗ L).surjective_of_injective
      ((LinearMap.adjoint_comp_self_injective_iff L).mpr
        (O.thetaLiftAtPrincipalLevel_injective_of_isSharp h_fit h_stable
          (O.isSharp_blockDatum h_level))) F
  have h_descent : (F.val : G E O.signs → ℂ) = O.normalizedDescent (L y) := by
    rw [← hy]
    exact O.coe_adjoint_thetaLiftAtPrincipalLevel h_fit (L y)
  rw [h_descent]
  exact h_fit.isAdelicHol_star_normalizedDescent τ₀ (L y)

end ThetaLift.DescentPair

namespace DiscreteSeries

open NumberField Matrix MvPolynomial Norms.L2Operator Fock Prod ThetaLift.Rows

/-- By unitarity, the Fock coefficient of a nonzero polynomial is nonzero at the
identity and its norm is everywhere bounded by its norm there. -/
lemma polyMatrixCoeff_ne_zero_and_norm_le
    {E n m : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (s : n → ℤˣ) (t : m → ℤˣ) (γ e : InfinitePlace E → ℤ)
    (Q : MvPolynomial (InfinitePlace E × m × n) ℂ) (hQ : Q ≠ 0) :
    polyMatrixCoeff s t γ e Q 1 1 ≠ 0 ∧
      ∀ (h : GInf E s) (h' : GInf E t),
        ‖polyMatrixCoeff s t γ e Q h h'‖ ≤ ‖polyMatrixCoeff s t γ e Q 1 1‖ := by
  let ε := realSigns E (homSigns s t)
  let v := polyVector ε Q
  obtain ⟨_, _, _, l, h_inner, h_unitary⟩ :=
    (isUnitaryRep_detTwist (ε := ε) (f := .id _) (γ := 0) (one_mul _).ge).exists_innerProductSpace
  have h_norm :
      ‖polyMatrixCoeff s t γ e Q 1 1‖ = ‖l v‖ * ‖l v‖ := by
    simp [polyMatrixCoeff, ε, v, ← h_inner, mk_one_one, inner_self_eq_norm_sq_to_K, sq]
  have h_v : v ≠ 0 := fun h ↦ hQ (polyVector_injective (ε := ε) (h.trans (map_zero _).symm))
  have h_pos : 0 < ‖l v‖ := norm_pos_iff.mpr (by simpa using h_v)
  refine ⟨fun h ↦ ?_, fun h h' ↦ ?_⟩
  · rw [h, norm_zero] at h_norm
    exact (mul_pos h_pos h_pos).ne' h_norm.symm
  · have h_phase : ‖polyMatrixCoeff s t γ e Q h h'‖ =
        ‖inner ℂ (l v) (l (realWeil (pairHomInf (h, h')) v))‖ := by
      simp [polyMatrixCoeff, realPairWeil, v, ε, ← h_inner]
    have h_iso : ‖l (realWeil (pairHomInf (h, h')) v)‖ = ‖l v‖ := by
      simpa [ε] using h_unitary (pairHomInf (h, h')) v
    grw [h_phase, norm_inner_le_norm, h_iso, h_norm]

end DiscreteSeries

end
