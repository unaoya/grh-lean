module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import KeyTheorems.PoincareMap.DiscreteSeries.ArchimedeanCells.ComplexPlace
public import New.LowerBound.ComparisonOperators.ThetaKernelIsolation
public import New.LowerBound.CarrierForms.ClassSumExchanges
public import AutomorphicTheory.ThetaLift.SiegelWeil.RallisInner.Reproduction
public import New.ThetaLift.PairLifts.CharacterLiftNorm -- shake: keep
public import New.ThetaLift.SingleLifts.AdjointThetaLift
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import New.LowerBound.ComparisonGeometry.LineCoordinates
public import AutomorphicTheory.AutomorphicForm.General.ClassCount

/-!
# Products span

For admissible data D (`New.Data`) and 1 ≤ j ≤ m, let 𝖥_i = `New.Data.traceDatumCarrierPeriod j i` be the functions
on the unitary group of W_j = `New.Data.spaceW j`, one for each choice i, and let θ° be the theta
kernel of (W_j, V°). A good form (`New.Data.GoodForm`) is a form of principal level at the chosen
places in the image of the idempotent `New.Data.e₀`. We show that a good form y on W_j with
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
3. At every peak g, 𝖥^g(g h) is close to 𝖥⁰(h), for one bounded function 𝖥⁰ with 𝖥⁰(1) ≠ 0
   (`New.Data.carrierCoefficientIntegral_spec`).
4. The real test integral and the mean over peaks give vanishing
   (`DiscreteSeries.eq_zero_of_orthogonal_staircase_class_pairing`).

Steps 1 and 3 do not involve y and come first in this file.

## Main definitions and results

* `New.Data.averagedKernelDatum_error_le` (sparse sums): for V, V' of ranks at
  most t and Q homogeneous of degree at most b^(3/2), if λ₁(g) λ₁(g') ≥ b^(−13), then the datum
  `averagedKernelDatum` at g, g' makes the theta kernel at (g h, g' h') close to c_Q(h, h').
* `New.Data.exists_isPeak_carrierForm`: the carrier `New.Rows.carrierForm` has a peak g₁, and
  λ₁(g₁) ≥ (5 b √b)^(−1/2).
* `New.Data.carrierCoefficientIntegral_spec`: the carrier coefficient integral F₀ at a carrier peak
  is bounded and F₀(1) ≠ 0. Then, when λ₁(g) ≥ (5
  b²⁴)^(−1/2), some combination F of the 𝖥_i satisfies |F(g h) − F₀(h)| ≤ 2 b^(−19 n_*) |F₀(1)|
  |h|^(6 n_*).
* `ThetaLift.Rows.kernelClassPairing`: the pairing of a form on V°, given by its values at the classes,
  with the kernel θ°.
* `New.Data.eq_zero_of_integral_traceDatumCarrierPeriod_thetaKernelPairing`: products span.

Notions from other files:
* `New.Data.b`: The large scale b of the data, the weight at the b-places, as a real number.
* `ThetaLift.kernelSeparationExponent`: The number n_* = 2ft³, where f is the number of infinite places of E and t = 5r.
* `New.Data.SecondFactorIndex`: The index set of V°: the r indices of W_j and t − 9m − 1 − r further
  ones.
* `Exchange.CarrierIndex`: The index set of the space S of signature (2m, m).
* `New.Data.conjHolomorphicWeight`, `New.Data.kernelWeight`: The weights u of the conjugate of y and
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

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

namespace ThetaLift.Rows

open Matrix Norms.L2Operator New.Rows NumberField

/-- A nonzero rapidly decreasing holomorphic form has a peak at which the first
minimum has the lower bound given by the weight and the principal level. -/
lemma exists_isPeak_firstMinimum_ge_of_mem_rapidOfLevel
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Nonempty n]
    {s : n → ℤˣ} {V : Space E n s} {o : n → ℤ} {u : InfinitePlace E → n → ℤ}
    {F : G E s → ℂ} {p : 𝓞 E} {A A' : ℝ}
    (ho : IsPosFirstOrder s o) (h_gap : ∀ w, HasHolGap s (u w) 1)
    (h_wt : ∀ w i, |(u w i : ℝ)| ≤ A) (hA : 2 ≤ A) (hA' : 1 ≤ A')
    (hp : star p = -p) (hp_im : ∀ w : InfinitePlace E, (Φ w p.val).im ∈ Set.Ioc 0 A')
    (h_rapid : F ∈ rapidOfLevel V p) (hF : F ≠ 0) (h_hol : IsAdelicHol o u F) :
    ∃ g, IsPeak F g ∧ (√(A * A'))⁻¹ ≤ (V.move g).firstMinimum := by
  obtain ⟨g, hg⟩ := exists_isPeak_of_mem_rapidOfLevel h_rapid hF
  obtain ⟨⟨h_autom, -⟩, h_level⟩ := mem_rapidOfLevel_iff.mp h_rapid
  exact ⟨g, hg, hg.le_firstMinimum A A' ho h_gap h_wt hA hA' hp hp_im h_autom.rat_mul h_level h_hol⟩

/-- Adjoining an identity block does not increase the archimedean operator norm.
Formerly `New.Data.maxOpNorm_sum_one_le` used the standard negative and positive padding. -/
lemma maxOpNorm_blockSumOne_le {E n p : Type} [Field E] [NumberField E] [IsCMField E]
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype p] [DecidableEq p]
    [Nonempty p] {s : n → ℤˣ} (t : p → ℤˣ) (y : GInf E s) :
    maxOpNorm (G.sum ((y, 1), (1 : G E t))).1 ≤ maxOpNorm y := by
  simp [G.sum, U.sum, pi_norm_le_iff_of_nonempty, one_le_maxOpNorm,
    norm_le_pi_norm (fun w ↦ (y w).1.1)]

section KernelPairing

open Finset

variable {G C V : Type*} [Fintype C] [AddCommMonoid V] [StarAddMonoid V] [Module ℂ V]
  (kernel : G → C → V →ₗ[ℂ] ℂ)

/-- Pair the kernel of each class with the conjugate of its coordinates and sum the results.
Formerly `New.Data.thetaKernelPairing` used the second-factor kernel and the Weyl coordinates. -/
def kernelClassPairing (ζ : C → V) (g : G) : ℂ := ∑ c, kernel g c (star (ζ c))

/-- The conjugate-coordinate sum for `kernelClassPairing`, formerly `New.Data.thetaKernelPairing_apply`. -/
lemma kernelClassPairing_apply (ζ : C → V) (g : G) :
    kernelClassPairing kernel ζ g = ∑ c, kernel g c (star (ζ c)) := rfl

/-- Additivity in the coordinates. Formerly `New.Data.thetaKernelPairing_add`. -/
lemma kernelClassPairing_add (ζ η : C → V) (g : G) :
    kernelClassPairing kernel (ζ + η) g =
      kernelClassPairing kernel ζ g + kernelClassPairing kernel η g := by
  simp only [kernelClassPairing, Pi.add_apply, star_add, map_add, sum_add_distrib]

/-- Zero coordinates pair to zero. Formerly `New.Data.thetaKernelPairing_zero`. -/
lemma kernelClassPairing_zero (g : G) : kernelClassPairing kernel 0 g = 0 := by
  simp only [kernelClassPairing, Pi.zero_apply, star_zero, map_zero, sum_const_zero]

open scoped Classical in
/-- Coordinates supported at one class pair with just that kernel.
Formerly `New.Data.thetaKernelPairing_single`. -/
lemma kernelClassPairing_single (c : C) (v : V) (g : G) :
    kernelClassPairing kernel (Pi.single c v) g = kernel g c (star v) := by
  rw [kernelClassPairing, Fintype.sum_eq_single c]
  · rw [Pi.single_eq_same]
  · intro c' hc'
    rw [Pi.single_eq_of_ne hc', star_zero, map_zero]

end KernelPairing

end ThetaLift.Rows

namespace Exchange

/-- Assign one weight to each sign block of the carrier. This is the common expression
behind `New.Data.flatKernelWeight`, `New.Data.holomorphicWeight`, and
`New.Data.antiholomorphicWeight`. -/
def carrierBlockWeight {m : ℕ} (positive negative : ℤ) : CarrierIndex m → ℤ :=
  Sum.elim (fun _ ↦ positive) (fun _ ↦ negative)

open DiscreteSeries Sum in
/-- Constant weights on the two sign blocks are dominant. The difference
between the two weights gives the gap between the blocks. -/
lemma carrierBlockWeight_isKDominant_and_hasHolGap {m gap : ℕ}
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

/-- Each column contributes a minor of size `2 * m`, and the remaining minors have size `m`.
Formerly `New.Data.paddedMinorLocalDegree`; `New.Data.paddedMinorDegree` summed it over the places. -/
def paddedMinorDegreeAt {I : Type*} [Fintype I] (m : ℕ) (columns : I → ℕ)
    (remainingMinors : ℕ) : ℕ :=
  (∑ h, 2 * m * columns h) + m * remainingMinors

open Finset in
/-- The positive minors contribute at most twice the degree of the remaining minors. -/
lemma paddedMinorDegreeAt_le_three_mul_detIndex_add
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

/-- The selected minor rows are injective and retain their signs after padding.
Formerly `New.Data.negIndex_posRowIndex_injective_and_padSigns`. -/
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
lemma linSubst_paddedMinorProd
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
lemma paddedMinorProd_mem_supported_of_signs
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
lemma polyMatrixCoeff_paddedMinorProd_eq_holMinorsPi_mul_conj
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

open NumberField Matrix MvPolynomial Finset Norms.L2Operator New.Rows Fock WeilData Fintype Prod Sum

/-- The sparse theta kernel at a principal square modulus approximates the Weil matrix
coefficient. The generator clears the integral denominators, and the different gives the
separation of nonzero vectors of the homomorphism lattice.
Formerly `New.Data.averagedKernelDatum_error_le` supplied the standard field and level. -/
theorem averagedKernelDatum_error_le_of_principal_square
    {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] [Nonempty n] [Nonempty n'] {s : n → ℤˣ} {s' : n' → ℤˣ}
    (𝔪 : Modulus E) (π : 𝓞 E) {M q conductor t : ℕ} [NeZero M] [NeZero q] [NeZero conductor]
    (h_principal : 𝔪.ideal = Ideal.span {π ^ 2}) (h_normPi : π * star π = M)
    (h_alpha : (q : 𝔸f E) * α.val ∈ Ô E)
    (h_diff : (conductor : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E))
    {b : ℝ} (hb : 0 < b)
    (h_scale : ∀ w : InfinitePlace E, b ^ 6 * ((q : ℝ) / M) ≤
      √(2 * .pi * (Φ w WeilData.j).im) *
        ((b ^ 13)⁻¹ / (6 * conductor * (Core.numInfPlaces E * t : ℝ) ^ 2 * t * t)))
    (h_tail : 100 * (b * √b + 2 * (2 * kernelSeparationExponent (Core.numInfPlaces E) t : ℕ)) /
      (b ^ 6) ^ 2 ≤ (b ^ 10)⁻¹)
    (V : Space E n s) (V' : Space E n' s') (h_rank : card n ≤ t) (h_rank' : card n' ≤ t)
    {χ χ' : AutChar E} {γ e : InfinitePlace E → ℤ} {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (hχ : χ.HasWeight γ ψ) (hχ' : χ'.HasWeight e ψ') {Q : MvPolynomial (InfinitePlace E × n' × n) ℂ} {d : ℕ}
    (hQ : ∀ (r : ℝ) (y : InfinitePlace E × n' × n → ℂ), Q.eval (r • y) = r ^ d * Q.eval y)
    (hd : d ≤ b * √b) {g : UnitaryGroups.G E s} {g' : UnitaryGroups.G E s'}
    (h_min : (b ^ 13)⁻¹ ≤ (V.move g).firstMinimum * (V'.move g').firstMinimum) :
    let Ψ := averagedKernelDatum (S := V) V' χ χ' 𝔪 Q g g'
    ∀ (h : GInf E s) (h' : GInf E s'),
      ‖modKernel V V' χ χ' 𝔪 Ψ Q (g * (h, 1)) (g' * (h', 1)) -
          polyMatrixCoeff s s' γ e Q h h'‖ ≤
        (b ^ (20 * kernelSeparationExponent (Core.numInfPlaces E) t))⁻¹ * (maxOpNorm h * maxOpNorm h') ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t) *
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
      algebraMap E (𝔸f E) c * (α.val * z.val) ∈ Ô E := by
    intro z hz
    rw [Modulus.reduction_eq_zero_iff, h_principal, Ideal.map_span,
      Set.image_singleton, Ideal.mem_span_singleton] at hz
    obtain ⟨y, rfl⟩ := hz
    have h_cancel : algebraMap E (𝔸f E) c *
        (algebraMap (𝓞 E) (Ô E) (π ^ 2) : Ô E) = q := by
      change _ * algebraMap E (𝔸f E) (algebraMap (𝓞 E) E (π ^ 2)) = _
      rw [← map_mul, div_mul_cancel₀ _ hπ_sq, map_natCast]
    rw [MulMemClass.coe_mul, mul_left_comm α.val, ← mul_assoc, h_cancel, ← mul_assoc]
    exact mul_mem h_alpha y.prop
  -- The points of the sparse lattice are `b ^ 6`-separated: the first minimum of the lattice of
  -- homomorphisms is at least `λ₁(g) λ₁(g')` over a constant, and `|Φ w c| = q / M` is small.
  have h_sep (w : InfinitePlace E) : b ^ 6 * ‖Φ w c‖ ≤
      √(2 * .pi * (Φ w WeilData.j).im) * ((V.move g).hom (V'.move g')).firstMinimum := by
    have h_norm : ‖Φ w c‖ = (q : ℝ) / M := by
      simpa [c, sq, -Nat.cast_mul] using
        congrArg (fun x : 𝓞 E ↦ (q : ℝ) / ‖Φ w (x : E)‖) h_normPi
    have h_cond : conductor ≠ 0 := NeZero.ne _
    have ht_pos : 0 < t := Fintype.card_pos.trans_le h_rank
    have h_hom : (b ^ 13)⁻¹ / (6 * conductor * ((Core.numInfPlaces E) * t : ℝ) ^ 2 * t * t) ≤
        ((V.move g).hom (V'.move g')).firstMinimum := by
      grw [← firstMinimum_mul_le_hom _ h_diff, Space.shortBasisConst,
        ← h_min, h_rank, h_rank', h_rank]
      simp [Nat.cast_mul]
    rw [h_norm]
    exact (h_scale w).trans (mul_le_mul_of_nonneg_left h_hom (Real.sqrt_nonneg _))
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
  -- The bound for the other terms of the lattice sum, to be raised to the power `2 n_*`.
  have h_ratio : 100 * (d + 2 * (2 * kernelSeparationExponent (Core.numInfPlaces E) t : ℕ)) / (b ^ 6) ^ 2 ≤ (b ^ 10)⁻¹ := by
    calc
      _ ≤ 100 * (b * √b + 2 * (2 * kernelSeparationExponent (Core.numInfPlaces E) t : ℕ)) /
          (b ^ 6) ^ 2 := by gcongr
      _ ≤ _ := h_tail
  have hΨ := averagedKernelDatum_spec (g := g) V' hχ hχ'
    (div_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne q)) hπ_sq) h_int g' (b ^ 6) (2 * kernelSeparationExponent (Core.numInfPlaces E) t)
    (pow_pos hb _) h_sep h_dim Q rfl d hQ
  refine fun h h' ↦ (hΨ h h').trans ?_
  grw [h_ratio]
  simp only [polyMatrixCoeff, Prod.mk_one_one, map_one, one_apply_eq_self]
  exact le_of_eq (by ring)

/-- Reproduce the integral against a theta kernel using periods of the kernel
on the sum with a definite complement. The coefficient for a complementary
datum and a residue matrix is the product of its reproducing coefficient
and the finite Fourier coefficient of the two-block datum. -/
theorem exists_sum_thetaKernelPeriod_eq_integral_of_reproducing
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
lemma realPairWeil_fockLetters_mem_span_nablaBasis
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
  aesop (add safe sum_mem, simp [toPoly, linearCombination_apply])

/-- Orthogonality to the class pairings of a definite theta kernel forces the
real reproducing integral to vanish. The polynomial in each reproducing term
is represented by a vector supported at its class. -/
theorem integral_mul_sum_eq_zero_of_kernelClassPairing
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
theorem integral_mul_sum_eq_zero_of_staircase_class_pairing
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

open MeasureTheory Matrix Norms.L2Operator NumberField ThetaLift.Rows New.Rows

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

/-- A rapidly decreasing holomorphic form vanishes if, wherever the first minimum
is large enough for a peak, a holomorphic approximation to a fixed nonzero test
kernel is orthogonal to the form. -/
theorem eq_zero_of_orthogonal_peak_approximations
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] [Nonempty n]
    {s : n → ℤˣ} {o : n → ℤ} {u u' : InfinitePlace E → n → ℤ}
    (V : Space E n s) {a : 𝓞 E} {b A' : ℝ} {t : ℕ}
    (h_scale : (2000 * ((t : ℝ) + (2 * (5 * b) + t) + 1) ^ 6 : ℝ) ≤ b ^ 7)
    (hb : (2 : ℝ) ^ 25 ≤ b) (ht : 14 ≤ t)
    (h_rank : Fintype.card n ≤ t) (ho : IsPosFirstOrder s o)
    (hu_dom : ∀ τ : InfinitePlace E, IsKDominant s o (u τ))
    (hu'_dom : ∀ τ : InfinitePlace E, IsKDominant s o (u' τ))
    (hu_gap : ∀ τ : InfinitePlace E, HasHolGap s (u τ) (holomorphicKernelGap (Core.numInfPlaces E) t))
    (hu'_gap : ∀ τ : InfinitePlace E, HasHolGap s (u' τ) (holomorphicKernelGap (Core.numInfPlaces E) t))
    (hu_le : ∀ (τ : InfinitePlace E) (i : n), |(u τ i : ℝ)| ≤ 5 * b)
    (hA' : 1 ≤ A') (ha : star a = -a)
    (ha_im : ∀ τ : InfinitePlace E, (Φ τ a.val).im ∈ Set.Ioc 0 A')
    {F : UnitaryGroups.G E s → ℂ} (hF : F ∈ rapidOfLevel V a) (hF_hol : IsAdelicHol o u F)
    {K₀ : GInf E s → ℂ} {C : ℝ} (hK₀_ne : K₀ 1 ≠ 0)
    (hK₀_le : ∀ h : GInf E s, ‖K₀ h‖ ≤ C) :
    let d := kernelSeparationExponent (Core.numInfPlaces E) t
    (∀ x : UnitaryGroups.G E s, (√(5 * b * A'))⁻¹ ≤ (V.move x).firstMinimum →
      ∃ K : GInf E s → ℂ, IsHolOfWeight s o (u - u') K ∧
        (∀ h, ‖K h - K₀ h‖ ≤
          (2 * (b ^ (19 * d))⁻¹ * ‖K₀ 1‖) * maxOpNorm h ^ (6 * d)) ∧
        ∫ h : GInf E s, star (F (x * (h, 1))) * K h * holMinorsPi s u' h = 0) →
    F = 0 := by
  intro d h_approx
  by_contra hF_ne
  obtain ⟨z, hz⟩ := exists_isPeak_of_mem_rapidOfLevel hF hF_ne
  have ht_pos : 0 < t := by omega
  have hf : 0 < Core.numInfPlaces E := Fintype.card_pos
  have hb₁₀ : 10 < b := (by norm_num : (10 : ℝ) < 2 ^ 25).trans_le hb
  have h_gap_one (τ : InfinitePlace E) : HasHolGap s (u τ) 1 := by
    intro i j hi hj
    have h_one : (1 : ℤ) ≤ (holomorphicKernelGap (Core.numInfPlaces E) t : ℤ) :=
      by exact_mod_cast one_le_holomorphicKernelGap hf ht_pos
    exact (add_le_add_right h_one _).trans (hu_gap τ i j hi hj)
  have hK_small : ‖K₀ 1‖ ≤ (4 * b ^ d + 1) * (2 * (b ^ (19 * d))⁻¹ * ‖K₀ 1‖) :=
    norm_apply_one_le_of_forall_isPeak h_scale hb ht h_rank ho hu_dom hu'_dom hu_gap hu'_gap
      hu_le hF.1.1.continuous hF_hol hz hK₀_le fun x hx ↦
        h_approx x (hx.le_firstMinimum (5 * b) A' ho h_gap_one hu_le (by linarith) hA'
          ha ha_im hF.1.1.rat_mul (apply_mul_of_mem_rapidOfLevel hF) hF_hol)
  have h_pow : 10 < b ^ d :=
    hb₁₀.trans_le (le_self_pow₀ (by linarith) (kernelSeparationExponent_pos hf ht_pos).ne')
  have h_lt : (4 * b ^ d + 1) * (2 * (b ^ (19 * d))⁻¹) < 1 := by
    rw [← mul_assoc, mul_inv_lt_iff₀ (by positivity), one_mul, mul_comm 19, pow_mul b d]
    calc (4 * b ^ d + 1) * 2 < (b ^ d) ^ 2 := by nlinarith
      _ ≤ (b ^ d) ^ 19 := pow_le_pow_right₀ (by linarith) (by norm_num)
  nlinarith [norm_pos_iff.2 hK₀_ne]

open Finset Fintype Fock in
/-- Orthogonality `∫ g, F g * period i g * kernelClassPairing kernel ζ g = 0`
forces `F = 0` when combinations of the periods approximate the same nonzero test
function at points with sufficiently large first minimum. The real-place test
integral uses the staircase weight of the second factor. -/
theorem eq_zero_of_orthogonal_staircase_class_pairing
    {E n n' I : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype n'] [DecidableEq n'] [Fintype I]
    {s : n → ℤˣ} {o : n → ℤ} {ord : n → ℕ} {l : n → ℤ}
    {u : InfinitePlace E → n → ℤ} (S : Space E n s) {a : 𝓞 E} {b A' : ℝ} {t : ℕ}
    (h_scale : (2000 * ((t : ℝ) + (2 * (5 * b) + t) + 1) ^ 6 : ℝ) ≤ b ^ 7)
    (hb : (2 : ℝ) ^ 25 ≤ b) (ht : 14 ≤ t) (h_rank : card n ≤ t)
    (ho : IsPosFirstOrder s o)
    (hl : ∀ i j, s i = s j → o i < o j → l i < l j) (hl_inj : l.Injective)
    (ho_count : ∀ i, ord i = #{j : n | s j = s i ∧ s i * l i < s i * l j})
    (hu_dom : ∀ τ, IsKDominant s o (u τ))
    (hu_gap : ∀ τ, HasHolGap s (u τ) (holomorphicKernelGap (Core.numInfPlaces E) t))
    (hu_le : ∀ τ i, |(u τ i : ℝ)| ≤ 5 * b)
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
    (hK₀_le : ∀ h : GInf E s, ‖K₀ h‖ ≤ C) :
    let u' (τ : InfinitePlace E) := staircaseWeight n' s ord (Pi.single (-1) (κ τ)) (-w τ)
    let kernel (g : UnitaryGroups.G E s) (p : StdClasses (principalLevel n' N)) :=
      ThetaLift.Rows.negativeColumnInclusionKernel S α β 𝔪 z ord κ g p.out
    let d := kernelSeparationExponent (Core.numInfPlaces E) t
    (∀ τ, IsKDominant s o (u' τ)) →
    (∀ τ, HasHolGap s (u' τ) (holomorphicKernelGap (Core.numInfPlaces E) t)) →
    (∀ i x, IsHolOfWeight s o (u - u') (fun h : GInf E s ↦ period i (x * (h, 1)))) →
    (∀ i ζ, ∫ g, F g * period i g * kernelClassPairing kernel ζ g ∂S.quotMeasure = 0) →
    (∀ x : UnitaryGroups.G E s, (√(5 * b * A'))⁻¹ ≤ (S.move x).firstMinimum →
      ∃ c : I → ℂ, ∀ h : GInf E s, ‖(∑ i, c i * period i (x * (h, 1))) - K₀ h‖ ≤
        (2 * (b ^ (19 * d))⁻¹ * ‖K₀ 1‖) * maxOpNorm h ^ (6 * d)) →
    F = 0 := by
  intro u' kernel d hu'_dom hu'_gap h_hol_period h_orth h_approx
  suffices h_star : star F = 0 from star_eq_zero.1 h_star
  refine eq_zero_of_orthogonal_peak_approximations S h_scale hb ht h_rank ho
    hu_dom hu'_dom hu_gap hu'_gap hu_le hA' ha ha_im hF hF_hol hK₀_ne hK₀_le ?_
  intro x hx
  obtain ⟨c, hc⟩ := h_approx x hx
  refine ⟨fun h ↦ ∑ i, c i * period i (x * (h, 1)),
    .sum _ fun i ↦ h_hol_period i x, hc, ?_⟩
  simpa only [Pi.star_apply, star_star] using
    ThetaLift.Rows.integral_mul_sum_eq_zero_of_staircase_class_pairing ho hl hl_inj ho_count hκ
      S 𝔪 hN h𝔪 hα hβ h_rank_kernel z F period h_level hu'_dom
      (integrable_holMinorsPi (t := t) h_rank ho hu'_dom hu'_gap) h_orth c x

/-- Integrating a bounded matrix coefficient at a peak gives a bounded nonzero test
function if the coefficient at the identity has the holomorphic reproduction formula.
A kernel approximation before integration yields the corresponding period approximation
after integration, relative to the norm of the test function at the identity. -/
theorem coefficientIntegral_spec_of_kernel_approximation
    {E n n' r I X : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype n'] [DecidableEq n']
    [Fintype r] [DecidableEq r] [Fintype I]
    {s : n → ℤˣ} {s' : n' → ℤˣ} {sr : r → ℤˣ} {o : n → ℤ}
    {u v : InfinitePlace E → n → ℤ} {b : ℝ} {t : ℕ}
    -- The integration weights and the scale of the estimate.
    (h_scale : (2000 * ((t : ℝ) + (2 * (5 * b) + t) + 1) ^ 6 : ℝ) ≤ b ^ 7)
    (hb : (2 : ℝ) ^ 25 ≤ b) (ht : 14 ≤ t)
    (h_rank : Fintype.card n ≤ t) (ho : IsPosFirstOrder s o)
    (hu : ∀ w, IsKDominant s o (u w)) (hv : ∀ w, IsKDominant s o (v w))
    (hu_gap : ∀ w, HasHolGap s (u w) (holomorphicKernelGap (Core.numInfPlaces E) t))
    (hv_gap : ∀ w, HasHolGap s (v w) (holomorphicKernelGap (Core.numInfPlaces E) t))
    (hu_le : ∀ w i, |(u w i : ℝ)| ≤ 5 * b)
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
    (h_near : ∀ g x h, ‖K g x h - C x h‖ ≤
      (b ^ (20 * kernelSeparationExponent (Core.numInfPlaces E) t))⁻¹ *
        (maxOpNorm x * maxOpNorm h) ^ (6 * kernelSeparationExponent (Core.numInfPlaces E) t) *
        ‖C 1 1‖)
    (h_sum : ∀ g, ∃ c : I → ℂ, ∀ h, ∑ i, c i * period i g h =
      ∫ x, f x * K g x (e h) * holMinorsPi s v x) :
    let d := kernelSeparationExponent (Core.numInfPlaces E) t
    let J : ℝ := ∫ x, ‖holMinorsPi s u x‖ ^ 2
    let F₀ (h : GInf E sr) : ℂ := ∫ x, f x * C x (e h) * holMinorsPi s v x
    F₀ 1 ≠ 0 ∧
    (∀ h, ‖F₀ h‖ ≤ 2 * ‖f 1‖ * ‖C 1 1‖ * b ^ d * J) ∧
    ∀ g, ∃ c : I → ℂ, ∀ h, ‖∑ i, c i * period i g h - F₀ h‖ ≤
      2 * (b ^ (19 * d))⁻¹ * ‖F₀ 1‖ * maxOpNorm h ^ (6 * d) := by
  intro d J F₀
  have hJ : 0 < J := integral_norm_holMinorsPi_sq_pos (t := t) h_rank ho hu hu_gap
  have hb_pos : 0 < b := (by norm_num : (0 : ℝ) < 2 ^ 25).trans_le hb
  have h_bound {A : GInf E s → ℂ} {B : ℝ} (hA : Continuous A)
      (hA_le : ∀ x, ‖A x‖ ≤ B * maxOpNorm x ^ (6 * d)) :
      Integrable (fun x ↦ f x * A x * holMinorsPi s v x) ∧
      ‖∫ x, f x * A x * holMinorsPi s v x‖ ≤ 2 * ‖f 1‖ * B * b ^ d * J := by
    refine integrable_mul_holMinorsPi h_scale hb ht h_rank ho hu hv hu_gap hv_gap hu_le (hf.mul hA) ?_
    intro x
    change ‖f x * A x‖ ≤ 2 * ‖f 1‖ * B * maxOpNorm x ^ (6 * d)
    grw [norm_mul, hf_peak, hA_le, ← mul_assoc]
  have h_coeff (h : GInf E s') :
      Integrable (fun x ↦ f x * C x h * holMinorsPi s v x) ∧
      ‖∫ x, f x * C x h * holMinorsPi s v x‖ ≤ 2 * ‖f 1‖ * ‖C 1 1‖ * b ^ d * J :=
    h_bound (hC h) fun x ↦ (hC_le x h).trans
      (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (one_le_maxOpNorm x)))
  have h_one : F₀ 1 = J * (f 1 * C 1 1) := by
    change (∫ x, f x * C x (e 1) * holMinorsPi s v x) = _
    rw [e_one]
    exact h_reproduce (h_coeff 1).1
  refine ⟨by simp [h_one, hJ.ne', hf_ne, hC_ne], fun h ↦ (h_coeff (e h)).2, fun g ↦ ?_⟩
  obtain ⟨c, hc⟩ := h_sum g
  refine ⟨c, fun h ↦ ?_⟩
  let A (x : GInf E s) := K g x (e h) - C x (e h)
  let ε := (b ^ (20 * d))⁻¹ * maxOpNorm (e h) ^ (6 * d) * ‖C 1 1‖
  have hA_le (x : GInf E s) : ‖A x‖ ≤ ε * maxOpNorm x ^ (6 * d) :=
    (h_near g x (e h)).trans_eq (by dsimp only [ε]; rw [mul_pow]; ring)
  obtain ⟨hA_int, hA_bound⟩ := h_bound (A := A) ((hK g (e h)).sub (hC (e h))) hA_le
  have h_diff : (∑ i, c i * period i g h) - F₀ h =
      ∫ x, f x * A x * holMinorsPi s v x := by
    change (∑ i, c i * period i g h) - (∫ x, f x * C x (e h) * holMinorsPi s v x) = _
    rw [hc, sub_eq_iff_eq_add, ← integral_add hA_int (h_coeff (e h)).1]
    simp [A, ← add_mul, ← mul_add]
  have norm_one : ‖F₀ 1‖ = J * (‖f 1‖ * ‖C 1 1‖) := by
    simp [h_one, abs_of_pos hJ]
  have h_pow : (b ^ (20 * d))⁻¹ * b ^ d = (b ^ (19 * d))⁻¹ := by
    field_simp
    ring
  calc ‖(∑ i, c i * period i g h) - F₀ h‖
    _ ≤ 2 * ‖f 1‖ * ε * b ^ d * J := by rwa [h_diff]
    _ ≤ 2 * ‖f 1‖ * ((b ^ (20 * d))⁻¹ * maxOpNorm h ^ (6 * d) * ‖C 1 1‖) * b ^ d * J := by
      unfold ε
      grw [e_norm h]
    _ = 2 * (b ^ (19 * d))⁻¹ * ‖F₀ 1‖ * maxOpNorm h ^ (6 * d) := by
      rw [norm_one, ← h_pow]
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
lemma isAdelicHol_star_normalizedDescent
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
lemma FitsParams.isAdelicHol_star_normalizedDescent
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

open MvPolynomial Finset Fintype WeilData in
/-- The padded-minor coefficient integral is nonzero at a carrier peak.
At points with sufficiently large first minimum, its restriction is approximated
by a sum of periods obtained by adjoining the definite companion. -/
theorem coefficientIntegral_spec_of_paddedMinorProd
    {E n n' k : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Nonempty n'] [Fintype k]
    {m d t : ℕ} [Nonempty (CarrierIndex m)] {s : n → ℤˣ} {s' : n' → ℤˣ}
    {o : CarrierIndex m → ℤ} {w u₂ u : InfinitePlace E → CarrierIndex m → ℤ}
    (ho : IsPosFirstOrder (1 ⊕ᵥ -1 : CarrierIndex m → ℤˣ) o)
    (S : Space E (CarrierIndex m) (1 ⊕ᵥ -1)) (T : Space E n' s')
    {M q conductor : ℕ} [NeZero M] [NeZero q] [NeZero conductor]
    (𝔪 : Modulus E) (π : 𝓞 E) [Fact (π ^ 2 ≠ 0)]
    (h_modulus : 𝔪.ideal = Ideal.span {π ^ 2}) (h_places : Nonempty 𝔪.places)
    (h_normPi : π * star π = M) (h_alpha : (q : 𝔸f E) * α.val ∈ Ô E)
    (h_diff : (conductor : 𝓞 E) ∈ differentIdeal ℤ (𝓞 E))
    {b : ℝ} (hb : (2 : ℝ) ^ 25 ≤ b) (ht : 14 ≤ t)
    (h_scale : (2000 * ((t : ℝ) + (2 * (5 * b) + t) + 1) ^ 6 : ℝ) ≤ b ^ 7)
    (h_separation : ∀ τ : InfinitePlace E, b ^ 6 * ((q : ℝ) / M) ≤
      √(2 * .pi * (Φ τ WeilData.j).im) *
        ((b ^ 13)⁻¹ / (6 * conductor * (Core.numInfPlaces E * t : ℝ) ^ 2 * t * t)))
    (h_tail : 100 * (b * √b + 2 * (2 * kernelSeparationExponent (Core.numInfPlaces E) t : ℕ)) /
      (b ^ 6) ^ 2 ≤ (b ^ 10)⁻¹)
    (h_rank : card (CarrierIndex m) ≤ t) (h_rank' : card n' ≤ t)
    {a χ : AutChar E} {γ ε : InfinitePlace E → ℤ} (ha : a.HasWeight γ 1) (hχ : χ.HasWeight ε 1)
    (negativeRows : Fin m → n') (positiveRows : k → Fin (2 * m) → n')
    (negativeExponent : InfinitePlace E → ℕ) (positiveExponent : InfinitePlace E → k → ℕ)
    (h_neg : ∀ i, s' (negativeRows i) = -1) (h_pos : ∀ k i, s' (positiveRows k i) = 1)
    (h_neg_inj : negativeRows.Injective) (h_pos_inj : ∀ k, (positiveRows k).Injective)
    (Y : StdClasses (principalLevel (FlatIndex m) (π ^ 2)) → Matrix (FlatIndex m) (FlatIndex m) E)
    (hY : ∀ c, IsUnit (Y c))
    (φ : UnitaryGroups.G E (1 ⊕ᵥ -1 : CarrierIndex m → ℤˣ) → ℂ)
    (g₀ : UnitaryGroups.G E (1 ⊕ᵥ -1 : CarrierIndex m → ℤˣ))
    (h_rapid : φ ∈ rapidOfLevel S (π ^ 2)) (h_peak : IsPeak φ g₀)
    (h_hol : IsAdelicHol o w φ)
    (ι : UnitaryGroups.G E s →* UnitaryGroups.G E s')
    (e : GInf E s → GInf E s') (e_one : e 1 = 1)
    (e_norm : ∀ h, maxOpNorm (e h) ≤ maxOpNorm h)
    (h_e : ∀ h, ι (h, 1) = (e h, 1))
    (X : Set (UnitaryGroups.G E s))
    (h_min : ∀ g ∈ X, (b ^ 13)⁻¹ ≤ (S.move g₀).firstMinimum * (T.move (ι g)).firstMinimum) :
    let sign : CarrierIndex m → ℤˣ := 1 ⊕ᵥ -1
    let v := fun _ : InfinitePlace E ↦ (-d ⊕ᵥ card (FlatIndex m) : CarrierIndex m → ℤ)
    let D₀ := kernelSeparationExponent (Core.numInfPlaces E) t
    let Q := Exchange.paddedMinorProd negativeRows positiveRows negativeExponent positiveExponent
    let C := polyMatrixCoeff sign s' γ ε Q
    let F₀ (h : GInf E s) :=
      ∫ x, φ (g₀ * (x, 1)) * C x (e h) * holMinorsPi sign v x
    let I := StdClasses (principalLevel (FlatIndex m) (π ^ 2)) ×
      (InfinitePlace E → Fin d → Fin (2 * m) → FlatIndex m)
    let period (i : Matrix (CarrierIndex m) (n' ⊕ FlatIndex m) 𝔪.ResidueRing × I)
        (g : UnitaryGroups.G E s) :=
      ∫ x, φ x * modKernel S (T.sum (stdSpace E (FlatIndex m))) a χ 𝔪 (traceChar i.1)
        (carrierTracePolynomial Q (Exchange.carrierClassMinorProduct i.2.2 (Y i.2.1)))
        x (G.sum (ι g, (1, i.2.1.out))) ∂S.quotMeasure
    let holWeight (τ : InfinitePlace E) (i : CarrierIndex m) : ℤ :=
      if sign i = 1 then -((∑ k, positiveExponent τ k : ℕ) : ℤ) + (NumberFields.Exchange.negCount s' - ε τ)
      else (card n' - NumberFields.Exchange.negCount s' : ℕ) + (NumberFields.Exchange.negCount s' - ε τ)
    let antiWeight (τ : InfinitePlace E) (i : CarrierIndex m) : ℤ :=
      if sign i = 1 then 0 else negativeExponent τ + NumberFields.Exchange.negCount s'
    (∀ τ, IsKDominant sign o (v τ)) →
    (∀ τ, IsKDominant sign o (u₂ τ)) →
    (∀ τ, IsKDominant sign o (u τ)) →
    (∀ τ, HasHolGap sign (v τ) (holomorphicKernelGap (Core.numInfPlaces E) t)) →
    (∀ τ, HasHolGap sign (u τ) (holomorphicKernelGap (Core.numInfPlaces E) t)) →
    (∀ τ i, |(u τ i : ℝ)| ≤ 5 * b) →
    u₂ = holWeight → u = antiWeight → u = w + v + u₂ →
    ((∑ τ, ((∑ k, card (Fin (2 * m)) * positiveExponent τ k) +
      card (Fin m) * negativeExponent τ) : ℕ) : ℝ) ≤ b * √b →
    F₀ 1 ≠ 0 ∧
    (∀ h, ‖F₀ h‖ ≤ 2 * ‖φ g₀‖ * ‖C 1 1‖ * b ^ D₀ *
      (∫ x, ‖holMinorsPi sign u x‖ ^ 2 : ℝ)) ∧
    ∀ g ∈ X, ∃ c : Matrix (CarrierIndex m) (n' ⊕ FlatIndex m) 𝔪.ResidueRing × I → ℂ, ∀ h,
      ‖∑ i, c i * period i (g * (h, 1)) - F₀ h‖ ≤
        2 * (b ^ (19 * D₀))⁻¹ * ‖F₀ 1‖ * maxOpNorm h ^ (6 * D₀) := by
  intro sign v D₀ Q C F₀ I period holWeight antiWeight
    hv hu₂ hu hv_gap hu_gap hu_le h_holWeight h_antiWeight h_weight hd
  let f (x : GInf E sign) := φ (g₀ * (x, 1))
  let Ψ (g : X) := New.Rows.averagedKernelDatum (S := S) T a χ 𝔪 Q g₀ (ι g.val)
  let K (g : X) (x : GInf E sign) (y : GInf E s') :=
    modKernel S T a χ 𝔪 (Ψ g) Q (g₀ * (x, 1)) (ι g.val * (y, 1))
  obtain ⟨hC_ne, hC_le⟩ := polyMatrixCoeff_ne_zero_and_norm_le sign s' γ ε Q
    (Exchange.paddedMinorProd_ne_zero negativeExponent positiveExponent h_neg_inj h_pos_inj)
  have h_reproduce (h_int : MeasureTheory.Integrable (fun x ↦ f x * C x 1 * holMinorsPi sign v x)) :
      ∫ x, f x * C x 1 * holMinorsPi sign v x =
        (∫ x, ‖holMinorsPi sign u x‖ ^ 2 : ℝ) * (f 1 * C 1 1) := by
    rw [h_holWeight] at hu₂ h_weight
    rw [h_antiWeight] at hu h_weight ⊢
    exact integral_mul_paddedMinorProd_coefficient negativeRows positiveRows negativeExponent
      positiveExponent h_neg h_pos γ ε ho (h_hol g₀) hv hu₂ hu h_weight h_int
  have h_approx (g : X) (x : GInf E sign) (y : GInf E s') :
      ‖K g x y - C x y‖ ≤ (b ^ (20 * D₀))⁻¹ *
        (maxOpNorm x * maxOpNorm y) ^ (6 * D₀) * ‖C 1 1‖ :=
    ThetaLift.Rows.averagedKernelDatum_error_le_of_principal_square 𝔪 π h_modulus h_normPi
      h_alpha h_diff (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2 ^ 25) hb) h_separation h_tail
      S T h_rank h_rank' ha hχ
      (Exchange.eval_smul_paddedMinorProd negativeRows positiveRows negativeExponent positiveExponent)
      hd (h_min g.val g.property) x y
  have h_sum (g : X) :
      ∃ c : Matrix (CarrierIndex m) (n' ⊕ FlatIndex m) 𝔪.ResidueRing × I → ℂ, ∀ h,
        ∑ i, c i * period i (g.val * (h, 1)) =
          ∫ x, f x * K g x (e h) * holMinorsPi sign v x := by
    obtain ⟨c, hc⟩ := ThetaLift.Rows.exists_sum_thetaKernelPeriod_eq_integral_of_pairedDetProd
      (d := d) ho S T 𝔪 h_modulus h_places ha hχ (Ψ g) Q Y hY φ g₀ h_rapid
      (integrable_holMinorsPi (t := t) h_rank ho hv hv_gap)
    refine ⟨c, fun h ↦ ?_⟩
    have h_point : ι (g.val * (h, 1)) = ι g.val * (e h, 1) := by rw [map_mul, h_e]
    change _ = ∫ x, f x * modKernel S T a χ 𝔪 (Ψ g) Q (g₀ * (x, 1))
      (ι g.val * (e h, 1)) * holMinorsPi sign v x
    rw [← h_point]
    exact hc (ι (g.val * (h, 1)))
  obtain ⟨h_ne, h_bound, h_near⟩ := coefficientIntegral_spec_of_kernel_approximation
    (b := b) (t := t) (f := f) h_scale hb ht h_rank ho hu hv hu_gap hv_gap hu_le
    (h_hol g₀).continuous (by simpa only [f, mk_one_one, mul_one] using h_peak.ne_zero)
    (fun x ↦ by simpa only [f, mk_one_one, mul_one] using h_peak.norm_le (g₀ * (x, 1)))
    C (fun y ↦ by dsimp only [C]; fun_prop [polyMatrixCoeff]) hC_ne hC_le e e_one e_norm
    h_reproduce K (fun i g h ↦ period i (g.val * (h, 1)))
    (fun _ _ ↦ by dsimp only [K]; fun_prop [modKernel]) h_approx h_sum
  refine ⟨h_ne, ?_, fun g hg ↦ h_near ⟨g, hg⟩⟩
  simpa only [f, mk_one_one, mul_one] using h_bound

end DiscreteSeries

namespace New.Data

/-!
## Approximation by combinations of the 𝖥_i away from the cusps

Here S is the space of signature (2m, m), W̃ = W_j ⊕ (E^j)⁻ ⊕ E^(3m−j) is `New.Data.paddedSpace`,
W♭ = E^(6m+1), and P = `Exchange.paddedMinorProd` is the fixed polynomial on (S, W̃).
-/

section NaturalFormNear

open NumberField Matrix MvPolynomial Finset Norms.L2Operator Rows Fock WeilData Fintype Prod Sum

variable {P : Parameters} {D : Data P} (j : D.LiftIndex)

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
lemma carrierChar_hasWeight_sub_card :
    (carrierChar D.chiZero D.m D.t D.k D.gap j).HasWeight (fun w : D.Φ ↦ D.m - card (Exchange.DetIndex (fun h : Fin (D.posRank j) ↦ (untwistedDescentPair j).colsPlus w h) D.reducedHalfGap)) 1 := by
  have h_weight (w : D.Φ) :
      (D.m : ℤ) - card (Exchange.DetIndex (fun h : Fin (D.posRank j) ↦ (untwistedDescentPair j).colsPlus w h) D.reducedHalfGap) = (D.m + firstFactorCharExp D.t D.k j : ℕ) - D.liftWeight j w := by
    have h_det := firstFactorChar_weight_eq_neg_card_detIndex j w
    push_cast
    omega
  simpa only [h_weight] using
    (Exchange.carrierChar_hasWeight D.m D.t D.k D.gap j D.chiZero_hasWeight
      (fun τ ↦ by simpa only [Nat.zero_add] using D.liftWeight_add 0 τ j))

variable (D) in
/-- Let `S = signedSpace D.E (1 ⊕ᵥ -1)` be the space of signature `(2 m, m)`, and let
`φ° = carrierForm D.E D.m` be the carrier, the theta lift of the constant function `1` from the
negative definite space of rank `m` to `S`. Assume that `φ°` is automorphic of every level and
rapidly decreasing (`rapidOfLevel`), and holomorphic in the real variable of weight `(0; 3 m)` for
an order `o` with the signs `+1` first. Then `φ°` has a peak `g₁`, and the first minimum of the
lattice of `S` at `g₁`, cut off at `1`, is at least `(5 b √b) ^ (-1 / 2)`, where `b = D.b` is the
large scale of the data. -/
lemma exists_isPeak_carrierForm {o : (CarrierIndex D.m) → ℤ} (ho : IsPosFirstOrder (1 ⊕ᵥ -1) o)
    (h_level : ∀ N : 𝓞 D.E, carrierForm D.E D.m ∈ rapidOfLevel (signedSpace D.E (1 ⊕ᵥ -1)) N)
    (h_hol : IsAdelicHol o (fun _ : D.Φ ↦ 0 ⊕ᵥ 3 * D.m) (carrierForm D.E D.m)) :
    ∃ g₁ : UnitaryGroups.G D.E (1 ⊕ᵥ -1 : (CarrierIndex D.m) → ℤˣ), IsPeak (carrierForm D.E D.m) g₁ ∧
      (√(5 * D.b * √D.b))⁻¹ ≤ ((signedSpace D.E (1 ⊕ᵥ -1)).move g₁).firstMinimum := by
  have h_gap (w : D.Φ) : HasHolGap (1 ⊕ᵥ -1) (0 ⊕ᵥ 3 * D.m : (CarrierIndex D.m) → ℤ) 1 := by
    simp [HasHolGap]
    grind
  have h_wt (w : D.Φ) :
      ∀ i : (CarrierIndex D.m), |((0 ⊕ᵥ 3 * D.m : (CarrierIndex D.m) → ℤ) i : ℝ)| ≤ 5 * D.b := by
    simpa [Real.exp_nonneg] using D.le_of_hasLogBound
  refine exists_isPeak_firstMinimum_ge_of_mem_rapidOfLevel ho h_gap h_wt
    D.le_of_hasLogBound D.le_of_hasLogBound P.star_sqrtNegDInE ?_
    (h_level _) carrierForm_ne_zero h_hol
  -- The level used is `√(-d)`, with `d = P.d` and `K = ℚ(√(-d))`; its norm `√d` is at most `√b`.
  simpa [P.d_prime.pos] using D.le_of_hasLogBound

/-- The space `W̃ = W_j ⊕ (E^j)⁻ ⊕ E^(3 m - j)`. -/
noncomputable abbrev paddedSpace : Space D.E (D.RowIndex ⊕ (PadIndex D.m j)) ((padSigns D.m j (D.signsW j))) :=
  (rowSpace).sum ((stdSpace D.E (Fin j)).neg.sum (stdSpace D.E (Fin (2 * D.m + (D.m - j)))))

/-- Let `S = signedSpace D.E (1 ⊕ᵥ -1)`. Suppose the first minimum of `S` moved by `g₁` is at least
`(5 b √b) ^ (-1 / 2)`. Suppose that of `D.spaceW j` moved by `g` is at least
`(5 b ^ 24) ^ (-1 / 2)`. Then the first minimum of `S` moved by `g₁`, times that of `paddedSpace j`
moved by `G.sum (g, 1)`, is at least `b ^ (-13)`. Here `b = D.b` is the large scale of the data. -/
lemma inv_pow_le_firstMinimum_mul {g₁ : UnitaryGroups.G D.E (1 ⊕ᵥ -1 : (CarrierIndex D.m) → ℤˣ)}
    {g : UnitaryGroups.G D.E (D.signsW j)}
    (h_g₁ : (√(5 * D.b * √D.b))⁻¹ ≤ ((signedSpace D.E (1 ⊕ᵥ -1)).move g₁).firstMinimum)
    (h_g : (√(5 * D.b * D.b ^ 23))⁻¹ ≤ ((rowSpace).move g).firstMinimum) :
    (D.b ^ 13)⁻¹ ≤ ((signedSpace D.E (1 ⊕ᵥ -1)).move g₁).firstMinimum *
      ((paddedSpace j).move (G.sum (g, 1))).firstMinimum := by
  have h_pos : 0 < ((signedSpace D.E (1 ⊕ᵥ -1)).move g₁).firstMinimum := Space.firstMinimum_pos
  have h_pad : 1 ≤ (((stdSpace D.E (Fin j)).neg.sum
      (stdSpace D.E (Fin (2 * D.m + (D.m - j))))).move 1).firstMinimum := by
    rw [← G.sum.map_one]
    exact (le_inf (Space.one_le_firstMinimum fun _ _ ↦ rfl)
      (Space.one_le_firstMinimum fun _ _ ↦ rfl)).trans inf_le_firstMinimum_sum
  have h_min : ((rowSpace).move g).firstMinimum ≤
      ((paddedSpace j).move (G.sum (g, 1))).firstMinimum :=
    (rowSpace).firstMinimum_move_le_sum_of_one_le _ g 1 h_pad
  grw [← h_min, ← h_g, ← h_g₁]
  exact D.le_of_hasLogBound

/-- The coefficient of the padded minor polynomial for the two characters in the carrier integral. -/
noncomputable def carrierPolynomialCoefficient (h : GInf D.E (1 ⊕ᵥ -1 : (CarrierIndex D.m) → ℤˣ))
    (h' : GInf D.E ((padSigns D.m j (D.signsW j)))) : ℂ :=
  polyMatrixCoeff (1 ⊕ᵥ -1) ((padSigns D.m j (D.signsW j))) (fun _ ↦ D.m) (fun w ↦ D.m - card (Exchange.DetIndex (fun h : Fin (D.posRank j) ↦ (untwistedDescentPair j).colsPlus w h) D.reducedHalfGap))
    paddedMinorPolynomial h h'

/-- Integrate the carrier translated by `g₁` against the padded coefficient and the flat minor
weight, restricting the second variable of the coefficient to the real group of `W_j`. -/
noncomputable def carrierCoefficientIntegral
    (g₁ : UnitaryGroups.G D.E (1 ⊕ᵥ -1 : (CarrierIndex D.m) → ℤˣ)) (h : GInf D.E (D.signsW j)) : ℂ :=
  ∫ h', carrierForm D.E D.m (g₁ * (h', 1)) *
    carrierPolynomialCoefficient j h' (G.sum ((h, 1), 1)).1 * holMinorsPi (1 ⊕ᵥ -1) flatWeight h'

/-- The uniform bound is the norm of the carrier at `g₁`, the coefficient at the identity, and
the squared norm integral for the antiholomorphic weight, times `2 * b ^ kernelSeparationExponent D.f D.t`. -/
noncomputable def carrierCoefficientIntegralBound
    (g₁ : UnitaryGroups.G D.E (1 ⊕ᵥ -1 : (CarrierIndex D.m) → ℤˣ)) : ℝ :=
  2 * ‖carrierForm D.E D.m g₁‖ * ‖carrierPolynomialCoefficient j 1 1‖ * D.b ^ kernelSeparationExponent D.f D.t *
    ∫ h, ‖holMinorsPi (1 ⊕ᵥ -1) antiWeight h‖ ^ 2

/-!
## The proof that products span

The good form is called `F`. By the reproducing formula `ThetaLift.Rows.reproducing_formula_modKernel`,
the vanishing pairings give a vanishing integral over the real group.
-/

section Separation

open ComplexConjugate Parameters Submodule DescentPair

/-- The theta kernel at a class on `V°`, linear in the coordinates of the vector whose
polynomial is written in the negative letters of `W_j`. -/
noncomputable def secondFactorThetaKernel (g : UnitaryGroups.G D.E (D.signsW j))
    (c : (Exchange.SecondFactorClasses D.RowIndex D.m D.t D.r D.piM)) :
    (WeylIndexFamily (fun _ ↦ (Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r)) (untwistedDescentPair j).colsMinus → ℂ) →ₗ[ℂ] ℂ :=
  (untwistedDescentPair j).secondFactorKernel (upsilonU1 ^ (D.m / 2 - j : ℤ))
    .inl g c.out

/-- Evaluate the kernel of a second-factor class using the polynomial of the given vector. -/
lemma secondFactorThetaKernel_apply (g : UnitaryGroups.G D.E (D.signsW j)) (c : (Exchange.SecondFactorClasses D.RowIndex D.m D.t D.r D.piM))
    (v : WeylIndexFamily (fun _ ↦ (Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r)) (untwistedDescentPair j).colsMinus → ℂ) :
    secondFactorThetaKernel j g c v =
      modKernelStdSpace (rowSpace) (untwistedDescentPair j).charW (upsilonU1 ^ (D.m / 2 - j : ℤ))
        (untwistedSquareModulus) (Pi.single (inclMatrix (untwistedSquareModulus).ResidueRing .inl) 1)
        (letterPoly (D.signsW j) (untwistedDescentPair j).numbering (-1)
          (untwistedDescentPair j).colsMinus v) g c.out :=
  rfl

variable {j}

end Separation

/-! ## Standard data -/

/-- At a carrier peak `g₁` whose lattice has the indicated first minimum, the coefficient
integral is nonzero at the identity and bounded on the real group. At each `g` with
first minimum at least `(5 b ^ 24) ^ (-1 / 2)`, a combination of the carrier periods approximates
the same integral on the right translates of `g`. -/
theorem carrierCoefficientIntegral_spec (bases : (Exchange.ShortRowBases D.m D.piM)) {o : (CarrierIndex D.m) → ℤ}
    (ho : IsPosFirstOrder (1 ⊕ᵥ -1) o)
    (φ_level : ∀ N : 𝓞 D.E, carrierForm D.E D.m ∈ rapidOfLevel (signedSpace D.E (1 ⊕ᵥ -1)) N)
    (φ_hol : IsAdelicHol o (fun _ : D.Φ ↦ 0 ⊕ᵥ 3 * D.m) (carrierForm D.E D.m))
    {g₁ : UnitaryGroups.G D.E (1 ⊕ᵥ -1 : (CarrierIndex D.m) → ℤˣ)} (g₁_peak : IsPeak (carrierForm D.E D.m) g₁)
    (g₁_min : (√(5 * D.b * √D.b))⁻¹ ≤ ((signedSpace D.E (1 ⊕ᵥ -1)).move g₁).firstMinimum) :
    carrierCoefficientIntegral j g₁ 1 ≠ 0 ∧
    (∀ h : GInf D.E (D.signsW j), ‖carrierCoefficientIntegral j g₁ h‖ ≤ carrierCoefficientIntegralBound j g₁) ∧
    ∀ g : UnitaryGroups.G D.E (D.signsW j), (√(5 * D.b * D.b ^ 23))⁻¹ ≤ ((rowSpace).move g).firstMinimum →
      ∃ c : (Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (untwistedSquareModulus)) → ℂ, ∀ h : GInf D.E (D.signsW j),
        ‖∑ i : (Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (untwistedSquareModulus)), c i * traceDatumCarrierPeriod (bases := bases) j i (g * (h, 1)) -
          carrierCoefficientIntegral j g₁ h‖ ≤
          2 * (D.b ^ (19 * kernelSeparationExponent D.f D.t))⁻¹ * ‖carrierCoefficientIntegral j g₁ 1‖ * maxOpNorm h ^ (6 * kernelSeparationExponent D.f D.t) := by
  let S := signedSpace D.E (1 ⊕ᵥ -1 : CarrierIndex D.m → ℤˣ)
  let ι : UnitaryGroups.G D.E (D.signsW j) →*
      UnitaryGroups.G D.E (padSigns D.m j (D.signsW j)) :=
    G.sum.comp (MonoidHom.inl _ _)
  let e (h : GInf D.E (D.signsW j)) : GInf D.E (padSigns D.m j (D.signsW j)) :=
    (G.sum ((h, 1), 1)).1
  let X : Set (UnitaryGroups.G D.E (D.signsW j)) :=
    {g | (√(5 * D.b * D.b ^ 23))⁻¹ ≤ ((rowSpace).move g).firstMinimum}
  have h_rank_budget : card D.RowIndex + 3 * D.m ≤ D.t := by
    rw [D.card_rowIndex]
    grind
  obtain ⟨h_rank, h_rank'⟩ := Exchange.card_carrier_and_padded_le j.property.2 h_rank_budget
  have h_gap : holomorphicKernelGap D.f D.t + D.t ≤ D.halfGap := by
    rw [holomorphicKernelGap, kernelSeparationExponent_eq]
    exact D.nat_le_of_hasLogBound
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
  let κ (w : D.Φ) : ℕ :=
    card (Exchange.DetIndex
      (fun h : Fin (D.posRank j) ↦ (untwistedDescentPair j).colsPlus w h) D.reducedHalfGap) +
      card (FirstFactorIndex D.RowIndex D.m j) + D.m
  have h_κ_le (w : D.Φ) : (2 * κ w : ℕ) ≤ 5 * D.b := by
    have h_weight : κ w ≤ D.liftWeight j w := by
      refine Exchange.card_detIndex_add_firstFactorIndex_add_le_liftWeightAt D.RowIndex
        (weight := D.weight w) D.k_pos j.property.1 j.2.2 D.k_even D.k_add_t_add_one_le_halfGap ?_
      rw [D.card_rowIndex, D.t_eq_five_mul_r]
      have := D.hundred_mul_m_le_k
      have := D.k_le_r
      have := D.k_pos
      omega
    grw [h_weight]
    grind [liftWeight_le_two_mul_b]
  have u₃_le (w : D.Φ) (i : CarrierIndex D.m) : |(antiWeight w i : ℝ)| ≤ 5 * D.b :=
    ((h_weights w).2.2.2.2 i).trans (h_κ_le w)
  obtain ⟨⟨h_neg_inj, h_pos_inj⟩, h_neg_rows, h_pos_rows⟩ := paddedRowsSpec
  have h_flat : flatWeight =
      fun _ ↦ (-D.reducedHalfGap ⊕ᵥ card (FlatIndex D.m) : CarrierIndex D.m → ℤ) := by
    ext w (_ | _) <;> simp [carrierBlockWeight]
  have h_dom₂ (w : D.Φ) : IsKDominant (1 ⊕ᵥ -1) o (holWeight w) := by
    simp [carrierBlockWeight, IsKDominant]
  have h_weight : antiWeight =
      (fun _ ↦ (0 ⊕ᵥ 3 * D.m : (CarrierIndex D.m) → ℤ)) + flatWeight +
        holWeight := by
    ext w (_ | _) <;> simp [carrierBlockWeight, -card_sum]
    grind [Exchange.card_firstFactorIndex (R := D.RowIndex) j.2.2, D.card_rowIndex]
  have h_neg_before : Exchange.negCount (D.signsW j) = D.m - j :=
    DiscreteSeries.negCount_signsWAt_of_rank_add_one D.basisNumber D.r_add_one j.2.1 j.2.2
  have h_neg : Exchange.negCount ((padSigns D.m j (D.signsW j))) = D.m := by
    simp [padSigns_eq_sum, h_neg_before, j.2.2]
  let ν (w : D.Φ) : ℕ := ∑ k : Fin (D.posRank j), (untwistedDescentPair j).colsPlus w k
  -- Entry by entry, `holWeight` is the weight `(-ν; rank W̃ - m) + μ₁⁺` and
  -- `antiWeight` is the weight `(0; κ + m)`.
  have holomorphicWeight_eq : holWeight = fun (w : D.Φ) (i : (CarrierIndex D.m)) ↦
      if (1 ⊕ᵥ -1 : _ → ℤˣ) i = 1 then (-ν w + (D.m - (D.m - card (Exchange.DetIndex (fun h : Fin (D.posRank j) ↦ (untwistedDescentPair j).colsPlus w h) D.reducedHalfGap))) : ℤ)
      else (card (D.RowIndex ⊕ (PadIndex D.m j)) - D.m : ℕ) + (D.m - (D.m - card (Exchange.DetIndex (fun h : Fin (D.posRank j) ↦ (untwistedDescentPair j).colsPlus w h) D.reducedHalfGap))) := by
    ext w (_ | _)
    · simp [ν, carrierBlockWeight]
    · simp [carrierBlockWeight, ↓card_rowIndex]
      grind
  have antiholomorphicWeight_eq : antiWeight = fun (w : D.Φ) (i : (CarrierIndex D.m)) ↦
      if (1 ⊕ᵥ -1 : _ → ℤˣ) i = 1 then (0 : ℤ) else κ w + D.m := by
    ext w (_ | _)
    · simp [carrierBlockWeight]
    · simp [κ, carrierBlockWeight]
      ring
  have h_degree : ((paddedTotalDegree : ℕ) : ℝ) ≤ D.b * √D.b := by
    have h_scale : (card D.Φ : ℝ) * (2 * (D.m : ℝ) * (5 * D.b)) ≤ D.b * √D.b := by
      simpa using D.le_of_hasLogBound
    exact (Exchange.sum_paddedMinorDegreeAt_le (m := D.m) (extra := D.reducedHalfGap)
      (fun w (h : Fin (D.posRank j)) ↦ (untwistedDescentPair j).colsPlus w h)
      (card (FirstFactorIndex D.RowIndex D.m j)) h_κ_le).trans h_scale
  have h_result := DiscreteSeries.coefficientIntegral_spec_of_paddedMinorProd
    (d := D.reducedHalfGap) (m := D.m) (t := D.t) (b := D.b)
    (u := antiWeight) (u₂ := holWeight) ho S (paddedSpace j)
    untwistedSquareModulus D.piM (D.ideal_untwistedModulus_eq_span (c := 2))
    ((D.levelPlaces ClassField.TameChar.one).nonempty_levelModulus_places 2 false)
    D.piM_mul_star P.q₁_mul_alpha_mem P.conductor_mem_differentIdeal
    D.le_of_hasLogBound D.nat_le_of_hasLogBound D.le_of_hasLogBound
    (fun τ ↦ by simpa [P.phi_weilData_j] using D.le_of_hasLogBound)
    (by rw [kernelSeparationExponent_eq]; exact D.le_of_hasLogBound)
    h_rank h_rank' (hasWeight_upsilonU1_pow D.m) (carrierChar_hasWeight_sub_card j)
    _ _ κ (fun τ (k : Fin (D.posRank j)) ↦ (untwistedDescentPair j).colsPlus τ k)
    h_neg_rows (fun k ↦ h_pos_rows k) h_neg_inj (fun k ↦ h_pos_inj k)
    (UnitaryGroups.Space.classBasisRows bases) (fun c ↦ by simp [UnitaryGroups.Space.classBasisRows])
    (carrierForm D.E D.m) g₁ (φ_level (D.piM ^ 2)) g₁_peak φ_hol
    ι e (by simp [e, mk_one_one])
    (maxOpNorm_blockSumOne_le (-1 ⊕ᵥ 1 : PadIndex D.m j → ℤˣ))
    (fun h ↦ by
      refine Prod.ext ?_ ?_
      · rfl
      · exact (U.sum Matrix.fromBlocks_one).map_one) X
    (fun g hg ↦ inv_pow_le_firstMinimum_mul j g₁_min hg)
    (h_flat ▸ u₁_dom) h_dom₂ (fun w ↦ (h_weights w).2.2.1)
    (h_flat ▸ u₁_gap) (fun w ↦ (h_weights w).2.2.2.1) u₃_le
    (by rw [h_neg]; exact holomorphicWeight_eq)
    (by rw [h_neg]; exact antiholomorphicWeight_eq)
    (h_flat ▸ h_weight)
    (by simpa only [paddedMinorDegreeAt, Fintype.card_fin, κ] using h_degree)
  obtain ⟨h_ne, h_bound, h_near⟩ := h_result
  refine ⟨?_, ?_, fun g hg ↦ ?_⟩
  · simpa only [← h_flat, carrierCoefficientIntegral, carrierPolynomialCoefficient, e] using h_ne
  · intro h
    simpa only [← h_flat, carrierCoefficientIntegral, carrierPolynomialCoefficient,
      carrierCoefficientIntegralBound, e] using h_bound h
  · obtain ⟨c, hc⟩ := h_near g (show g ∈ X from hg)
    refine ⟨c, fun h ↦ ?_⟩
    have h_pointwise (x : GInf D.E (D.signsW j)) :
        (∫ y, carrierForm D.E D.m (g₁ * (y, 1)) *
          polyMatrixCoeff (1 ⊕ᵥ -1) (padSigns D.m j (D.signsW j)) (fun _ ↦ D.m)
            (fun τ ↦ D.m - detColumns τ)
            paddedMinorPolynomial y (e x) *
          holMinorsPi (1 ⊕ᵥ -1)
            (fun _ ↦ (-D.reducedHalfGap ⊕ᵥ card (FlatIndex D.m) : CarrierIndex D.m → ℤ)) y) =
        carrierCoefficientIntegral j g₁ x := by
      rw [← h_flat]
      rfl
    rw [← h_pointwise h, ← h_pointwise 1]
    exact hc h

end NaturalFormNear

section

open ComplexConjugate Parameters Rows Submodule WeilData Finset Fintype Fock DescentPair

variable {P : Parameters} {D : Data P} {j : D.LiftIndex}

local notation "rowSpace" => signedSpace D.E (D.signsW j)

local notation "untwistedSquareModulus" =>
  AutomorphicForm.LevelPlaces.levelModulus (D.levelPlaces ClassField.TameChar.one) 2 false

/-- Products span. If `∫ F(g) F_i(g) kernelClassPairing (secondFactorThetaKernel j) ζ g dg = 0` for every choice `i` and
form `ζ` on `V°`, then `F = 0`.
Here `F` is a good form on `W_j = D.spaceW j`, of principal level at the chosen places and in
the image of the idempotent `e₀`. The functions `F_i = traceDatumCarrierPeriod j i` are integrals
of `carrierForm` against theta kernels, one for each of the finitely many
choices `i` of kernel data; the integral is over the adelic group modulo its rational points
(`quotMeasure`); and `kernelClassPairing (secondFactorThetaKernel j) ζ g` is the pairing of the theta kernel `θ°(g, ·)` of
`(W_j, V°)` with a form `ζ` on `V°`. Such a form assigns to each class at level `ϖ²` a vector of the
Weyl module, in the basis `WeylIndexFamily` indexed by the infinite places `D.Φ`, of the diagrams
whose column counts `colsMinus` belong to the data `untwistedDescentPair j` of the `j`-th lift.
Formerly `eq_zero_of_integral_choiceFn_thetaKernelPairing`. -/
theorem eq_zero_of_integral_traceDatumCarrierPeriod_thetaKernelPairing (bases : (Exchange.ShortRowBases D.m D.piM)) (F : D.GoodForm (rowSpace))
    (h_orth : ∀ (i : (Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (untwistedSquareModulus))) (ζ : (Exchange.SecondFactorClasses D.RowIndex D.m D.t D.r D.piM) →
        WeylIndexFamily (fun _ : D.Φ ↦ (Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r)) (untwistedDescentPair j).colsMinus → ℂ),
      ∫ g : UnitaryGroups.G D.E (D.signsW j), (F : UnitaryGroups.G D.E (D.signsW j) → ℂ) g * traceDatumCarrierPeriod (bases := bases) j i g *
        kernelClassPairing (secondFactorThetaKernel j) ζ g ∂(rowSpace).quotMeasure = 0) :
    F = 0 := by
  -- Suppose `F ≠ 0`. The peaks of `conj F` lie away from the cusp, where a combination of the
  -- `F_i` is close to a fixed `F₀`. Then `norm_apply_one_le_of_forall_isPeak` makes `F₀ 1` too
  -- small.
  have h_rank : card D.RowIndex ≤ D.t := by grind [D.card_rowIndex, D.t_eq_five_mul_r]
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
  obtain ⟨g₁, g₁_peak, g₁_min⟩ := exists_isPeak_carrierForm D ho φ_level φ_hol
  let F₀ := carrierCoefficientIntegral j g₁
  obtain ⟨F₀_ne, F₀_le, near⟩ :=
    carrierCoefficientIntegral_spec j bases ho φ_level φ_hol g₁_peak g₁_min
  suffices h_zero : (F : UnitaryGroups.G D.E (D.signsW j) → ℂ) = 0 from
    Subtype.ext (Subtype.ext (Subtype.ext h_zero))
  -- `conj F` has level `M √(-d)`, so its peaks are not deep in a cusp.
  have F_level : star (F : UnitaryGroups.G D.E (D.signsW j) → ℂ) ∈
      rapidOfLevel (rowSpace) (D.M * sqrtNegDInE P D.towerExp) :=
    star_mem_rapidOfLevel
      (goodForm_mem_rapidOfLevel F (.mul_right ⟨_, D.piM_mul_star.symm⟩ _))
  have F_hol : IsAdelicHol (orderW j) (conjHolomorphicWeight j)
      (star (F : UnitaryGroups.G D.E (D.signsW j) → ℂ)) := by
    let O := D.descentPair ClassField.TameChar.one j
    let : Module.Finite ℂ (O.PrincipalFormW D.paramW) :=
      (inferInstance : Module.Finite ℂ (D.PrincipalForm (rowSpace)))
    exact (D.fitsParams_descentPair .one j).isAdelicHol_star_principalForm 1
      (Fintype.two_mul_card_lt_card_sum_fin (ι := D.RowIndex) (t := D.t) (by
        rw [D.card_rowIndex]
        have h := D.r_add_six_le_t
        omega))
      (.inr ((D.levelPlaces ClassField.TameChar.one).nonempty_levelModulus_places 1 true))
      F.val
  have fit := D.fitsParams_descentPair .one j
  have h_rank_kernel : 2 * card D.RowIndex <
      card (Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r) := by
    rw [D.card_rowIndex, card_sum, D.card_rowIndex, Fintype.card_fin, D.t_eq_five_mul_r]
    grind [(D.nat_lt_of_hasLogBound : 100 * D.m + 9 < D.k), D.r_add_one]
  exact DiscreteSeries.eq_zero_of_orthogonal_staircase_class_pairing
    (rowSpace) (b := D.b) (t := D.t) (A' := D.b ^ 23)
    D.le_of_hasLogBound D.le_of_hasLogBound D.nat_le_of_hasLogBound h_rank
    isPosFirstOrder_orderW (paramW_lt_of_orderW_lt 1)
    (fit.paramsCorrespond 1).hasGap_left.injective (fit.numbering_eq 1)
    (isKDominant_conjHolomorphicWeight j) (hasHolGap_conjHolomorphicWeight j)
    (abs_conjHolomorphicWeight_le j) D.le_of_hasLogBound (by simp [star_sqrtNegDInE])
    (by simpa [NeZero.pos] using D.le_of_hasLogBound) fit.colsMinus_eq_zero
    untwistedSquareModulus (D.ideal_untwistedModulus_eq_span (c := 2))
    ((D.levelPlaces ClassField.TameChar.one).nonempty_levelModulus_places 2 false)
    (hasWeight_upsilonU1_pow (Exchange.negCount (D.signsW j)))
    (hasWeight_upsilonU1_zpow (D.m / 2 - j)) h_rank_kernel .inl
    F.1.1.1 (traceDatumCarrierPeriod (bases := bases) j) F_level F_hol
    (mul_traceDatumCarrierPeriod_mem_rapidOfLevel (bases := bases) F) F₀_ne F₀_le
    (isKDominant_kernelWeight j) (hasHolGap_kernelWeight j)
    (isAdelicHol_traceDatumCarrierPeriod (bases := bases)) h_orth near

end

open NumberField Matrix MvPolynomial Finset Norms.L2Operator Rows Fock WeilData Fintype Prod Sum

variable {P : Parameters} {D : Data P}

local notation "untwistedSquareModulus" =>
  AutomorphicForm.LevelPlaces.levelModulus (D.levelPlaces ClassField.TameChar.one) 2 false

/-- Sparse sums. The data `D` give the CM field `E` with its `f` infinite places `D.Φ`, a large real
scale `b = D.b`, the numbers `t = D.t` and `n_* = kernelSeparationExponent D.f D.t = 2 f t ^ 3`, and the modulus
`untwistedModulus 2 = ϖ²`. Let `V`, `V'` be hermitian spaces of ranks at most `t`, let the
characters `χ`, `χ'` of `U(1)` have weights `γ`, `e` at the infinite places and residue characters
`ψ`, `ψ'`, and let the polynomial `Q` be homogeneous of degree `d ≤ b ^ (3 / 2)`. Write `λ₁(g)` for
the first minimum, cut off at `1`, of the lattice of `V` moved by the adelic point `g`, `|h|` for
the operator norm `maxOpNorm h`, and `c_Q = polyMatrixCoeff s s' γ e Q` for the matrix coefficient
of the real Weil representation at the Fock vector of `Q`. If `λ₁(g) λ₁(g') ≥ b ^ (-13)`, set
`Ψ = averagedKernelDatum (S := V) V' χ χ' (D.untwistedModulus 2) Q g g'` on matrices modulo `ϖ²`.
The theta kernel `modKernel` with data `Ψ`, `Q` at
`(g h, g' h')` differs from `c_Q(h, h')` by at most
`b ^ (-20 n_*) (|h| |h'|) ^ (6 n_*) |c_Q(1, 1)|`, for all real points `h`, `h'`. -/
theorem averagedKernelDatum_error_le {n n' : Type} [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n'] [Nonempty n] [Nonempty n'] {s : n → ℤˣ} {s' : n' → ℤˣ}
    (V : Space D.E n s) (V' : Space D.E n' s') (h_rank : card n ≤ D.t) (h_rank' : card n' ≤ D.t)
    {χ χ' : AutChar D.E} {γ e : D.Φ → ℤ} {ψ ψ' : (w : FinPlace D.E) → MulChar (ResField w) ℂ}
    (hχ : χ.HasWeight γ ψ) (hχ' : χ'.HasWeight e ψ') {Q : MvPolynomial (D.Φ × n' × n) ℂ} {d : ℕ}
    (hQ : ∀ (r : ℝ) (y : D.Φ × n' × n → ℂ), Q.eval (r • y) = r ^ d * Q.eval y)
    (hd : d ≤ D.b * √D.b) {g : UnitaryGroups.G D.E s} {g' : UnitaryGroups.G D.E s'}
    (h_min : (D.b ^ 13)⁻¹ ≤ (V.move g).firstMinimum * (V'.move g').firstMinimum) :
    let Ψ := averagedKernelDatum (S := V) V' χ χ' (untwistedSquareModulus) Q g g'
    ∀ (h : GInf D.E s) (h' : GInf D.E s'),
      ‖modKernel V V' χ χ' (untwistedSquareModulus) Ψ Q (g * (h, 1)) (g' * (h', 1)) -
          polyMatrixCoeff s s' γ e Q h h'‖ ≤
        (D.b ^ (20 * kernelSeparationExponent D.f D.t))⁻¹ * (maxOpNorm h * maxOpNorm h') ^ (6 * kernelSeparationExponent D.f D.t) *
          ‖polyMatrixCoeff s s' γ e Q 1 1‖ := by
  refine ThetaLift.Rows.averagedKernelDatum_error_le_of_principal_square
    untwistedSquareModulus D.piM (D.ideal_untwistedModulus_eq_span (c := 2)) D.piM_mul_star
    P.q₁_mul_alpha_mem P.conductor_mem_differentIdeal (by positivity) ?_ ?_
    V V' h_rank h_rank' hχ hχ' hQ hd h_min
  · intro w
    simpa [P.phi_weilData_j] using D.le_of_hasLogBound
  · rw [kernelSeparationExponent_eq]
    exact D.le_of_hasLogBound

end New.Data
