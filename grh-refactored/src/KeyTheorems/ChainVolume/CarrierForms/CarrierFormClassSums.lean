module

public import AutomorphicTheory.ThetaLift.SiegelWeil.RallisInner.Reproduction
public import AutomorphicTheory.ThetaLift.SingleLifts.DescentPairOfData
public import KeyTheorems.Exchange.DefiniteSpace.CarrierClassSumIntegrals
public import KeyTheorems.Exchange.DefiniteSpace.CarrierHeckeIndices
public import KeyTheorems.ChainVolume.CarrierForms.ExchangePairBounds
public import KeyTheorems.Exchange.DefiniteSpace.DeterminantKernels
public import KeyTheorems.Exchange.DefiniteClassSums
public import KeyTheorems.Exchange.DefiniteSpace.ClassSumConjugation
public import KeyTheorems.ChainVolume.CarrierForms.DeterminantKernelEquivariance
public import KeyTheorems.ChainVolume.ComparisonGeometry.ComparisonData
public import NumberTheory.ClassField.NumberTheory.Twists.CriticalPairs
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import Representations.DiscreteSeries.HarishChandra.SignedBasisNumber
public import Representations.UnitaryGroups.Adelic.Reduction.LatticeTransference

/-!
# Class sums for the carrier form

The first two exchanges express the carrier form by a definite class sum.
This gives its rapid decrease and holomorphicity.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups ThetaLift Weil

@[expose] public section

open ChainVolume

open Rows ThetaLift.Rows

open Exchange

noncomputable section

namespace ThetaLift.Rows
open ThetaLift.Rows Rows
open AutomorphicForm.Rows MatrixAlgebra.Rows SchurModule.Rows ThetaLift.Rows UnitaryGroups.Rows Weil.Rows

/-!
## Equal-rank theta class sums and the twisted carrier identity

The first two exchanges, for characters that are tame for a modulus 𝔪 (`Weil.Exchange.IsTameFor`).
Here m is positive. The two exchange lemmas also assume that m is even; the lemma on conjugating a
constant class sum does not.

Notation: θ_{a,b}[Ψ,P] is the theta kernel with characters a, b, a function Ψ on matrices mod 𝔪 and
a polynomial P. I_m is the standard definite space, `AutomorphicForm.stdClassSum` is the class sum on it, and
`stdLevel` is the integral level. υ is the splitting character restricted to U(1).
-/

section Carrier

open Matrix MeasureTheory WeilData Exchange Space Pi
open NumberField (InfinitePlace)

variable (E : Type) [Field E] [CMType E] [WeilData E]

/-- For `m = 2e > 0`, the first exchange coefficient `γ₁` is the reciprocal of the determinant
class sum at the identity. The second exchange provides `γ₂`, and their squared norms multiply to a
common constant divided by the two products of L-values. Their `carrierClassSumFactor` times the
class sum of the theta kernel on the standard definite space of rank `3m` is the carrier form on
the space of signature `(2m, m)`. -/
private lemma exists_carrierSecondExchangeFactor {m : ℕ} [NeZero m] (hm_even : Even m) :
    ∃ C : ℝ, ∀ {𝔪 : Modulus E} {c : AutChar E} {χ : MulChar 𝔪.ResidueRing ℂ},
      IsTameFor 𝔪 c 0 χ →
      let γ₁ := stdDetClassSumReciprocal E (m := m) 0 c⁻¹ χ⁻¹
      ∃ γ₂ : ℂ,
        -- (a) the size of the constant
        ‖γ₂‖ ^ 2 * ‖γ₁‖ ^ 2 = C / (lValueProd 𝔪.places (c⁻¹ * upsilonU1 ^ m) m *
          lValueProd 𝔪.places (c * upsilonU1 ^ (m / 2)) (m / 2)) ∧
        -- (b) the carrier as a class sum
        ∀ x : G E (1 ⊕ᵥ -1), carrierClassSumFactor m χ γ₁ γ₂ *
          stdClassSum (stdLevel E (Fin (2 * m) ⊕ Fin m))
          (fun h : Gf E (Fin (2 * m) ⊕ Fin m) ↦ carrierCoeff m c h *
            modKernelStdSpace (signedSpace E (1 ⊕ᵥ -1)) (upsilonU1 ^ m) c 𝔪
              (fun y : Matrix (Fin (2 * m) ⊕ Fin m) (Fin (2 * m) ⊕ Fin m) 𝔪.ResidueRing ↦ χ y.det)
              1 x h) = carrierForm E m x := by
  -- Two exchanges are chained by `mul_stdClassSum_eq_integral_mul_modKernel`. The first is
  -- `exists_pos_stdDetClassSumReciprocal_spec` for `c⁻¹`, conjugated so that it lives on
  -- `I_m⁻`; the second is `exists_classSum_eq_thetaIntegral_up_to_scale` with `W = I_m ⊕ S`,
  -- `V' = I_m⁻` and `V = I_{3m}`. The kernel on `W` then splits into the summand of `carrierCoeff`
  -- and the kernel on `S`. Below, `J` is `I_m` and `H` is `S`.
  let J : Space E (Fin m) 1 := stdSpace E (Fin m)
  let H := signedSpace E (1 ⊕ᵥ -1 : Fin (2 * m) ⊕ Fin m → ℤˣ)
  obtain ⟨C₁, -, h_full⟩ := exists_pos_stdDetClassSumReciprocal_spec (m := m) E hm_even 0
  obtain ⟨K₂, -, κ₂, h_match⟩ :=
    exists_classSum_eq_thetaIntegral_up_to_scale (J.sum H) (.emptySum Empty _) J.neg 1
      (.trans (.emptySum ..) (.sumComm ..))
      (.sumAssoc ..)
      (by
        funext i
        rcases i with i | i | i <;> rfl)
      (gap := m)
      (by
        simp only [Fintype.card_fin, Fintype.card_sum]
        omega)
      (by
        simp only [Fintype.card_sum, Fintype.card_fin]
        have hm : 0 < m := NeZero.pos m
        omega) fun _ : InfinitePlace E ↦ Empty
  let n := stdClassSumNegPhase E m
  obtain ⟨-, h_conj⟩ := stdClassSumNegPhase_spec E (m := m)
  let C₂ := ‖κ₂‖ ^ 2 / K₂
  refine ⟨C₁ * C₂, fun {𝔪 c χ} h_tame ↦ ?_⟩
  let γ₁ := stdDetClassSumReciprocal E (m := m) 0 c⁻¹ χ⁻¹
  obtain ⟨h_norm₁, h_sum₁⟩ := h_full h_tame.inv
  obtain ⟨ζ₂, -, hζ₂_norm, h_sum₂⟩ := h_match (α := c * upsilonU1 ^ m) (χ := χ)
    (by simpa using h_tame.mul (hasWeight_upsilonU1_pow m))
  set γ₂ : ℂ := κ₂ / ζ₂ with hγ₂
  have h_norm₂ : ‖γ₂‖ ^ 2 = C₂ /
      lValueProd 𝔪.places ((c * upsilonU1 ^ m)⁻¹ * upsilonU1 ^ (Fintype.card (Fin m) + m)) m := by
    simp only [hγ₂, C₂, norm_div, div_pow, hζ₂_norm, div_div]
  refine ⟨γ₂, ?_, fun x ↦ ?_⟩
  · rw [inv_inv] at h_norm₁
    -- the character of the second exchange is `(c υ ^ m)⁻¹ υ ^ (2m) = c⁻¹ υ ^ m`
    rw [Fintype.card_fin, pow_add, mul_inv, mul_assoc, inv_mul_cancel_left] at h_norm₂
    simp only [h_norm₁, h_norm₂, div_mul_div_comm, mul_comm C₂ C₁]
  -- The conjugate of the first exchange: the class sum on `I_m` of kernels of `(I_m⁻, I_m)` is
  -- constant on `U(I_m⁻)`.
  have h_neg := h_conj 𝔪 c χ γ₁ (by simpa using h_sum₁)
  -- The kernel on `I_m ⊕ H` is a product of two kernels.
  have h_seesaw (b : AutChar E) (g : G E (1 : Fin m → ℤˣ)) (h : G E 1) :
      modKernel (J.sum H) (stdSpace E _) (c * b) 1 𝔪 (χ ·.toCols₂.det) 1 (.sum (g, x)) h =
        modKernel J (stdSpace E _) c 1 𝔪 1 1 g h *
          modKernel H (stdSpace E (Fin (2 * m) ⊕ Fin m)) b 1 𝔪 (χ ·.det) 1 x h := by
    simpa using modKernel_sum_left J (stdSpace E _) c 1 𝔪 H b 1 (χ ·.det) 1 1 g x h
  -- The second exchange, with the datum `Ψ' = 1`, is summed over the classes of `I_m` by `h_neg`:
  -- a multiple of a double class sum of kernels of `(W, I_{3m})` is the integral of the kernel of
  -- `(I_m⁻, H)` with datum 1.
  have h_move := mul_stdClassSum_eq_integral_mul_modKernel J.neg H (β' := 1) h_tame.1
    (P := ∏ τ, variableMinor τ Sum.inr id ^ (2 * m)) (g := x) h_neg
    (Ψ' := 1) (fun _ _ ↦ rfl) fun Φ Ψ h_matched h ↦ by
      simpa [det_apply, two_mul, ← tsub_tsub, variableMinor, stackedDetProd, signedBlockDeterminantPoly,
        pairedDetProd] using! h_sum₂ 0 h_matched 1 (.sum ((1, h), x))
  simp_rw [mul_classSum, classSum_comm (G := Gf E (Fin m))] at h_move
  -- Split the kernel on `W`; the result is the claim times `c (det x)` on both sides.
  have h_split :
      stdClassSum (stdLevel E (Fin (2 * m) ⊕ Fin m)) (fun h ↦
        stdClassSum (stdLevel E (Fin m)) fun g ↦ γ₂ * star γ₁ * (n * (χ 𝔪.normNegOne ^ m)⁻¹ *
          (modKernelStdSpace J c 1 𝔪 1 1 (1, g) h *
            modKernelStdSpace H (upsilonU1 ^ m) 1 𝔪 (χ ·.det) 1 x h))) =
        ∫ y : G E (-1), modKernel J.neg H (c * upsilonU1 ^ m) 1 𝔪 1
          (∏ τ, variableMinor τ Sum.inr id ^ (2 * m)) y x ∂J.neg.quotMeasure := by
    simpa [h_seesaw] using h_move
  simpa [carrierClassSumFactor, n, modKernel, mul_left_comm _ _⁻¹, mul_assoc, ← mul_classSum, field,
    carrierCoeff, pairTheta, pairWeil, modDatum, Modulus.liftFn_one, Modulus.isConjDisjoint_places,
    schrodingerOp_boxIndicator, carrierForm, lift, integral_const_mul,
    mul_comm (χ 𝔪.normNegOne ^ m) ζ₂] using h_split

end Carrier

open Matrix Exchange Space WeilData in
/-- The carrier class-sum coefficients for a family of tame characters share one norm constant. -/
private lemma _root_.ThetaLift.Rows.exists_carrierClassSumFactor
    {E Θ : Type} [Field E] [CMType E] [WeilData E] {m : ℕ} [NeZero m]
    (hm : Even m) (M : Θ → Modulus E) (a : Θ → AutChar E)
    (χ : ∀ θ, MulChar (M θ).ResidueRing ℂ)
    (h_tame : ∀ θ, IsTameFor (M θ) (a θ) 0 (χ θ)) :
    ∃ C : ℝ, ∃ c : Θ → ℂ, ∀ θ,
      ‖c θ‖ ^ 2 = C / (lValueProd (M θ).places ((a θ)⁻¹ * upsilonU1 ^ m) m *
        lValueProd (M θ).places (a θ * upsilonU1 ^ (m / 2)) (m / 2)) ∧
      ∀ x : G E (1 ⊕ᵥ -1), c θ *
        stdClassSum (stdLevel E (Fin (2 * m) ⊕ Fin m))
          (fun h : Gf E (Fin (2 * m) ⊕ Fin m) ↦ carrierCoeff m (a θ) h *
            modKernelStdSpace (signedSpace E (1 ⊕ᵥ -1)) (upsilonU1 ^ m) (a θ) (M θ)
              (fun y : Matrix (Fin (2 * m) ⊕ Fin m) (Fin (2 * m) ⊕ Fin m) (M θ).ResidueRing ↦ (χ θ) y.det)
              1 x h) = carrierForm E m x := by
  obtain ⟨C, h⟩ := ThetaLift.Rows.exists_carrierSecondExchangeFactor E hm
  choose γ₂ h_norm h_carrier using fun θ ↦ h (h_tame θ)
  let γ₁ (θ : Θ) := stdDetClassSumReciprocal E (m := m) 0 (a θ)⁻¹ (χ θ)⁻¹
  refine ⟨C, fun θ ↦ carrierClassSumFactor m (χ θ) (γ₁ θ) (γ₂ θ), fun θ ↦ ?_⟩
  exact ⟨(norm_carrierClassSumFactor_sq m (χ θ) (γ₁ θ) (γ₂ θ)).trans (h_norm θ), h_carrier θ⟩

/-! ## The carrier as a nonzero holomorphic rapidly decreasing form -/

section CarrierProperties

open Exchange Matrix Function MeasureTheory SiegelWeil Finset Sum Heisenberg.IsVacuum Space
open NumberField (InfinitePlace RingOfIntegers)

variable {E : Type} [Field.{0} E] [CMType E] [WeilData E]

/-- Let `E` be a CM field and `m` a nonzero even natural number, and let `E` have a character `c` of
`U(1)(𝔸)` of weight 0 that is tame for some `(𝔪, χ)`: its tame part is non-trivial exactly at the
places of `𝔪 ≠ 1` and induces `χ`. The carrier `carrierForm E m` is the theta lift of the constant 1
from `U(0, m)` to `U(S)`, with `S = signedSpace E (1 ⊕ᵥ -1)` of signature `(2m, m)`. (a) For every
integer `N` of `E` the carrier lies in `rapidOfLevel S N`: it is continuous, invariant under the
rational points of `U(S)` on the left and under the principal congruence subgroup `K(N)` on the
right, and rapidly decreasing. (b) There is an order `o`, an injective integer numbering of the
basis of `S` with the positive vectors before the negative ones (`IsPosFirstOrder`), for which the
carrier is holomorphic (`IsAdelicHol`): each left translate, restricted to the real group, extends
analytically to the products `h b` with `b` invertible and `o`-triangular. -/
lemma carrierForm_mem_rapidOfLevel_and_isAdelicHol {m : ℕ} [NeZero m] (hm_even : Even m)
    {𝔪 : Modulus E} {c : AutChar E} {χ : MulChar 𝔪.ResidueRing ℂ} (h_tame : IsTameFor 𝔪 c 0 χ) :
    -- (a)
    (∀ N : RingOfIntegers E, carrierForm E m ∈ rapidOfLevel (signedSpace E (1 ⊕ᵥ -1)) N) ∧
    -- (b)
    ∃ o : Fin (2 * m) ⊕ Fin m → ℤ, IsPosFirstOrder (1 ⊕ᵥ -1) o ∧
      IsAdelicHol o (fun _ : InfinitePlace E ↦ 0 ⊕ᵥ 3 * m) (carrierForm E m) := by
  -- By `exists_carrierSecondExchangeFactor`, the carrier is a finite combination of theta
  -- kernels `θ h` with polynomial 1; level, rapid decay and holomorphy are read off from these
  -- kernels.
  let V : Space E (Fin (2 * m) ⊕ Fin m) (1 ⊕ᵥ -1) := signedSpace E (1 ⊕ᵥ -1)
  let θ (h : Gf E (Fin (2 * m) ⊕ Fin m)) (x : G E (1 ⊕ᵥ -1)) : ℂ :=
    modKernelStdSpace V (WeilData.upsilonU1 ^ m) c 𝔪 (fun y ↦ χ y.det) 1 x h
  obtain ⟨ι, _, coef, h, h_comb⟩ : ∃ (ι : Type) (_ : Fintype ι) (coef : ι → ℂ) (h : ι → Gf E _),
      (fun x ↦ ∑ i, coef i * θ (h i) x) = carrierForm E m := by
    obtain ⟨_, h_carrier⟩ := exists_carrierSecondExchangeFactor (m := m) E hm_even
    obtain ⟨_, -, h_class_sum⟩ := h_carrier h_tame
    simp only [classSum, finsum_eq_sum_of_fintype, Rat.smul_def, mul_sum, ← mul_assoc,
      ← funext_iff] at h_class_sum
    -- the class sum is now a finite sum: read off the index type, the coefficients and the points
    exact ⟨_, _, _, _, h_class_sum⟩
  -- `hψ` is the weight instance that `isAdelicHol_pairTheta` needs.
  have ⟨h𝔪, ψ, hψ, _⟩ := h_tame
  have h_mem (N : RingOfIntegers E) (g : Gf E (Fin (2 * m) ⊕ Fin m)) : θ g ∈ rapidOfLevel V N := by
    -- Level one: on `stdLevel` the factor `c (det k)⁻¹` cancels against `χ (det k)`.
    have h_level : HasLevel (θ g) (⟨stdLevel E _, isOpen_stdLevel⟩ : OpenSubgroup _) := by
      simp [θ, V, ↓Subtype.forall', modKernel_mul_stdLevel_left, h_tame.apply_det, Pi.smul_def,
        mul_comm, χ.apply_eq_zero_iff]
    -- Rapid decay: `χ (det y) ≠ 0` makes `y` invertible.
    have h_rapid : V.IsRapid (θ g) := isRapid_modKernel _ _ _ _ h𝔪
      (fun y hy ↦ ⟨y⁻¹, y.nonsing_inv_mul (χ.apply_ne_zero_iff.1 hy)⟩) _ _
    -- A theta kernel is continuous and invariant under the rational points.
    have h_aut : V.IsAutomorphic (θ g) :=
      ⟨by fun_prop [modKernel], (pairThetaKer ..).theta_rat_mul, _, h_level⟩
    exact ⟨⟨h_aut, h_rapid⟩, fun ⟨k, hk⟩ ↦ funext (h_level k hk.1)⟩
  let o : Fin (2 * m) ⊕ Fin m → ℤ := (fun i ↦ -1 - (i : ℤ)) ⊕ᵥ fun i ↦ (i : ℤ)
  have h_first : IsPosFirstOrder (1 ⊕ᵥ -1) o := by
    simp [o, IsPosFirstOrder, Injective]
    -- the positive indices get negative values, the negative ones values at least 0
    lia
  -- The polynomial 1 is a product of zeroth powers of minors, so its Fock vector is holomorphic.
  have h_vacuum : Fock.polyVector _ 1 ∈ holomorphicData (E := E) (1 ⊕ᵥ -1)
      (1 : Fin (2 * m) ⊕ Fin m → ℤˣ) o (fun _ ↦ 0 ⊕ᵥ 3 * m) (fun _ ↦ m) 0 := by
    simpa +arith using
      (prod_variableMinor_mem_holomorphicData h_first (Embedding.inl (β := Fin m)) 0 _).2
  rw [← h_comb]
  refine ⟨fun N ↦ ?_, o, h_first, fun g ↦ .sum _ fun i ↦ isAdelicHol_pairTheta h_vacuum g⟩
  have h_one_mul (i : ι) : 1 * θ (h i) ∈ rapidOfLevel V N := by simpa using h_mem N (h i)
  simpa using mul_sum_mem_rapidOfLevel (c := coef) h_one_mul

/-- Let `E` be a CM field. For every positive `m`, even or odd, the carrier `φ° = carrierForm E m`
is not zero. It is the theta lift of the constant 1 from the definite group U(0, m) to U(S), S of
signature (2m, m). -/
lemma carrierForm_ne_zero {m : ℕ} [NeZero m] : carrierForm E m ≠ 0 := by
  -- If the lift vanished, `realConv_eq_zero_of_lift_eq_zero` would give `∫ ⟨v, Ω(u, 1) v⟩ du = 0`
  -- over the compact real group. But `⟨v, Ω(u, 1) v⟩ = ⟨v, v⟩` for all `u`, so the integrand is a
  -- nonzero constant.
  let v : PairFock E (-1 : Fin m → ℤˣ) (1 ⊕ᵥ -1 : Fin (2 * m) ⊕ Fin m → ℤˣ) :=
    Fock.polyVector _ (∏ τ : InfinitePlace E, variableMinor τ inr id ^ (2 * m))
  have hv_ne : v ≠ 0 := by simp [v, prod_eq_zero_iff, inr_injective, injective_id]
  have h_fockInner_const (u : GInf E (-1)) :
      Fock.fockInner v (realPairWeil 0 0 (u, 1) v) = Fock.fockInner v v :=
    fockInner_realPairWeil_variableMinor_pow_eq_self u
  have : CompactSpace (USign (-1 : Fin m → ℤˣ)) := by
    rw [show USign (-1 : Fin m → ℤˣ) = U 1 by simp [U]]
    infer_instance
  intro h_lift_zero
  -- The modulus is trivial, so the finite part of the datum is the vacuum, which is sharp.
  have h_sharp := isSharp_vacuumDatum_of_mul_eq_one (𝔪 := unitModulus E)
    (S := (stdSpace E (Fin m)).neg) (F := 1)
    (signedSpace E (1 ⊕ᵥ -1 : Fin (2 * m) ⊕ Fin m → ℤˣ)) 1 (by simp) 0 (by subsingleton) (by simp)
    (by simp)
  have h_conv : realConv (fun u ↦ Fock.fockInner v (realPairWeil 0 0 (u, 1) v)) (fun _ ↦ 1) = 0 :=
    realConv_eq_zero_of_lift_eq_zero h_sharp v (by simp)
      (by simp [IsAutomorphic.mem_rapidAutomorphicForm, isAutomorphic_const]) (by simp [NeZero.pos])
      h_lift_zero 0 (by simp [h_fockInner_const])
  -- The integrand is the constant `⟨v, v⟩`, which is not zero.
  simpa [realConv, h_fockInner_const, eq_zero_of_modelInner_self.mt hv_ne,
    measureReal_univ_ne_zero] using congrFun h_conv 1

end CarrierProperties

end ThetaLift.Rows
