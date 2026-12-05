module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import AutomorphicTheory.ThetaLift.SiegelWeil.RallisInner.Reproduction
public import KeyTheorems.Exchange.DefiniteSpace.CarrierClassSumIntegrals
public import KeyTheorems.Exchange.DefiniteSpace.CarrierHeckeIndices
public import KeyTheorems.Exchange.DefiniteSpace.DeterminantKernels
public import KeyTheorems.Exchange.DefiniteClassSums
public import KeyTheorems.Exchange.DefiniteSpace.ClassSumConjugation
public import New.LowerBound.CarrierForms.FirstFactorBounds
public import New.NumberTheory.Twists.CriticalPairs

/-!
# Three exchanges for the comparison operator

Successive exchanges identify the comparison integral with the carrier form.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

open PoincareMap

noncomputable section

/-!
## Pairs (ν, z) of the three exchanges and the products Γ_j of Hecke values

A pair (`New.Data.CriticalPair`) consists of a character `ν` of `U(1)(𝔸)` of weight `-c` whose tame
part `ψ` is trivial off the chosen places, and an integer `1 ≤ z ≤ t`, with `z ≤ c v ≤ 4 b` at every
infinite place `v`.
-/

namespace Exchange

open WeilData

/-- The three critical pairs of the carrier exchanges. At the middle index the splitting
character shifts the weight of the untwisted lift. At a signed index it sets the weight to
the evaluation point, while the corresponding power of the level character supplies the
tame part. Formerly the construction was in `New.Data.exchangePair`. -/
def threeExchangeCriticalPair {E : Type} [Field E] [CMType E] [WeilData E]
    {allowed : Set (FinPlace E)} {t : ℕ} {bound : ℝ}
    (m k j : ℕ) {lift level : AutChar E} {weight : NumberField.InfinitePlace E → ℕ}
    {localChar : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (h_lift : lift.HasWeight (fun v ↦ -(weight v : ℤ)) (localChar ^ (j : ℤ)))
    (h_level : level.HasWeight 0 localChar)
    (h_support : ∀ w ∉ allowed, localChar w = 1)
    (h_m : 2 ≤ m) (h_main : mainPairPoint m k ≤ t)
    (h_min : ∀ v, j + (t - 11 * m - 1) / 2 + mainPairPoint m k ≤ weight v)
    (h_max : ∀ v, (weight v : ℝ) ≤ bound) :
    Option ℤˣ → ClassField.CriticalPair E allowed t bound
  | none =>
    let n := j + (t - 11 * m - 1) / 2
    { character := lift * upsilonU1 ^ n
      negWeight v := weight v - n
      tamePart := localChar ^ (j : ℤ)
      z := mainPairPoint m k
      hasWeight := (h_lift.mul_upsilonU1_pow n).of_weight_eq <|
        funext fun v ↦ by
          have hn : n ≤ weight v := le_self_add.trans (h_min v)
          omega
      tamePart_eq_one w hw := by rw [Pi.pow_apply, h_support w hw, one_zpow]
      z_mem := ⟨by unfold mainPairPoint; omega, h_main⟩
      le_negWeight v := Nat.le_sub_of_add_le' (h_min v)
      negWeight_le v := (Nat.mono_cast (Nat.sub_le _ n)).trans (h_max v) }
  | some s =>
    have h_point : signPoint m s ≤ m := by
      unfold signPoint
      split <;> omega
    have h_m_main : m ≤ mainPairPoint m k := by unfold mainPairPoint; omega
    { character := (upsilonU1 ^ signPoint m s)⁻¹ * level ^ ((s : ℤ) * j)
      negWeight _ := signPoint m s
      tamePart := localChar ^ ((s : ℤ) * j)
      z := signPoint m s
      hasWeight := by simpa using!
        (hasWeight_upsilonU1_pow (signPoint m s)).inv.mul (h_level.zpow (s * j))
      tamePart_eq_one w hw := by rw [Pi.pow_apply, h_support w hw, one_zpow]
      z_mem := ⟨by unfold signPoint; split <;> omega, h_point.trans (h_m_main.trans h_main)⟩
      le_negWeight _ := le_rfl
      negWeight_le v := by
        have hv := h_min v
        have h_le : signPoint m s ≤ weight v := by omega
        exact (Nat.mono_cast h_le).trans (h_max v) }

end Exchange

namespace New.Data

open WeilData

variable {P : Parameters} {D : Data P} (j : D.LiftIndex)

/-- The critical pairs of the three exchanges at the j-th lift. The two bounds for
the points and the bounds for the weights come from the standard parameters. -/
noncomputable def exchangePair : Option ℤˣ → D.CriticalPair :=
  have hk := D.hundred_mul_m_le_k
  have ht := (Nat.add_le_add_right D.k_le_r 6).trans D.r_add_six_le_t
  have hm : 10000 ≤ D.m := D.ten_thousand_le_m
  have h_weight (v : D.Φ) : D.k + D.t + 1 ≤ D.liftWeight j v := by
    grind [D.liftWeight_eq, D.k_add_t_add_one_le_halfGap]
  threeExchangeCriticalPair D.m D.k j (weight := D.liftWeight j)
    (lift := ThetaLift.untwistedLiftChar D.chiZero D.chiM D.gap j)
    (by
      simpa only [← D.liftWeight_add 0, Nat.zero_add] using
        ThetaLift.untwistedLiftChar_hasWeight D.chiZero_hasWeight D.chiM_hasWeight D.gap j)
    D.chiM_hasWeight (fun _ hw ↦ D.chiMLocal_eq_one_of_not_isChosen hw)
    (by omega) (by unfold mainPairPoint; omega)
    (fun v ↦ by
      have hj := j.2.2
      have hv := h_weight v
      simp only [mainPairPoint]
      omega)
    (fun v ↦ by
      have hb : 0 < D.b := Real.exp_pos D.logB
      linarith [D.liftWeight_le_two_mul_b (j := j) (by grind) v])

/-- The product of the Hecke values for the three pairs `(ν, z)` of `exchangePair j`,
twisted by `ϑ`. A twist consists of a character `ϑ.toAutChar` of U(1)(𝔸) with a tame part that is
non-trivial at every place of its finite set of places `ϑ.Q`. The factor of a pair is the real
number `Exchange.lValueProd` for the set of the chosen places and the places of `ϑ.Q`, the
character `(ν χ')⁻¹` and the integer `z`. Here `χ'` is `ϑ.toAutChar` for the pair `none` and
`ϑ.toAutChar ^ s` for the pair of sign `s`. -/
noncomputable def heckeValueProd (ϑ : (ClassField.Twist D.E (D.M * D.N))) : ℂ :=
  ∏ i : Option ℤˣ, (Exchange.lValueProd ({w : FinPlace D.E | w.Divides D.piM} ∪ ϑ.Q)
    ((exchangePair j i).character * ϑ.toAutChar ^ ((i.getD 1 : ℤˣ) : ℤ))⁻¹ (exchangePair j i).z : ℝ)

end New.Data

namespace New.Rows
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
the space of signature `(2m, m)`. Formerly `exists_carrierClassSumFactors`. -/
lemma exists_carrierSecondExchangeFactor {m : ℕ} [NeZero m] (hm_even : Even m) :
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
      (.sumAssoc ..) (by aesop) (gap := m) (by simp +arith)
      (by grind [Fintype.card_sum, Fintype.card_fin, NeZero]) fun _ : InfinitePlace E ↦ Empty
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
lemma _root_.ThetaLift.Rows.exists_carrierClassSumFactor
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
  obtain ⟨C, h⟩ := New.Rows.exists_carrierSecondExchangeFactor E hm
  choose γ₂ h_norm h_carrier using fun θ ↦ h (h_tame θ)
  let γ₁ (θ : Θ) := stdDetClassSumReciprocal E (m := m) 0 (a θ)⁻¹ (χ θ)⁻¹
  refine ⟨C, fun θ ↦ carrierClassSumFactor m (χ θ) (γ₁ θ) (γ₂ θ), fun θ ↦ ?_⟩
  exact ⟨(norm_carrierClassSumFactor_sq m (χ θ) (γ₁ θ) (γ₂ θ)).trans (h_norm θ), h_carrier θ⟩

/-! ## The carrier as a nonzero holomorphic rapidly decreasing form -/

section CarrierProperties

open Exchange Matrix Function MeasureTheory SiegelWeil Finset Sum Heisenberg.IsVacuum Space
open NumberField (InfinitePlace RingOfIntegers)

/-- A unit generates the whole integer ring, so its principal level is the full standard level. -/
lemma _root_.UnitaryGroups.principalLevel_eq_stdLevel_of_isUnit
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {a : NumberField.RingOfIntegers E} (ha : IsUnit a) :
    principalLevel n a = stdLevel E n := by
  refine le_antisymm principalLevel_le_stdLevel fun k hk ↦ ?_
  have h_ideal : (unitModulus E).ideal = Ideal.span {a} := by
    simp [Ideal.span_singleton_eq_top.2 ha]
  exact ((unitModulus E).mem_principalLevel_iff h_ideal ⟨k, hk⟩).2 (by subsingleton)

/-- At the principal level of a unit, rapid decay and standard-level invariance
are exactly the rapid automorphic form conditions. -/
lemma _root_.ThetaLift.Rows.mem_rapidOfLevel_iff_hasStdLevel_of_isUnit
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} {V : Space E n s} {a : NumberField.RingOfIntegers E}
    {F : G E s → ℂ} (ha : IsUnit a) :
    F ∈ rapidOfLevel V a ↔ F ∈ V.RapidAutomorphicForm ∧ HasLevel F (stdLevel E n) := by
  rw [mem_rapidOfLevel_iff, UnitaryGroups.principalLevel_eq_stdLevel_of_isUnit ha]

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

end New.Rows

namespace Exchange

open Additive WeilData

variable {E : Type} [Field E] [CMType E] [WeilData E] {level : ℕ}

/-- Multiplying the first-factor lift character by the carrier rank power of the
splitting character gives the twisted level character times the carrier character.
Formerly `New.Data.firstFactorChar_mul_upsilonU1_pow`. -/
lemma firstFactorLiftChar_mul_upsilonU1_pow (base levelChar : AutChar E)
    (ϑ : TameChar E level) (m t k gap j : ℕ) :
    firstFactorChar (ThetaLift.liftChar base levelChar gap ϑ j) t k j * upsilonU1 ^ m =
      levelChar.twistedPower j ϑ * carrierChar base m t k gap j := by
  apply_fun ofMul
  simp [firstFactorChar_eq, ThetaLift.liftChar_eq, ClassField.AutChar.twistedPower, carrierChar,
    ThetaLift.untwistedLiftChar_eq]
  match_scalars <;> grind

/-- The quotient in the unsigned carrier exchange is the inverse of the twisted
lift character shifted to the main evaluation point. The dimensions ensure that
the splitting-character exponents agree. Formerly the calculation in
`New.Data.carrierChar_inv_div_twistedChiMPow_mul_upsilonU1_pow`. -/
lemma carrierChar_inv_div_twistedPower_mul_upsilonU1_pow (base levelChar : AutChar E)
    (ϑ : TameChar E level) (m t k gap j : ℕ)
    (hm : Even m) (ht : Odd t) (hsize : 11 * m + 1 ≤ t) :
    (carrierChar base m t k gap j)⁻¹ / levelChar.twistedPower j ϑ *
        upsilonU1 ^ (2 * m + m + mainPairPoint m k) =
      ϑ.toAutChar⁻¹ / (ThetaLift.untwistedLiftChar base levelChar gap j *
        upsilonU1 ^ (j + (t - 11 * m - 1) / 2)) := by
  apply_fun ofMul
  simp [ClassField.AutChar.twistedPower, carrierChar, ThetaLift.untwistedLiftChar_eq]
  match_scalars <;>
    obtain ⟨u, hu⟩ := hm <;>
    obtain ⟨v, hv⟩ := ht <;>
    simp only [mainPairPoint, firstFactorCharExp_eq]; omega

end Exchange

namespace Exchange

open Matrix ThetaLift.Rows

variable {E R a n : Type} [Field E] [CMType E] [WeilData E] [CommRing R]
  [Fintype a] [DecidableEq a] [Fintype n] {M : Modulus E}

/-- Sum a trace character over the right action of the general linear group after
reducing the matrix. Formerly `New.Data.invariantTraceChar`. -/
def averagedTraceChar (reduce : R →+* M.ResidueRing) (Λ : Matrix a n M.ResidueRing)
    (x : Matrix n a R) : ℂ :=
  ∑ γ : GL a M.ResidueRing, traceChar Λ (x.map reduce * γ.val)

/-- Right multiplication by an invertible matrix permutes the summands of the
averaged trace character. Formerly `New.Data.invariantTraceChar_mul`. -/
lemma averagedTraceChar_mul_right (reduce : R →+* M.ResidueRing)
    (Λ : Matrix a n M.ResidueRing) (x : Matrix n a R) (γ : GL a R) :
    averagedTraceChar reduce Λ (x * γ.val) = averagedTraceChar reduce Λ x := by
  unfold averagedTraceChar
  refine Finset.sum_equiv (.mulLeft (γ.map reduce)) (by simp) ?_
  intro δ _
  rw [Matrix.map_mul (f := reduce)]
  simp [Matrix.mul_assoc]

/-- A matrix fixing the rows of the trace datum after reduction leaves the
averaged trace character invariant under left multiplication. -/
lemma averagedTraceChar_mul_left_of_fixed (reduce : R →+* M.ResidueRing)
    (Λ : Matrix a n M.ResidueRing) (x : Matrix n a R) (A : Matrix n n R)
    (h_fixed : Λ * A.map reduce = Λ) :
    averagedTraceChar reduce Λ (A * x) = averagedTraceChar reduce Λ x := by
  simp [averagedTraceChar, traceChar, Matrix.map_mul (f := reduce),
    Matrix.mul_assoc, trace_mul_comm (A.map reduce), h_fixed]

end Exchange

namespace ThetaLift.Rows

/-- A form of cuspidal type that is fixed by the kernel of reduction at a family of
places is rapid at any principal level whose generator lies in every ideal of
the family. Formerly the argument in `New.Data.goodForm_mem_rapidOfLevel`. -/
lemma mem_rapidOfLevel_of_isCuspKernel {E n I : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {V : Space E n s}
    {F : UnitaryGroups.G E s → ℂ} {e : GInf E s → ℂ} {B : ℕ}
    (he : IsCuspKernel B e) (hF : V.IsForm e F)
    (w : I → FinPlace E) (h_level : HasLevel F (levelOf (n := n) w ⊥))
    {π a : NumberField.RingOfIntegers E} (hπ : ∀ i, π ∈ (w i).asIdeal) (ha : π ∣ a) :
    F ∈ rapidOfLevel V a := by
  exact ⟨hF.mem_rapidAutomorphicForm he,
    fun k ↦ funext (h_level k (principalLevel_le_levelOf_of_dvd hπ ha k.prop))⟩

end ThetaLift.Rows

namespace Exchange

open Matrix

/-- Pad the given hermitian space by `j` negative lines and the remaining
positive lines of the carrier exchange. -/
abbrev padCarrierSpace {E n : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} (V : Space E n s) (m j : ℕ) :
    Space E (n ⊕ PadIndex m j) (padSigns m j s) :=
  V.sum ((stdSpace E (Fin j)).neg.sum (stdSpace E (Fin (2 * m + (m - j)))))

/-- The regrouping leaves the original signs on the first summand, then places the
negative and positive padding in their respective blocks. -/
lemma regroupEquiv_preserves_padSigns {n : Type} (m j : ℕ) (s : n → ℤˣ) :
    ((1 : CarrierIndex m → ℤˣ) ⊕ᵥ (padSigns m j s ⊕ᵥ (1 : FlatIndex m → ℤˣ))) ∘
        regroupEquiv n m j =
      s ⊕ᵥ ((-1 : Fin j → ℤˣ) ⊕ᵥ (1 : AddedIndex m j → ℤˣ)) := by
  ext1 (_ | _ | _ | _ | _) <;> rfl

/-- Regrouping the carrier, padded space and definite block gives the three
spaces of the factorized kernel. -/
lemma reindex_carrierPadSpace_eq
    {E n : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} (V : Space E n s) (m j : ℕ) :
    ((stdSpace E (CarrierIndex m)).sum ((padCarrierSpace V m j).sum (stdSpace E (FlatIndex m)))).reindex
        (regroupEquiv n m j).symm (regroupEquiv_preserves_padSigns m j s) =
      V.sum ((stdSpace E (Fin j)).neg.sum (stdSpace E (AddedIndex m j))) := by
  ext1
  simp [GeneralLinearGroup.ext_iff, Space.reindex, Space.sum, regroupEquiv, Matrix.one_apply]

/-- Regrouping the product point orders the factors as the original point,
the identity on the negative padding, and the added definite point. -/
lemma reindex_carrierPadPoint_eq
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} (m j : ℕ) (g : G E s)
    (h' : Gf E (CarrierIndex m)) (rowRep : Gf E (FlatIndex m)) :
    G.reindex (regroupEquiv n m j).symm (regroupEquiv_preserves_padSigns m j s)
        (G.sum ((1, h'), G.sum (G.sum (g, 1), (1, rowRep)))) =
      G.sum (g, G.sum ((1 : G E (-1 : Fin j → ℤˣ)),
        ((1, U.blockSumOne (1, U.blockSumOne (rowRep, h'))) : G E (1 : AddedIndex m j → ℤˣ)))) := by
  apply G.ext_adeleMatrix
  simp [← ext_iff, Prod.ext_iff, funext_iff, MatrixAlgebra.U.sum, regroupEquiv, Matrix.one_apply]
  aesop (add simp regroupEquiv)

/-- A row stabilizer restricts the square block to the prescribed identity
columns. The value on the remaining columns is the column datum times the
function of the other block. Formerly `New.Data.productDatum`. -/
def rowStabilizerProductDatum {R S r a c N : Type} [CommRing R] [DecidableEq R] [CommRing S]
    [Fintype r] [DecidableEq r] [Fintype N] [DecidableEq N]
    (χ : MulChar R ℂ) (reduce : R →+* S) (w : Matrix c N S) (e : r ↪ N)
    (F : Matrix N a R → ℂ) (x : Matrix N (a ⊕ N) R) : ℂ :=
  columnDatum χ reduce w e (x.toCols₂.submatrix id e) *
    if FixesColsOff e x.toCols₂ then F x.toCols₁ else 0

open Fintype Finset in
/-- Under the regrouping, the datum cut out by the fixed columns is the product of the
row datum, the negative padding point mass, and the added-space trace datum. -/
lemma rowStabilizerProductDatum_regroup_eq
    {E n c : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    (m j : ℕ) (𝔪 𝔫 : Modulus E) (reduce : 𝔪.ResidueRing →+* 𝔫.ResidueRing)
    (χ : MulChar 𝔪.ResidueRing ℂ)
    (w : Matrix c (FirstFactorIndex n m j) 𝔫.ResidueRing)
    (Λ : Matrix (CarrierIndex m) (FirstFactorIndex n m j) 𝔫.ResidueRing)
    (x : Matrix (FirstFactorIndex n m j) (n ⊕ Fin j ⊕ AddedIndex m j) 𝔪.ResidueRing) :
    rowStabilizerProductDatum χ reduce w (.trans .inl .inl) (averagedTraceChar reduce Λ)
        (x.submatrix id (regroupEquiv n m j).symm) =
      columnDatum χ reduce w (.trans .inl .inl) x.toCols₁ *
        if x.toCols₂.toCols₁ = inclMatrix 𝔪.ResidueRing (Sum.inl ∘ Sum.inr ∘ Sum.inl) then
          addedDatum (n := n) m j 𝔪 𝔫 reduce Λ x.toCols₂.toCols₂
        else 0 := by
  classical
  let e : n ↪ FirstFactorIndex n m j := .trans .inl .inl
  let y := x.submatrix id (regroupEquiv n m j).symm
  change rowStabilizerProductDatum χ reduce w e (averagedTraceChar reduce Λ) y = _
  have h_cols : FixesColsOff e y.toCols₂ ↔
      x.toCols₂.toCols₁ = inclMatrix 𝔪.ResidueRing (Sum.inl ∘ Sum.inr ∘ Sum.inl) ∧
      x.toCols₂.toCols₂.submatrix id (Sum.map id Sum.inl) =
        inclMatrix 𝔪.ResidueRing (.map (Sum.inr ∘ Sum.inr) id) := by
    simp [e, y, ← ext_iff, Matrix.mul_apply, forall_and, Matrix.one_apply, regroupEquiv, -sum_sum_type]
    tauto
  by_cases hf : FixesColsOff e y.toCols₂
  · obtain ⟨h_negative, h_added⟩ := h_cols.1 hf
    have h_rows : y.toCols₂.submatrix id e = x.toCols₁ := by
      ext a b
      rfl
    have h_carrier : y.toCols₁ = x.toCols₂.toCols₂.toCols₂.toCols₂ := by
      ext a b
      rfl
    rw [rowStabilizerProductDatum, ite_eq_left hf, h_rows, h_carrier, ite_eq_left h_negative]
    simp [addedDatum, averagedTraceChar, h_added, e]
    exact Or.inl rfl
  · rw [rowStabilizerProductDatum, ite_eq_right hf, mul_zero]
    simp [addedDatum, ← ite_and, mt h_cols.2 hf]

/-- Reduce the residue characters of a stage of the lift to a character of the
prescribed modulus. Formerly `New.Data.twistedChiMod`. -/
abbrev liftResidueChar {E : Type} [Field E] [CMType E] {level : ℕ}
    (M : Modulus E) (ω : (w : FinPlace E) → MulChar (ResField w) ℂ)
    (ϑ : TameChar E level) (j : ℕ) : MulChar M.ResidueRing ℂ :=
  M.charOfTamePart (ThetaLift.liftTamePart ω ϑ j)

end Exchange

namespace Exchange

open Function Fintype Matrix Rows WeilData Sum

/-- In the signed enumeration, the original rows are indexed by their numbers.
The first negative rows are the negative padding, and the rest are original
rows beginning just after the positive rank. Formerly `New.Data.signOrder_coe`. -/
lemma signedBasisEquiv_coe_regroup {R : Type*} {r m j k : ℕ}
    (number : R ≃ Fin r) (hk : 0 < k) (hkr : k ≤ r) (hj : j ≤ m)
    (h_rank : r + j = positiveRankAt k j + m) :
    (signedBasisEquiv number m j (positiveRankAt k j) hj h_rank :
        (Fin (positiveRankAt k j) ⊕ AddedIndex m j) ⊕ Fin m →
        CarrierIndex m ⊕ FirstFactorIndex R m j) =
      regroupEquiv R m j ∘ Sum.map (indexOfNumber number (hk.trans_le hkr) ∘ Fin.val) inr ⊕ᵥ
        inr ∘ inl ∘ paddedNegativeRow m j k (indexOfNumber number (hk.trans_le hkr)) := by
  funext x
  rcases x with (i | i) | i
  · have hi : (i : ℕ) ≤ r - 1 := by omega
    simp [signedBasisEquiv_apply_pos, indexOfNumber, indexOfCappedNumber, min_eq_left hi]
  · rfl
  · by_cases hi : (i : ℕ) < j
    · simp [signedBasisEquiv_apply_neg_of_lt _ hj h_rank i hi, paddedNegativeRow, hi]
      rfl
    · have hj' : j ≤ (i : ℕ) := Nat.le_of_not_gt hi
      have heq : positiveRankAt k j + ((i : ℕ) - j) = k + i - 1 := by
        unfold positiveRankAt
        omega
      have h_bound : k + i - 1 ≤ r - 1 := by
        unfold positiveRankAt at h_rank
        omega
      simp [signedBasisEquiv_apply_neg_of_le _ hj h_rank i hj', paddedNegativeRow, hi,
        indexOfNumber, indexOfCappedNumber, heq, min_eq_left h_bound]
      rfl

/-- The signed enumeration sends the positive block to the positive signs and
the negative block to the negative signs, including the original rows and the
padding. Formerly `New.Data.signs_eq_blockSigns_signOrder`. -/
lemma padSigns_eq_blockSigns_signedBasisEquiv {R : Type} {r m j k : ℕ}
    (number : R ≃ Fin r) (hk : 0 < k) (hkr : k ≤ r) (hj : j ≤ m)
    (h_rank : r + j = positiveRankAt k j + m) :
    (1 : CarrierIndex m → ℤˣ) ⊕ᵥ ((padSigns m j (signsWAt number k j)) ⊕ᵥ (1 : FlatIndex m → ℤˣ)) =
      blockSigns (signedBasisEquiv number m j (positiveRankAt k j) hj h_rank) := by
  rw [blockSigns, Equiv.eq_comp_symm]
  ext1 ((a | q) | b)
  · simp [signedBasisEquiv_coe_regroup number hk hkr hj h_rank, signsWAt,
      indexOfNumber, indexOfCappedNumber, regroupEquiv]
    grind
  · rcases q with _ | _ | _ <;>
      simp [signedBasisEquiv_coe_regroup number hk hkr hj h_rank, regroupEquiv]
  · simp [signedBasisEquiv_coe_regroup number hk hkr hj h_rank, signsWAt, indexOfNumber,
      indexOfCappedNumber, paddedNegativeRow, apply_dite (padSigns m j (signsWAt number k j))]
    unfold positiveRankAt at h_rank
    have hb := b.isLt
    omega

end Exchange

namespace ThetaLift.Rows

open Finset Matrix Function

/-- Every Weyl vector gives holomorphic Fock data for the positive letters. The
highest vector gives the positive staircase weight, and the compact group's
action on the letter polynomials extends this to its translates. Formerly the
argument in `New.Data.polyVector_letterPoly_mem_holomorphicData`. -/
lemma polyVector_letterPoly_mem_holomorphicData_pos
    {E n n' : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {O : n → ℤ} {o : n → ℕ} {l : n → ℤ}
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} (w : NumberField.InfinitePlace E → ℤ)
    (hO : IsPosFirstOrder s O)
    (hl : ∀ a b : n, s a = s b → O a < O b → l a < l b)
    (h_inj : l.Injective)
    (h_number : ∀ a : n, o a = #{b : n | s b = s a ∧ s a * l a < s a * l b})
    (h_cols : ∀ (τ : NumberField.InfinitePlace E) (i : ℕ), Fintype.card {a : n // s a = 1} < i → κ τ i = 0)
    (ξ : WeylIndex n' κ → ℂ) :
    Fock.polyVector (realSigns E (homSigns s (1 : n' → ℤˣ))) (letterPoly s o 1 κ ξ) ∈
      holomorphicData s 1 O (fun τ ↦ staircaseWeight n' s o (Pi.single 1 (κ τ)) (-w τ))
        (fun _ ↦ Exchange.negCount s) w := by
  refine mem_holomorphicData_of_highestVector (e' := 0) (Fock.polyVector _ ∘ₗ letterPoly _ _ _ _)
    (by simp [Injective, Fin.val_inj]) (fun y η ↦ ?_)
    (letterPoly_highestVector_mem_holomorphicData hO hl h_inj h_number _ h_cols).2
  erw [realPairWeil_fockLetters, star_mulVec]
  simp [letterPoly, weylRep, ← Matrix.mulVec_transpose, Function.comp_def, Matrix.conjTranspose_transpose]

open NumberField WeilData NumberFields.Exchange in
/-- Summing positive-letter kernels over finite adelic classes preserves
holomorphy and the positive staircase weight. -/
lemma isAdelicHol_mul_stdClassSum_modKernelStdSpace
    {E n n' : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {s : n → ℤˣ} {O : n → ℤ} {o : n → ℕ} {l : n → ℤ}
    {cols : InfinitePlace E → ℕ → ℕ}
    (V : Space E n s) (b : AutChar E)
    {d : InfinitePlace E → ℤ} {ψ : ∀ w : FinPlace E, MulChar (ResField w) ℂ}
    [b.HasWeight d ψ]
    (hO : IsPosFirstOrder s O)
    (hl : ∀ a b : n, s a = s b → O a < O b → l a < l b)
    (h_inj : l.Injective)
    (h_number : ∀ a : n, o a = #{b : n | s b = s a ∧ s a * l a < s a * l b})
    (h_cols : ∀ (τ : InfinitePlace E) (i : ℕ), Fintype.card {a : n // s a = 1} < i → cols τ i = 0)
    (M : Modulus E) (K : Subgroup (Gf E n')) [HasFiniteType stdRatPoints K]
    (Ψ : Matrix n' n M.ResidueRing → ℂ) (y : Gf E n' → WeylIndex n' cols → ℂ) (c : ℂ) :
    IsAdelicHol O (fun τ ↦ staircaseWeight n' s o (Pi.single 1 (cols τ)) (-d τ))
      (fun g ↦ c * stdClassSum K (fun h ↦ modKernelStdSpace V (upsilonU1 ^ negCount s)
        b M Ψ (letterPoly s o 1 cols (y h)) g h)) := by
  let _ : (upsilonU1 ^ negCount s : AutChar E).HasWeight (fun _ ↦ negCount s) 1 :=
    WeilData.hasWeight_upsilonU1_pow _
  simp only [classSum, finsum_eq_sum_of_fintype, Rat.smul_def, Finset.mul_sum, ← mul_assoc]
  exact fun g ↦ .sum _ fun _ ↦ isAdelicHol_pairTheta
    (polyVector_letterPoly_mem_holomorphicData_pos d hO hl h_inj h_number h_cols _) g

open New.Rows in
/-- A class sum of positive-letter theta kernels is holomorphic of the positive staircase weight. -/
lemma isAdelicHol_mul_kernelClassSum
    {E r n m a : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {O : DescentPair E r n} {b : AutChar E}
    {d : NumberField.InfinitePlace E → ℤ} {ψ : ∀ v : FinPlace E, MulChar (ResField v) ℂ}
    [b.HasWeight d ψ] {l : NumberField.InfinitePlace E → r → ℤ}
    (τ₀ : NumberField.InfinitePlace E)
    (h_fit : O.FitsParams l) (h_order : IsPosFirstOrder O.signs (positiveFirstOrder O.signs O.numbering))
    (w : Matrix a m O.chosenModulusSq.ResidueRing) (incl : r ↪ m)
    (y : Gf E m → WeylIndex m O.colsPlus → ℂ) (c : ℂ) :
    IsAdelicHol (positiveFirstOrder O.signs O.numbering)
      (fun τ ↦ staircaseWeight m O.signs O.numbering (Pi.single 1 (O.colsPlus τ)) (-d τ))
      (fun g ↦ c * kernelClassSum O b w incl y g) := by
  let _ : O.charW.HasWeight (fun _ ↦ negCount O.signs) 1 := WeilData.hasWeight_upsilonU1_pow _
  have h_inj := (h_fit.paramsCorrespond τ₀).hasGap_left.injective
  simp only [kernelClassSum, classSum, finsum_eq_sum_of_fintype, Rat.smul_def, Finset.mul_sum, ← mul_assoc]
  exact fun g ↦ .sum _ fun _ ↦ isAdelicHol_pairTheta
    (polyVector_letterPoly_mem_holomorphicData_pos d h_order
      (fun _ _ hs hab ↦ h_fit.param_lt_of_positiveFirstOrder_lt τ₀ hs hab)
      h_inj (h_fit.numbering_eq τ₀)
      h_fit.colsPlus_eq_zero _) g

/-- A scalar multiple of a class sum of theta kernels on a definite space
preserves rapid forms at the principal level of the modulus. -/
lemma mul_scalar_stdClassSum_modKernelStdSpace_mem_rapidOfLevel
    {E I J : Type} [Field E] [CMType E] [WeilData E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {s : I → ℤˣ} (V : Space E I s) (a b : AutChar E) (M : Modulus E)
    {N : NumberField.RingOfIntegers E} (h_modulus : M.ideal = Ideal.span {N})
    {d : NumberField.InfinitePlace E → ℤ} {ω : (w : FinPlace E) → MulChar (ResField w) ℂ}
    [b.HasWeight d ω] (h_support : ∀ w ∉ M.places, ω w = 1)
    {F : G E s → ℂ} (h_F : F ∈ rapidOfLevel V N)
    (K : Subgroup (Gf E J)) [IsLevel K] (Ψ : Matrix J I M.ResidueRing → ℂ)
    (P : Gf E J → MvPolynomial (NumberField.InfinitePlace E × J × I) ℂ) (c : ℂ) :
    (F * fun g ↦ c * stdClassSum K (fun h ↦ modKernelStdSpace V a b M Ψ (P h) g h)) ∈ rapidOfLevel V N := by
  simp only [classSum, finsum_eq_sum_of_fintype, Rat.smul_def, Finset.mul_sum, ← mul_assoc]
  exact mul_sum_mem_rapidOfLevel fun _ ↦ mul_modKernel_mem_rapidOfLevel
    (S := V) (T := stdSpace E J) (a := a) (b := b) h_modulus h_support h_F Ψ _ _

end ThetaLift.Rows

namespace Exchange

open Function Fintype Matrix Rows WeilData Sum

/-- The signed block polynomial for the chosen rows splits into the padded minors
and the determinants from the class representative. The signed enumeration
locates the negative minor and the unit rows for the positive minors.
Formerly `New.Data.matchedPoly_constantRows`. -/
lemma signedBlockDeterminantPoly_constantRows {E R : Type} [Field E] [CMType E]
    [Fintype R] [DecidableEq R] {r m j k extra : ℕ}
    (number : R ≃ Fin r) (hk : 0 < k) (hkr : k ≤ r) (hj : j ≤ m)
    (h_rank : r + j = positiveRankAt k j + m)
    (columnCount : NumberField.InfinitePlace E → ℕ → ℕ)
    (rows : NumberField.InfinitePlace E → Fin extra → Fin (2 * m) → FlatIndex m)
    (Y : Matrix (FlatIndex m) (FlatIndex m) E) :
    signedBlockDeterminantPoly (.refl (Fin (2 * m) ⊕ Fin m))
        (signedBasisEquiv number m j (positiveRankAt k j) hj h_rank)
        (Exchange.constantRows m j (positiveRankAt k j) columnCount rows Y) =
      renameRowsCols inr id (carrierTracePolynomial
        (paddedMinorProd (paddedNegativeRow m j k (indexOfNumber number (hk.trans_le hkr)))
          (fun h : Fin (positiveRankAt k j) ↦
            paddedPositiveRow m j (positiveRankAt k j) (indexOfNumber number (hk.trans_le hkr)) h)
          (fun τ ↦ card (Exchange.DetIndex (fun h : Fin (positiveRankAt k j) ↦ columnCount τ h) extra) +
            card (FirstFactorIndex R m j) + m)
          (fun τ h ↦ columnCount τ h))
        (carrierClassMinorProduct (m := m) rows Y)) := by
  simp [signedBasisEquiv_coe_regroup number hk hkr hj h_rank, signedBlockDeterminantPoly,
    carrierTracePolynomial, carrierClassMinorProduct, pairedDetProd, variableMinor,
    ← mul_assoc, paddedMinorProd, prod_sigma, AlgHom.map_det, Matrix.map,
    ← Finset.prod_mul_distrib, paddedNegativeRow, Exchange.constantRows, regroupEquiv]
  congr! 4
  · simp only [positiveRankAt] at h_rank ⊢
    omega
  · rw [← Fin.prod_const]
    congr!
    aesop (add simp [Matrix.mul_apply, inclMatrix, constantRowUnitColumn, paddedPositiveRow,
      Matrix.one_apply])
  · simp [← ext_iff, Matrix.mul_apply]

end Exchange

namespace Exchange

/-- The carrier character has trivial tame part. Its product with a tame
weight-zero character therefore has the same residue character. The determinant
count relation expresses the resulting weight as the chain length minus that
count. Formerly the computation in `New.Data.isTameFor_twistedChiMPow_mul_carrierChar`. -/
lemma isTameFor_mul_carrierChar_of_detCount {E : Type} [Field E] [CMType E] [WeilData E]
    {M : Modulus E} {base α : AutChar E} {χ : MulChar M.ResidueRing ℂ}
    {w₀ w count : NumberField.InfinitePlace E → ℕ} (m t k gap j : ℕ)
    (h_tame : IsTameFor M α 0 χ)
    (h_base : base.HasWeight (fun τ ↦ -(w₀ τ : ℤ)) 1)
    (h_lift : ∀ τ, w τ = w₀ τ + j * gap)
    (h_count : ∀ τ, count τ + firstFactorCharExp t k j = w τ) :
    IsTameFor M (α * carrierChar base m t k gap j) (fun τ ↦ (m : ℤ) - count τ) χ := by
  have h_weight : (fun τ : NumberField.InfinitePlace E ↦ (m : ℤ) - count τ) =
      0 + fun τ : NumberField.InfinitePlace E ↦ ↑(m + firstFactorCharExp t k j) - (w τ : ℤ) := by
    funext τ
    simp only [Pi.add_apply, Pi.zero_apply, zero_add, Nat.cast_add]
    have h := h_count τ
    omega
  rw [h_weight]
  exact h_tame.mul (carrierChar_hasWeight m t k gap j h_base h_lift)

end Exchange

namespace Exchange

open WeilData

variable {E : Type} [Field E] [CMType E] [WeilData E] {level : ℕ}

/-- Write the inverse of the twisted level character times the splitting power
as the inverse twist divided by the positive-sign pair's character.
Formerly `New.Data.twistedChiMPow_inv_mul_upsilonU1_pow`. -/
lemma twistedPower_inv_mul_upsilonU1_pow (χ : AutChar E) (ϑ : TameChar E level) (j n : ℕ) :
    (χ.twistedPower j ϑ)⁻¹ * upsilonU1 ^ n = ϑ.toAutChar⁻¹ / ((upsilonU1 ^ n)⁻¹ * χ ^ j) := by
  rw [ClassField.AutChar.twistedPower, div_eq_mul_inv ϑ.toAutChar⁻¹, _root_.mul_inv_rev,
    _root_.mul_inv_rev, inv_inv, mul_assoc]

/-- Write the twisted level character times the splitting power as the twist
divided by the negative-sign pair's character.
Formerly `New.Data.twistedChiMPow_mul_upsilonU1_pow`. -/
lemma twistedPower_mul_upsilonU1_pow (χ : AutChar E) (ϑ : TameChar E level) (j n : ℕ) :
    χ.twistedPower j ϑ * upsilonU1 ^ n = ϑ.toAutChar / ((upsilonU1 ^ n)⁻¹ / χ ^ j) := by
  rw [ClassField.AutChar.twistedPower, div_eq_mul_inv ϑ.toAutChar, inv_div,
    div_inv_eq_mul, mul_left_comm, mul_assoc]

/-- The Hecke values of the three twisted pairs are the factors in the norms of
the three exchange coefficients. -/
lemma prod_lValueProd_exchangeCharacters
    (S : Set (FinPlace E)) (base levelChar : AutChar E) (ϑ : TameChar E level)
    (m t k gap j : ℕ) (hm : Even m) (ht : Odd t) (h_size : 11 * m + 1 ≤ t) :
    let ν (i : Option ℤˣ) := i.elim
      (ThetaLift.untwistedLiftChar base levelChar gap j * upsilonU1 ^ (j + (t - 11 * m - 1) / 2))
      (fun s : ℤˣ ↦ (upsilonU1 ^ signPoint m s)⁻¹ * levelChar ^ ((s : ℤ) * j))
    let z (i : Option ℤˣ) := i.elim (mainPairPoint m k) (signPoint m)
    (∏ i : Option ℤˣ, (lValueProd S
      (ν i * ϑ.toAutChar ^ (i.getD 1 : ℤ))⁻¹ (z i) : ℂ)) =
      (lValueProd S
        ((levelChar.twistedPower j ϑ * carrierChar base m t k gap j)⁻¹ *
          upsilonU1 ^ (Fintype.card (CarrierIndex m) + mainPairPoint m k))
        (mainPairPoint m k) : ℂ) *
      ((lValueProd S ((levelChar.twistedPower j ϑ)⁻¹ * upsilonU1 ^ m) m : ℂ) *
        (lValueProd S (levelChar.twistedPower j ϑ * upsilonU1 ^ (m / 2)) (m / 2) : ℂ)) := by
  have h_main :
      (levelChar.twistedPower j ϑ * carrierChar base m t k gap j)⁻¹ *
          upsilonU1 ^ (Fintype.card (CarrierIndex m) + mainPairPoint m k) =
        (ThetaLift.untwistedLiftChar base levelChar gap j *
          upsilonU1 ^ (j + (t - 11 * m - 1) / 2) * ϑ.toAutChar)⁻¹ := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, _root_.mul_inv_rev,
      ← div_eq_mul_inv, carrierChar_inv_div_twistedPower_mul_upsilonU1_pow base levelChar ϑ m t k gap j hm ht h_size]
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
  dsimp only
  rw [h_main, twistedPower_inv_mul_upsilonU1_pow, twistedPower_mul_upsilonU1_pow]
  simp [Fintype.prod_option, UnitsInt.univ, signPoint, div_eq_mul_inv, _root_.mul_inv_rev, mul_assoc]

/-- The third exchange combines its reciprocal scale with the carrier scale
and divides by the number of residue general linear group elements. -/
def thirdExchangeFactor (N : ℕ) (κ ζ c₁₂ : ℂ) : ℂ :=
  κ / ζ * (c₁₂ / N)

/-- The squared norm of the third exchange factor is the reciprocal of the
product of the Hecke values of the three exchanged pairs, up to the indicated constant. -/
lemma norm_thirdExchangeFactor_sq
    {E : Type} [Field E] [CMType E] [WeilData E] {level : ℕ}
    (S : Set (FinPlace E)) (base levelChar : AutChar E) (ϑ : TameChar E level)
    (m t k gap j : ℕ) (hm : Even m) (ht : Odd t) (h_rank : 11 * m + 1 ≤ t)
    (N : ℕ) (κ ζ c₁₂ : ℂ) (K C : ℝ)
    (h_carrier : ‖c₁₂‖ ^ 2 = C /
      (lValueProd S ((levelChar.twistedPower j ϑ)⁻¹ * upsilonU1 ^ m) m *
        lValueProd S (levelChar.twistedPower j ϑ * upsilonU1 ^ (m / 2)) (m / 2)))
    (h_exchange : ‖ζ‖ ^ 2 = K * lValueProd S
      ((levelChar.twistedPower j ϑ * carrierChar base m t k gap j)⁻¹ *
        upsilonU1 ^ (Fintype.card (CarrierIndex m) + mainPairPoint m k)) (mainPairPoint m k)) :
    let ν (i : Option ℤˣ) := i.elim
      (ThetaLift.untwistedLiftChar base levelChar gap j * upsilonU1 ^ (j + (t - 11 * m - 1) / 2))
      (fun s : ℤˣ ↦ (upsilonU1 ^ signPoint m s)⁻¹ * levelChar ^ ((s : ℤ) * j))
    let z (i : Option ℤˣ) := i.elim (mainPairPoint m k) (signPoint m)
    (‖thirdExchangeFactor N κ ζ c₁₂‖ : ℂ) ^ 2 =
      ((‖κ‖ ^ 2 / K : ℝ) : ℂ) * ((C : ℂ) / N ^ 2) /
        ∏ i : Option ℤˣ, (lValueProd S (ν i * ϑ.toAutChar ^ (i.getD 1 : ℤ))⁻¹ (z i) : ℂ) := by
  dsimp only
  rw [prod_lValueProd_exchangeCharacters S base levelChar ϑ m t k gap j hm ht h_rank]
  simp [thirdExchangeFactor, mul_pow, ← Complex.ofReal_pow,
    h_carrier, h_exchange, div_eq_mul_inv, _root_.mul_inv_rev]
  ring

end Exchange

namespace Exchange

open NumberField Matrix Ideal.Quotient Space ThetaLift.Rows

/-- Dividing the exchange coefficient by the number of right translates removes the
trace average and gives the integral with the original trace character. -/
lemma div_card_mul_stdClassSum_eq_integral_traceChar
    {E n b : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b]
    {s : n → ℤˣ} {t : b → ℤˣ} {𝔪 𝔪' : Modulus E}
    (V : Space E b t) (W : Space E n s) {a β γ : AutChar E}
    (h_nonempty : Nonempty 𝔪'.places) (h_le : 𝔪'.ideal ≤ 𝔪.ideal)
    {weight : InfinitePlace E → ℤ} (hγ : γ.HasWeight weight 1)
    {χ : MulChar 𝔪'.ResidueRing ℂ} {coef : Gf E b → ℂ} {F : G E t → ℂ}
    (h_rapid : F ∈ rapidOfLevel V 1)
    {c₀ : ℂ} (h_carrier : ∀ x : G E t, c₀ * stdClassSum (stdLevel E b) (fun h' : Gf E b ↦
      coef h' * modKernelStdSpace V a β 𝔪' (fun y : Matrix b b 𝔪'.ResidueRing ↦ χ y.det) 1 x h') = F x)
    (Λ : Matrix b n 𝔪.ResidueRing)
    {P : MvPolynomial (InfinitePlace E × n × b) ℂ} {g : G E s}
    {K : (Matrix n (b ⊕ n) 𝔪'.ResidueRing → ℂ) → Gf E b → Gf E n → ℂ} {c : ℂ}
    (h_exchange : ∀ (Φ : Matrix n (b ⊕ n) 𝔪'.ResidueRing → ℂ)
      (Ψ : Matrix (b ⊕ n) b 𝔪'.ResidueRing → ℂ),
      AreMatched ⊤ (.refl (b ⊕ n)) χ⁻¹ Φ Ψ → ∀ h' : Gf E b,
      c * stdClassSum (stdLevel E n) (K Φ h') =
        ∫ x : G E t, modKernel V ((stdSpace E b).sum W) a (β * γ) 𝔪' Ψ
          (renameRowsCols .inr id P) x (.sum ((1, h'), g)) ∂V.quotMeasure) :
    c * (c₀ / Fintype.card (GL b 𝔪.ResidueRing)) *
        stdClassSum (stdLevel E b) (fun h' ↦ coef h' * stdClassSum (stdLevel E n) (K
          (fun x ↦ χ x.toCols₂.det *
            averagedTraceChar (factor h_le) Λ (x.toCols₂⁻¹ * x.toCols₁)) h')) =
      ∫ x : G E t, F x * modKernel V W a γ 𝔪 (traceChar Λ) P x g ∂V.quotMeasure := by
  have h_sum := mul_stdClassSum_eq_integral_mul_modKernel V W h_nonempty h_carrier
    (averagedTraceChar_mul_right (factor h_le) Λ) h_exchange
  obtain ⟨h_decay, h_level⟩ := (mem_rapidOfLevel_iff_hasStdLevel_of_isUnit isUnit_one).mp h_rapid
  have h_integral := integral_mul_modKernel_sum_translates V W (a := a)
    hγ h_decay h_level h_le (traceChar Λ) P g
  have h_card : (Fintype.card (GL b 𝔪.ResidueRing) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [← mul_div_assoc, div_mul_eq_mul_div, h_sum.trans h_integral, mul_div_cancel_left₀ _ h_card]

open Fock in
/-- Averaging the trace character of a linear combination of the rows preserves
invariance under their stabilizer, so the class sum can be taken at that level. -/
lemma stdClassSum_rowStabilizer_averagedTraceChar_eq
    {E n b r c : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b] [Fintype r] [DecidableEq r]
    [Fintype c] {𝔪 𝔫 : Modulus E} {ε : n ⊕ b → ℤˣ} {α β : AutChar E} {γ : InfinitePlace E → ℤ}
    {χ : MulChar 𝔪.ResidueRing ℂ}
    {P : MvPolynomial (InfinitePlace E × b × (n ⊕ b)) ℂ} {g : G E ε} {W : Space E (n ⊕ b) ε}
    (hα : IsTameFor 𝔪 α γ χ)
    (hP : ∀ u : GInf E (1 : b → ℤˣ), realPairWeil (s := ε) (s' := 1) γ 0 (1, u)
      (polyVector (realSigns E (homSigns ε 1)) P) = polyVector (realSigns E (homSigns ε 1)) P)
    (reduce : 𝔪.ResidueRing →+* 𝔫.ResidueRing) (w : Matrix c b 𝔫.ResidueRing) (e : r ↪ b)
    {Λ : Matrix n b 𝔫.ResidueRing} {u : Matrix n c 𝔫.ResidueRing} (hΛ : u * w = Λ) :
    stdClassSum (𝔪.levelOfSubgroup (rowStabilizer reduce w e))
      (modKernelStdSpace W α β 𝔪
        (rowStabilizerProductDatum χ reduce w e (averagedTraceChar reduce Λ)) P g) =
    stdClassSum (stdLevel E b) (modKernelStdSpace W α β 𝔪
      (fun x : Matrix b (n ⊕ b) 𝔪.ResidueRing ↦
        χ x.toCols₂.det * averagedTraceChar reduce Λ (x.toCols₂⁻¹ * x.toCols₁)) P g) := by
  refine stdClassSum_rowStabilizer_eq hα hP reduce w e fun A hA y ↦ ?_
  refine averagedTraceChar_mul_left_of_fixed reduce Λ y A.val ?_
  rw [← hΛ, Matrix.mul_assoc, hA.2]

/-- The third exchange kernel on the carrier, the padded original space and the
last definite summand, evaluated at the indicated block point. Formerly the
construction in `New.Data.thirdExchangeKernel`. -/
def thirdExchangeKernel
    {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} (V : Space E n s) (m j : ℕ) (a b : AutChar E)
    (𝔪 : Modulus E)
    (Ψ : Matrix (FirstFactorIndex n m j) (CarrierIndex m ⊕ FirstFactorIndex n m j) 𝔪.ResidueRing → ℂ)
    (p : MvPolynomial (NumberField.InfinitePlace E × FirstFactorIndex n m j ×
      (CarrierIndex m ⊕ FirstFactorIndex n m j)) ℂ)
    (g : G E s) (rowRep : Gf E (FlatIndex m))
    (h' : Gf E (CarrierIndex m)) (h : Gf E (FirstFactorIndex n m j)) : ℂ :=
  modKernelStdSpace ((stdSpace E (CarrierIndex m)).sum
    ((padCarrierSpace V m j).sum (stdSpace E (FlatIndex m)))) a b 𝔪 Ψ p
    (.sum ((1, h'), G.sum (G.sum (g, 1), (1, rowRep)))) h

/-- The carrier-weighted double class sum with the averaged trace datum.
Formerly the construction in `New.Data.thirdExchangeLeftSide`. -/
def thirdExchangeLeftSide
    {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    (m j : ℕ) (χ : AutChar E) (𝔪 𝔪₀ : Modulus E) (reduce : 𝔪.ResidueRing →+* 𝔪₀.ResidueRing)
    (ψ : MulChar 𝔪.ResidueRing ℂ)
    (Λ : Matrix (CarrierIndex m) (FirstFactorIndex n m j) 𝔪₀.ResidueRing)
    (K : (Matrix (FirstFactorIndex n m j) (CarrierIndex m ⊕ FirstFactorIndex n m j) 𝔪.ResidueRing → ℂ) →
      Gf E (CarrierIndex m) → Gf E (FirstFactorIndex n m j) → ℂ) : ℂ :=
  stdClassSum (stdLevel E (CarrierIndex m)) fun h' ↦ New.Rows.carrierCoeff m χ h' *
    stdClassSum (stdLevel E (FirstFactorIndex n m j))
      (K (fun x ↦ ψ x.toCols₂.det *
        averagedTraceChar reduce Λ (x.toCols₂⁻¹ * x.toCols₁)) h')

/-- After changing the level at each carrier point, interchange the class sums
and evaluate the carrier sum on the product datum. -/
lemma thirdExchangeLeftSide_eq_stdClassSum_of_productDatum
    {E n : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    (m j : ℕ) (χ : AutChar E) (𝔪 𝔪₀ : Modulus E) (reduce : 𝔪.ResidueRing →+* 𝔪₀.ResidueRing)
    (ψ : MulChar 𝔪.ResidueRing ℂ)
    (Λ : Matrix (CarrierIndex m) (FirstFactorIndex n m j) 𝔪₀.ResidueRing)
    (K : (Matrix (FirstFactorIndex n m j) (CarrierIndex m ⊕ FirstFactorIndex n m j) 𝔪.ResidueRing → ℂ) →
      Gf E (CarrierIndex m) → Gf E (FirstFactorIndex n m j) → ℂ)
    (J : Subgroup (Gf E (FirstFactorIndex n m j)))
    [HasFiniteType (stdRatPoints (E := E) (n := FirstFactorIndex n m j)) J]
    (datum : Matrix (FirstFactorIndex n m j) (CarrierIndex m ⊕ FirstFactorIndex n m j) 𝔪.ResidueRing → ℂ)
    (F : Gf E (FirstFactorIndex n m j) → ℂ)
    (h_row : ∀ h', stdClassSum (stdLevel E (FirstFactorIndex n m j))
      (K (fun x ↦ ψ x.toCols₂.det * averagedTraceChar reduce Λ (x.toCols₂⁻¹ * x.toCols₁)) h') =
        stdClassSum J (K datum h'))
    (h_product : ∀ h, stdClassSum (stdLevel E (CarrierIndex m)) (fun h' ↦
      New.Rows.carrierCoeff m χ h' * K datum h' h) = F h) :
    thirdExchangeLeftSide m j χ 𝔪 𝔪₀ reduce ψ Λ K = stdClassSum J F := by
  unfold thirdExchangeLeftSide
  refine (congrArg (stdClassSum (stdLevel E (CarrierIndex m)))
    (funext fun h' ↦ congrArg (New.Rows.carrierCoeff m χ h' * ·) (h_row h'))).trans ?_
  simp_rw [mul_classSum, classSum_comm (G := Gf E (CarrierIndex m)), h_product]

/-- The chosen places and the twist support are disjoint in a level family.
They give the full tame support of the twisted power. -/
lemma isTameFor_twistedPower_levelModulus
    {E : Type} [Field E] [CMType E] {level : ℕ}
    {χ : AutChar E} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    {allowed : Set (FinPlace E)} (j : ℕ) (ϑ : Twist E level)
    (S : LevelPlaces E) [Nonempty S.ChosenIndex]
    (h_chosen : Set.range S.chosenPlace = allowed)
    (h_twist : Set.range S.twistPlace = (ϑ.Q : Set (FinPlace E)))
    (e : ℕ) [NeZero e] (hχ : χ.HasWeight 0 ψ)
    (h_support : ∀ w, (ψ ^ (j : ℤ)) w ≠ 1 ↔ w ∈ allowed) :
    IsTameFor (S.levelModulus e) (χ.twistedPower j ϑ.toTameChar) 0
      ((S.levelModulus e).charOfTamePart (ThetaLift.liftTamePart ψ ϑ.toTameChar j)) := by
  refine isTameFor_twistedPower j ϑ (S.levelModulus e) hχ ?_
    (S.nonempty_levelModulus_places e true) h_support ?_
  · rw [Rows.places_levelModulus, ← h_chosen, ← h_twist]
    ext x
    constructor
    · rintro ⟨i | i, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨.inl i, rfl⟩
      · exact ⟨.inr i, rfl⟩
  · rw [← h_chosen, ← h_twist]
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨i, rfl⟩ ⟨i', hi'⟩
    have h_eq : S.placeAt (.inr i') = S.placeAt (.inl i) := hi'
    exact Sum.inl_ne_inr (S.apart.injective h_eq).symm

open Fintype WeilData in
/-- Regroup the carrier and the two padded blocks, then sum over the carrier.
The products in the datum and in the Weyl expansion are the corresponding factors of the kernel. -/
lemma stdClassSum_thirdExchangeKernel_productDatum_of_renaming
    {E n a : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype a] {s : n → ℤˣ}
    (V : Space E n s) (m j : ℕ) (ν χ : AutChar E)
    (𝔪 𝔪₀ : Modulus E) (reduce : 𝔪.ResidueRing →+* 𝔪₀.ResidueRing) (ψ : MulChar 𝔪.ResidueRing ℂ)
    (w : Matrix a (FirstFactorIndex n m j) 𝔪₀.ResidueRing)
    (Λ : Matrix (CarrierIndex m) (FirstFactorIndex n m j) 𝔪₀.ResidueRing)
    (rowRep : Gf E (FlatIndex m))
    (κ : InfinitePlace E → ℕ → ℕ) (number : n → ℕ)
    (ζ : WeylIndexFamily (fun _ : InfinitePlace E ↦ FirstFactorIndex n m j) κ →
      MvPolynomial (InfinitePlace E × FirstFactorIndex n m j × AddedIndex m j) ℂ)
    (P : MvPolynomial (InfinitePlace E × FirstFactorIndex n m j ×
      (CarrierIndex m ⊕ FirstFactorIndex n m j)) ℂ)
    (h_neg : negCount s + j = m)
    (h_poly : renameRowsCols id (regroupEquiv n m j).symm P =
      ∑ l : WeylIndexFamily (fun _ : InfinitePlace E ↦ FirstFactorIndex n m j) κ,
        renameRowsCols id Sum.inl (letterPoly s number 1 κ (Pi.single l 1)) *
          renameRowsCols id (Sum.inr ∘ Sum.inr) (ζ l))
    (g : G E s) (h : Gf E (FirstFactorIndex n m j)) :
    stdClassSum (stdLevel E (CarrierIndex m)) (fun h' ↦ New.Rows.carrierCoeff m χ h' *
      thirdExchangeKernel V m j (ν * upsilonU1 ^ m) ν 𝔪
        (rowStabilizerProductDatum ψ reduce w (.trans .inl .inl) (averagedTraceChar reduce Λ)) P g rowRep h' h) =
      modKernelStdSpace V (upsilonU1 ^ negCount s) ν 𝔪 (columnDatum ψ reduce w (.trans .inl .inl))
        (letterPoly s number 1 κ (leftSideSeries m j 𝔪 𝔪₀ reduce ν χ Λ rowRep ζ h)) g h := by
  rw [pi_eq_sum_univ' (leftSideSeries m j 𝔪 𝔪₀ reduce ν χ Λ rowRep ζ h),
    modKernelStdSpace, ← modKernelBilin_apply]
  simp [thirdExchangeKernel, leftSideSeries, modKernelStdSpace, mul_classSum,
    ← classSum_sum, mul_left_comm (modKernel ..), mul_assoc, -mul_ite, ← Finset.mul_sum,
    mul_comm (modKernel (.sum ..) ..), ← modKernel_sum_left, Pi.single_apply]
  congr! with h'
  have h_sign := regroupEquiv_preserves_padSigns m j s
  refine (modKernel_reindex (regroupEquiv n m j).symm h_sign (.refl _) rfl _ _ _ _).symm.trans ?_
  simp only [← modKernelBilin_apply, ← map_sum]
  simp only [modKernelBilin_apply]
  congr! 1
  · exact reindex_carrierPadSpace_eq V m j
  · rw [← h_neg, pow_add]
    ac_rfl
  · exact funext fun x ↦ rowStabilizerProductDatum_regroup_eq m j 𝔪 𝔪₀ reduce ψ w Λ x
  · exact reindex_carrierPadPoint_eq m j g h' rowRep

open Fintype Fock NumberField Rows WeilData in
/-- The carrier-weighted third exchange is a class sum of the letter-polynomial
kernel at the level fixing the rows. The stacked determinants give both the
invariance needed for the change of level and the Weyl expansion of the kernel. -/
theorem thirdExchangeLeftSide_eq_classSum_of_targetParameter
    {E n c l : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] [Fintype c] [Fintype l] [DecidableEq l]
    {s : n → ℤˣ} (V : Space E n s) {m j k t halfGap : ℕ}
    (χ ν : AutChar E) (𝔪 𝔪₀ : Modulus E) (reduce : 𝔪.ResidueRing →+* 𝔪₀.ResidueRing)
    (ψ : MulChar 𝔪.ResidueRing ℂ)
    (w : Matrix c (FirstFactorIndex n m j) 𝔪₀.ResidueRing)
    (Λ : Matrix (CarrierIndex m) (FirstFactorIndex n m j) 𝔪₀.ResidueRing)
    {u : Matrix (CarrierIndex m) c 𝔪₀.ResidueRing} (hΛ : u * w = Λ)
    (rowRep : Gf E (FlatIndex m))
    (weight : InfinitePlace E → ℕ)
    (rows : InfinitePlace E → Fin (halfGap - (t + 1) / 2) → Fin (2 * m) → FlatIndex m)
    (Y : Matrix (FlatIndex m) (FlatIndex m) E)
    (order : Fin (2 * m) ⊕ FirstFactorIndex n m j ≃ Fin (positiveRankAt k j) ⊕ AddedIndex m j)
    (σ : (Fin (positiveRankAt k j) ⊕ AddedIndex m j) ⊕ l ≃ CarrierIndex m ⊕ FirstFactorIndex n m j)
    (hk : 0 < k) (hj : 0 < j) (ht : Odd t) (h_step : j ≤ 2 * m)
    (h_rank : positiveRankAt k j < card (FirstFactorIndex n m j))
    (h_neg : negCount s + j = m)
    (h_sign : (1 : CarrierIndex m → ℤˣ) ⊕ᵥ (padSigns m j s ⊕ᵥ (1 : FlatIndex m → ℤˣ)) =
      blockSigns σ)
    (number : n → ℕ) (pick : Fin (positiveRankAt k j) → n)
    (h_number : ∀ (q : Fin (positiveRankAt k j)) a, s a = 1 ∧ number a = q ↔ a = pick q)
    (h_rename : (regroupEquiv n m j).symm ∘ σ ∘ Sum.inl = (Sum.inl ∘ pick ⊕ᵥ (Sum.inr ∘ Sum.inr)))
    (cols : InfinitePlace E → ℕ → ℕ)
    (h_cols : cols = fun τ i ↦
      (targetParameterAt k (weight τ) halfGap (i - 1) -
        (targetParameterAt k (weight τ) halfGap i ⊔ ((t : ℤ) / 2 - liftWeightAt (weight τ) halfGap j)) - 1).toNat)
    (g : G E s) :
    let p := positiveRankAt k j
    let M := constantRows m j p cols rows Y
    let P := renameRowsCols id (σ ∘ Sum.inl) (stackedDetProd order M)
    let K := fun Ψ ↦ thirdExchangeKernel V m j (ν * upsilonU1 ^ m) ν 𝔪 Ψ P g rowRep
    let ζ := stackedDetProdCoords cols order M
    IsTameFor 𝔪 (ν * upsilonU1 ^ m)
      (fun τ ↦ (card l : ℤ) - card (DetIndex (fun i : Fin p ↦ cols τ i) (halfGap - (t + 1) / 2))) ψ →
    thirdExchangeLeftSide m j χ 𝔪 𝔪₀ reduce ψ Λ K =
      stdClassSum (𝔪.levelOfSubgroup (rowStabilizer reduce w (.trans .inl .inl)))
        (fun h ↦ modKernelStdSpace V (upsilonU1 ^ negCount s) ν 𝔪
          (columnDatum ψ reduce w (.trans .inl .inl))
          (letterPoly s number 1 cols (leftSideSeries m j 𝔪 𝔪₀ reduce ν χ Λ rowRep ζ h)) g h) := by
  subst cols
  intro p M P K ζ h_tame
  let cols : InfinitePlace E → ℕ → ℕ := fun τ i ↦
    (targetParameterAt k (weight τ) halfGap (i - 1) -
      (targetParameterAt k (weight τ) halfGap i ⊔ ((t : ℤ) / 2 - liftWeightAt (weight τ) halfGap j)) - 1).toNat
  have h_poly :
      renameRowsCols id (regroupEquiv n m j).symm P =
        ∑ i : WeylIndexFamily (fun _ : InfinitePlace E ↦ FirstFactorIndex n m j) cols,
          renameRowsCols id Sum.inl (letterPoly s number 1 cols (Pi.single i 1)) *
            renameRowsCols id (Sum.inr ∘ Sum.inr) (ζ i) := by
    simpa [P, Prod.map_comp_map, ← Function.comp_assoc, h_rename] using
      renameRowsCols_stackedDetProd_eq_sum_of_targetParameter weight rows Y order hk hj ht h_step
        h_rank s number pick h_number Sum.inl (Sum.inr ∘ Sum.inr)
  refine thirdExchangeLeftSide_eq_stdClassSum_of_productDatum m j χ 𝔪 𝔪₀ reduce ψ Λ K _
    (rowStabilizerProductDatum ψ reduce w (.trans .inl .inl) (averagedTraceChar reduce Λ))
    _ ?_ ?_
  · intro h'
    refine (stdClassSum_rowStabilizer_averagedTraceChar_eq h_tame ?_ reduce w _ hΛ).symm
    rw [h_sign]
    simpa [P] using! realPairWeil_stackedDetProd σ order rfl M 1
  · intro h
    exact stdClassSum_thirdExchangeKernel_productDatum_of_renaming V m j ν χ 𝔪 𝔪₀ reduce ψ w Λ
      rowRep cols number ζ P h_neg h_poly g h

open Fintype Rows WeilData Sum MeasureTheory in
/-- The three exchanges give a coefficient for each twist and express the
weighted third class sum as the carrier integral for every matrix and row datum. -/
lemma exists_mul_thirdExchangeLeftSide_eq_carrierIntegral
    {E R : Type} [Field E] [CMType E] [WeilData E] [Fintype R] [DecidableEq R]
    {level r m j k t gap extra : ℕ} [NeZero m]
    (number : R ≃ Fin r) (V : Space E R (signsWAt number k j))
    (hk : 0 < k) (hkr : k ≤ r) (hj : j ≤ m)
    (h_rank : r + j = positiveRankAt k j + m)
    (hm : Even m) (ht : Odd t) (h_t_rank : 11 * m + 1 ≤ t)
    (h_card : card (FirstFactorIndex R m j) = card (CarrierIndex m) + 2 * mainPairPoint m k)
    (h_large : 2 * card (Fin m) + 2 ≤ card (CarrierIndex m ⊕ FirstFactorIndex R m j))
    (cols : InfinitePlace E → ℕ → ℕ) (w₀ : InfinitePlace E → ℕ)
    (h_count : ∀ τ, card (DetIndex (fun h : Fin (positiveRankAt k j) ↦ cols τ h) extra) +
      firstFactorCharExp t k j = w₀ τ + j * gap)
    (base levelChar : AutChar E) (h_base : base.HasWeight (fun τ ↦ -(w₀ τ : ℤ)) 1)
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ} (hχ : levelChar.HasWeight 0 ω)
    (S : Twist E level → LevelPlaces E) [∀ ϑ, Nonempty (S ϑ).ChosenIndex]
    {allowed : Set (FinPlace E)}
    (h_chosen : ∀ ϑ, Set.range (S ϑ).chosenPlace = allowed)
    (h_twist : ∀ ϑ, Set.range (S ϑ).twistPlace = (ϑ.Q : Set (FinPlace E)))
    (h_support : ∀ w, (ω ^ (j : ℤ)) w ≠ 1 ↔ w ∈ allowed)
    (M₀ : Modulus E) (h_le : ∀ ϑ, ((S ϑ).levelModulus 2).ideal ≤ M₀.ideal) :
    let M (ϑ : Twist E level) := (S ϑ).levelModulus 2
    let χ (ϑ : Twist E level) := levelChar.twistedPower j ϑ.toTameChar
    let ν (ϑ : Twist E level) :=
      firstFactorChar (ThetaLift.liftChar base levelChar gap ϑ.toTameChar j) t k j
    let ψ (ϑ : Twist E level) := liftResidueChar (M ϑ) ω ϑ.toTameChar j
    let η (i : Option ℤˣ) := i.elim
      (ThetaLift.untwistedLiftChar base levelChar gap j * upsilonU1 ^ (j + (t - 11 * m - 1) / 2))
      (fun s : ℤˣ ↦ (upsilonU1 ^ signPoint m s)⁻¹ * levelChar ^ ((s : ℤ) * j))
    let z (i : Option ℤˣ) := i.elim (mainPairPoint m k) (signPoint m)
    ∃ (C : ℂ) (c : Twist E level → ℂ), ∀ ϑ,
      (‖c ϑ‖ : ℂ) ^ 2 = C / (∏ i : Option ℤˣ,
        (lValueProd (M ϑ).places (η i * ϑ.toAutChar ^ (i.getD 1 : ℤ))⁻¹ (z i) : ℂ)) ∧
      ∀ (Λ : Matrix (CarrierIndex m) (FirstFactorIndex R m j) M₀.ResidueRing)
        (rows : InfinitePlace E → Fin extra → Fin (2 * m) → FlatIndex m)
        (Y : Matrix (FlatIndex m) (FlatIndex m) E)
        (g : G E (signsWAt number k j)) (rowRep : Gf E (FlatIndex m)),
      let A := constantRows m j (positiveRankAt k j) cols rows Y
      let P := renameRowsCols id ((signedBasisEquiv number m j (positiveRankAt k j) hj h_rank) ∘ inl)
        (stackedDetProd (positiveColumnEquiv number m j (positiveRankAt k j) h_rank) A)
      let P₀ := carrierTracePolynomial
        (paddedMinorProd (paddedNegativeRow m j k (indexOfNumber number (hk.trans_le hkr)))
          (fun h : Fin (positiveRankAt k j) ↦
            paddedPositiveRow m j (positiveRankAt k j) (indexOfNumber number (hk.trans_le hkr)) h)
          (fun τ ↦ card (DetIndex (fun h : Fin (positiveRankAt k j) ↦ cols τ h) extra) +
            card (FirstFactorIndex R m j) + m)
          (fun τ h ↦ cols τ h))
        (carrierClassMinorProduct (m := m) rows Y)
      let W := (padCarrierSpace V m j).sum (stdSpace E (FlatIndex m))
      c ϑ * thirdExchangeLeftSide m j (χ ϑ) (M ϑ) M₀ (Ideal.Quotient.factor (h_le ϑ))
        (ψ ϑ) Λ
        (fun Ψ ↦ thirdExchangeKernel V m j (χ ϑ * carrierChar base m t k gap j) (ν ϑ) (M ϑ) Ψ P g rowRep) =
      ∫ x : G E (1 ⊕ᵥ -1), carrierForm E m x *
        modKernel (signedSpace E (1 ⊕ᵥ -1)) W (upsilonU1 ^ m)
          (carrierChar base m t k gap j) M₀ (traceChar Λ) P₀ x
          (G.sum (G.sum (g, 1), (1, rowRep))) ∂(signedSpace E (1 ⊕ᵥ -1)).quotMeasure := by
  intro M χ ν ψ η z
  let W := (padCarrierSpace V m j).sum (stdSpace E (FlatIndex m))
  let carrier := signedSpace E ((1 : Fin (2 * m) → ℤˣ) ⊕ᵥ (-1 : Fin m → ℤˣ))
  obtain ⟨K₃, -, κ₃, h_exchange⟩ :=
    exists_classSum_eq_thetaIntegral_up_to_scale ((stdSpace E (CarrierIndex m)).sum W)
      (.refl _) carrier (.refl _)
      (positiveColumnEquiv number m j (positiveRankAt k j) h_rank)
      (signedBasisEquiv number m j (positiveRankAt k j) hj h_rank)
      (padSigns_eq_blockSigns_signedBasisEquiv number hk hkr hj h_rank) h_card h_large
      (fun τ ↦ DetIndex (fun h : Fin (positiveRankAt k j) ↦ cols τ h) extra)
  have h_tame (ϑ : Twist E level) : IsTameFor (M ϑ) (χ ϑ) 0 (ψ ϑ) :=
    isTameFor_twistedPower_levelModulus j ϑ (S ϑ) (h_chosen ϑ) (h_twist ϑ) 2 hχ h_support
  obtain ⟨C₁₂, c₁₂, hc₁₂⟩ := ThetaLift.Rows.exists_carrierClassSumFactor hm M χ ψ h_tame
  have h_exchange_at (ϑ : Twist E level) :=
    h_exchange (by
      simpa only [Fintype.card_fin] using
        isTameFor_mul_carrierChar_of_detCount m t k gap j (h_tame ϑ) h_base
          (fun τ ↦ rfl) h_count)
  choose ζ₃ hζ₃ hζ₃_norm h_third using h_exchange_at
  let N : ℕ := card (GL (CarrierIndex m) M₀.ResidueRing)
  refine ⟨((‖κ₃‖ ^ 2 / K₃ : ℝ) : ℂ) * ((C₁₂ : ℂ) / N ^ 2),
    fun ϑ ↦ thirdExchangeFactor N κ₃ (ζ₃ ϑ) (c₁₂ ϑ), fun ϑ ↦ ⟨?_, ?_⟩⟩
  · exact norm_thirdExchangeFactor_sq (M ϑ).places base levelChar ϑ.toTameChar m t k gap j hm ht
      h_t_rank N κ₃ (ζ₃ ϑ) (c₁₂ ϑ) K₃ C₁₂ (hc₁₂ ϑ).1 (hζ₃_norm ϑ)
  · intro Λ rows Y g rowRep A P P₀ W'
    have h_rapid := (carrierForm_mem_rapidOfLevel_and_isAdelicHol hm (h_tame ϑ)).1 1
    have hγ := carrierChar_hasWeight (w := fun τ ↦ w₀ τ + j * gap) m t k gap j h_base (fun τ ↦ rfl)
    change κ₃ / ζ₃ ϑ * (c₁₂ ϑ / N) * _ = _
    refine div_card_mul_stdClassSum_eq_integral_traceChar (𝔪 := M₀) (𝔪' := M ϑ)
      (a := upsilonU1 ^ m) (g := G.sum (G.sum (g, 1), (1, rowRep))) carrier W'
      (h_tame ϑ).1 (h_le ϑ) hγ h_rapid (hc₁₂ ϑ).2 Λ
      (K := fun Ψ ↦ thirdExchangeKernel V m j (χ ϑ * carrierChar base m t k gap j)
        (ν ϑ) (M ϑ) Ψ P g rowRep) fun Φ Ψ hΦΨ h' ↦ ?_
    rw [← signedBlockDeterminantPoly_constantRows number hk hkr hj h_rank cols rows Y,
      eq_div_of_mul_eq'' (firstFactorLiftChar_mul_upsilonU1_pow base levelChar ϑ.toTameChar m t k gap j)]
    exact h_third ϑ A hΦΨ (ν ϑ) _

open Fintype Rows WeilData Sum Function MeasureTheory in
/-- The carrier integral is a scalar multiple of the theta class sum at the
level fixing the rows of its trace datum. -/
lemma exists_carrierIntegral_eq_mul_stdClassSum_of_targetParameter
    {E R : Type} [Field E] [CMType E] [WeilData E] [Fintype R] [DecidableEq R]
    {level r m j k t gap halfGap : ℕ} [NeZero m]
    (number : R ≃ Fin r) (V : Space E R (signsWAt number k j))
    (hk : 0 < k) (hkr : k ≤ r) (hj₀ : 0 < j) (hj : j ≤ m)
    (h_dim : r + 1 = k + m)
    (hm : Even m) (hk_even : Even k) (ht : Odd t) (h_t_rank : 11 * m + 1 ≤ t)
    (cols : InfinitePlace E → ℕ → ℕ) (weight w₀ : InfinitePlace E → ℕ)
    (h_cols : cols = fun τ i ↦
      (targetParameterAt k (weight τ) halfGap (i - 1) -
        (targetParameterAt k (weight τ) halfGap i ⊔ ((t : ℤ) / 2 - liftWeightAt (weight τ) halfGap j)) - 1).toNat)
    (h_count : ∀ τ, card (DetIndex (fun h : Fin (positiveRankAt k j) ↦ cols τ h)
      (halfGap - (t + 1) / 2)) + firstFactorCharExp t k j = w₀ τ + j * gap)
    (base levelChar : AutChar E) (h_base : base.HasWeight (fun τ ↦ -(w₀ τ : ℤ)) 1)
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ} (hχ : levelChar.HasWeight 0 ω)
    (S : Twist E level → LevelPlaces E) [∀ ϑ, Nonempty (S ϑ).ChosenIndex]
    {allowed : Set (FinPlace E)} (h_chosen : ∀ ϑ, Set.range (S ϑ).chosenPlace = allowed)
    (h_twist : ∀ ϑ, Set.range (S ϑ).twistPlace = (ϑ.Q : Set (FinPlace E)))
    (h_support : ∀ w, (ω ^ (j : ℤ)) w ≠ 1 ↔ w ∈ allowed)
    (M₀ : Modulus E) (h_le : ∀ ϑ, ((S ϑ).levelModulus 2).ideal ≤ M₀.ideal)
    (ϑ : Twist E level)
    (Λ : Matrix (CarrierIndex m) (FirstFactorIndex R m j) M₀.ResidueRing)
    (rows : InfinitePlace E → Fin (halfGap - (t + 1) / 2) → Fin (2 * m) → FlatIndex m)
    (Y : Matrix (FlatIndex m) (FlatIndex m) E) (rowRep : Gf E (FlatIndex m)) :
    let M := (S ϑ).levelModulus 2
    let reduce := Ideal.Quotient.factor (h_le ϑ)
    let χ := levelChar.twistedPower j ϑ.toTameChar
    let ν := firstFactorChar (ThetaLift.liftChar base levelChar gap ϑ.toTameChar j) t k j
    let ψ := liftResidueChar M ω ϑ.toTameChar j
    let rank : r + j = positiveRankAt k j + m := by
      unfold positiveRankAt
      omega
    let order := positiveColumnEquiv number m j (positiveRankAt k j) rank
    let labels (a : R) := if signsWAt number k j a = 1 then (number a : ℕ) else r - 1 - number a
    let A := constantRows m j (positiveRankAt k j) cols rows Y
    let P₀ := carrierTracePolynomial
      (paddedMinorProd (paddedNegativeRow m j k (indexOfNumber number (hk.trans_le hkr)))
        (fun h : Fin (positiveRankAt k j) ↦
          paddedPositiveRow m j (positiveRankAt k j) (indexOfNumber number (hk.trans_le hkr)) h)
        (fun τ ↦ card (DetIndex (fun h : Fin (positiveRankAt k j) ↦ cols τ h)
          (halfGap - (t + 1) / 2)) + card (FirstFactorIndex R m j) + m)
        (fun τ h ↦ cols τ h))
      (carrierClassMinorProduct (m := m) rows Y)
    let W := (padCarrierSpace V m j).sum (stdSpace E (FlatIndex m))
    ∃ c : ℂ, ∀ g : G E (signsWAt number k j),
      (∫ x : G E (1 ⊕ᵥ -1), carrierForm E m x *
        modKernel (signedSpace E (1 ⊕ᵥ -1)) W (upsilonU1 ^ m)
          (carrierChar base m t k gap j) M₀ (traceChar Λ) P₀ x
          (G.sum (G.sum (g, 1), (1, rowRep))) ∂(signedSpace E (1 ⊕ᵥ -1)).quotMeasure) =
      c * stdClassSum (M.levelOfSubgroup (rowStabilizer reduce Λ (.trans .inl .inl)))
        (fun h ↦ modKernelStdSpace V (upsilonU1 ^ negCount (signsWAt number k j)) ν M
          (columnDatum ψ reduce Λ (.trans .inl .inl))
          (letterPoly (signsWAt number k j) labels 1 cols
            (leftSideSeries m j M M₀ reduce ν χ Λ rowRep (stackedDetProdCoords cols order A) h)) g h) := by
  intro M reduce χ ν ψ rank order labels A P₀ W
  have h_size : card R = r := (card_congr number).trans (card_fin r)
  have h_first := card_firstFactorIndex (R := R) hj
  have h_card : card (FirstFactorIndex R m j) = card (CarrierIndex m) + 2 * mainPairPoint m k := by
    simp only [h_first, h_size, card_sum, card_fin, mainPairPoint]
    have h_m := Nat.even_iff.mp hm
    have h_k := Nat.even_iff.mp hk_even
    omega
  have h_large : 2 * card (Fin m) + 2 ≤ card (CarrierIndex m ⊕ FirstFactorIndex R m j) := by
    simp only [card_sum, card_fin, h_first]
    omega
  obtain ⟨_, c, hc⟩ := exists_mul_thirdExchangeLeftSide_eq_carrierIntegral
    number V hk hkr hj rank hm ht h_t_rank h_card h_large cols w₀ h_count
    base levelChar h_base hχ S h_chosen h_twist h_support M₀ h_le
  let σ := signedBasisEquiv number m j (positiveRankAt k j) hj rank
  let pick : Fin (positiveRankAt k j) → R := indexOfNumber number (hk.trans_le hkr) ∘ Fin.val
  have h_rename : (regroupEquiv R m j).symm ∘ σ ∘ inl =
      (inl ∘ pick ⊕ᵥ (inr ∘ inr)) := by
    funext x
    rcases x with q | a <;> simp [σ, pick, signedBasisEquiv_coe_regroup number hk hkr hj rank]
  have h_number (q : Fin (positiveRankAt k j)) (a : R) :
      signsWAt number k j a = 1 ∧ labels a = q ↔ a = pick q := by
    have hq : (q : ℕ) < r := by have := q.isLt; omega
    have h_pick : (number (pick q) : ℕ) = q := by
      have h_le : (q : ℕ) ≤ r - 1 := by omega
      simp [pick, indexOfNumber, indexOfCappedNumber, min_eq_left h_le]
    constructor
    · rintro ⟨hs, ha⟩
      have hq' : (number a : ℕ) = q := by simpa only [labels, ite_eq_left hs] using ha
      exact number.injective (Fin.ext (hq'.trans h_pick.symm))
    · rintro rfl
      have hs : signsWAt number k j (pick q) = 1 := by
        simp [signsWAt, h_pick, not_le_of_gt q.isLt]
      exact ⟨hs, by simpa only [labels, ite_eq_left hs] using h_pick⟩
  have h_neg : negCount (signsWAt number k j) + j = m := by
    rw [negCount_signsWAt_of_rank_add_one number h_dim hj₀ hj, Nat.sub_add_cancel hj]
  have h_rank : positiveRankAt k j < card (FirstFactorIndex R m j) := by
    rw [h_first, h_size]
    omega
  have h_tame : IsTameFor M χ 0 ψ :=
    isTameFor_twistedPower_levelModulus j ϑ (S ϑ) (h_chosen ϑ) (h_twist ϑ) 2 hχ h_support
  have h_carrier := isTameFor_mul_carrierChar_of_detCount m t k gap j h_tame h_base (fun _ ↦ rfl) h_count
  have h_char : ν * upsilonU1 ^ m = χ * carrierChar base m t k gap j :=
    firstFactorLiftChar_mul_upsilonU1_pow base levelChar ϑ.toTameChar m t k gap j
  refine ⟨c ϑ, fun g ↦ ?_⟩
  have h_class := thirdExchangeLeftSide_eq_classSum_of_targetParameter
    V χ ν M M₀ reduce ψ Λ Λ (Matrix.one_mul Λ) rowRep weight rows Y order σ hk hj₀ ht
    (by omega) h_rank h_neg (padSigns_eq_blockSigns_signedBasisEquiv number hk hkr hj rank)
    labels pick h_number h_rename cols h_cols g
    (by simpa only [h_char, card_fin] using h_carrier)
  rw [h_char] at h_class
  have h_integral := (hc ϑ).2 Λ rows Y g rowRep
  exact h_integral.symm.trans (congrArg (c ϑ * ·) h_class)

open Fintype Rows WeilData Sum Function MeasureTheory in
/-- Multiplication by the carrier integral preserves rapid forms at the principal
level generated by the exchange modulus. -/
lemma mul_carrierIntegral_mem_rapidOfLevel_of_targetParameter
    {E R : Type} [Field E] [CMType E] [WeilData E] [Fintype R] [DecidableEq R]
    {level r m j k t gap halfGap : ℕ} [NeZero m]
    (number : R ≃ Fin r) (V : Space E R (signsWAt number k j))
    (hk : 0 < k) (hkr : k ≤ r) (hj₀ : 0 < j) (hj : j ≤ m)
    (h_dim : r + 1 = k + m)
    (hm : Even m) (hk_even : Even k) (ht : Odd t) (h_t_rank : 11 * m + 1 ≤ t)
    (cols : InfinitePlace E → ℕ → ℕ) (weight w₀ : InfinitePlace E → ℕ)
    (h_cols : cols = fun τ i ↦
      (targetParameterAt k (weight τ) halfGap (i - 1) -
        (targetParameterAt k (weight τ) halfGap i ⊔ ((t : ℤ) / 2 - liftWeightAt (weight τ) halfGap j)) - 1).toNat)
    (h_count : ∀ τ, card (DetIndex (fun h : Fin (positiveRankAt k j) ↦ cols τ h)
      (halfGap - (t + 1) / 2)) + firstFactorCharExp t k j = w₀ τ + j * gap)
    (base levelChar : AutChar E) (h_base : base.HasWeight (fun τ ↦ -(w₀ τ : ℤ)) 1)
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ} (hχ : levelChar.HasWeight 0 ω)
    (S : Twist E level → LevelPlaces E) [∀ ϑ, Nonempty (S ϑ).ChosenIndex]
    {allowed : Set (FinPlace E)} (h_chosen : ∀ ϑ, Set.range (S ϑ).chosenPlace = allowed)
    (h_twist : ∀ ϑ, Set.range (S ϑ).twistPlace = (ϑ.Q : Set (FinPlace E)))
    (h_support : ∀ w, (ω ^ (j : ℤ)) w ≠ 1 ↔ w ∈ allowed)
    (M₀ : Modulus E) (h_le : ∀ ϑ, ((S ϑ).levelModulus 2).ideal ≤ M₀.ideal)
    (ϑ : Twist E level)
    (Λ : Matrix (CarrierIndex m) (FirstFactorIndex R m j) M₀.ResidueRing)
    (rows : InfinitePlace E → Fin (halfGap - (t + 1) / 2) → Fin (2 * m) → FlatIndex m)
    (Y : Matrix (FlatIndex m) (FlatIndex m) E) (rowRep : Gf E (FlatIndex m))
    {N : NumberField.RingOfIntegers E} (h_modulus : ((S ϑ).levelModulus 2).ideal = Ideal.span {N})
    (F : G E (signsWAt number k j) → ℂ) (h_F : F ∈ rapidOfLevel V N) :
    let P₀ := carrierTracePolynomial
      (paddedMinorProd (paddedNegativeRow m j k (indexOfNumber number (hk.trans_le hkr)))
        (fun h : Fin (positiveRankAt k j) ↦
          paddedPositiveRow m j (positiveRankAt k j) (indexOfNumber number (hk.trans_le hkr)) h)
        (fun τ ↦ card (DetIndex (fun h : Fin (positiveRankAt k j) ↦ cols τ h)
          (halfGap - (t + 1) / 2)) + card (FirstFactorIndex R m j) + m)
        (fun τ h ↦ cols τ h))
      (carrierClassMinorProduct (m := m) rows Y)
    let W := (padCarrierSpace V m j).sum (stdSpace E (FlatIndex m))
    (F * fun g ↦ ∫ x : G E (1 ⊕ᵥ -1), carrierForm E m x *
        modKernel (signedSpace E (1 ⊕ᵥ -1)) W (upsilonU1 ^ m)
          (carrierChar base m t k gap j) M₀ (traceChar Λ) P₀ x
          (G.sum (G.sum (g, 1), (1, rowRep))) ∂(signedSpace E (1 ⊕ᵥ -1)).quotMeasure) ∈ rapidOfLevel V N := by
  intro P₀ W
  let M := (S ϑ).levelModulus 2
  let ν := firstFactorChar (ThetaLift.liftChar base levelChar gap ϑ.toTameChar j) t k j
  let ψ := ThetaLift.liftTamePart ω ϑ.toTameChar j
  let : ν.HasWeight _ ψ := firstFactorChar_liftChar_hasWeight h_base hχ gap t k j ϑ.toTameChar
  have h_tame (w : FinPlace E) (hw : w ∉ M.places) : ψ w = 1 := by
    have h_chosen' : w ∉ allowed := by
      rintro h
      rw [← h_chosen ϑ] at h
      obtain ⟨i, rfl⟩ := h
      exact hw (Weil.Rows.places_levelModulus.ge ⟨.inl i, rfl⟩)
    have h_twist' : w ∉ ϑ.toTameChar.Q := by
      rintro h
      have h_mem : w ∈ Set.range (S ϑ).twistPlace := (h_twist ϑ).ge h
      obtain ⟨i, rfl⟩ := h_mem
      exact hw (Weil.Rows.places_levelModulus.ge ⟨.inr i, rfl⟩)
    have h_local : (ω ^ (j : ℤ)) w = 1 := by
      by_contra h
      exact h_chosen' ((h_support w).1 h)
    simpa only [ψ, ThetaLift.liftTamePart_eq, Pi.mul_apply, h_local, one_mul] using
      ϑ.toTameChar.tamePart_eq_one w h_twist'
  obtain ⟨c, h_period⟩ := exists_carrierIntegral_eq_mul_stdClassSum_of_targetParameter
    number V hk hkr hj₀ hj h_dim hm hk_even ht h_t_rank cols weight w₀ h_cols h_count
    base levelChar h_base hχ S h_chosen h_twist h_support M₀ h_le ϑ Λ rows Y rowRep
  rw [funext h_period]
  exact ThetaLift.Rows.mul_scalar_stdClassSum_modKernelStdSpace_mem_rapidOfLevel (ω := ψ)
    V (upsilonU1 ^ negCount (signsWAt number k j)) ν M h_modulus h_tame h_F _ _ _ c

open Fintype Rows WeilData Sum Function MeasureTheory Finset in
/-- The carrier integral is holomorphic of the staircase weight of its
positive columns at every infinite place. -/
lemma isAdelicHol_carrierIntegral_of_targetParameter
    {E R : Type} [Field E] [CMType E] [WeilData E] [Fintype R] [DecidableEq R]
    {level r m j k t gap halfGap : ℕ} [NeZero m]
    (number : R ≃ Fin r) (V : Space E R (signsWAt number k j))
    (hk : 0 < k) (hkr : k ≤ r) (hj₀ : 0 < j) (hj : j ≤ m)
    (h_dim : r + 1 = k + m)
    (hm : Even m) (hk_even : Even k) (ht : Odd t) (h_t_rank : 11 * m + 1 ≤ t)
    (cols : InfinitePlace E → ℕ → ℕ) (weight w₀ : InfinitePlace E → ℕ)
    (h_cols : cols = fun τ i ↦
      (targetParameterAt k (weight τ) halfGap (i - 1) -
        (targetParameterAt k (weight τ) halfGap i ⊔ ((t : ℤ) / 2 - liftWeightAt (weight τ) halfGap j)) - 1).toNat)
    (h_count : ∀ τ, card (DetIndex (fun h : Fin (positiveRankAt k j) ↦ cols τ h)
      (halfGap - (t + 1) / 2)) + firstFactorCharExp t k j = w₀ τ + j * gap)
    (base levelChar : AutChar E) (h_base : base.HasWeight (fun τ ↦ -(w₀ τ : ℤ)) 1)
    {ω : (w : FinPlace E) → MulChar (ResField w) ℂ} (hχ : levelChar.HasWeight 0 ω)
    (S : Twist E level → LevelPlaces E) [∀ ϑ, Nonempty (S ϑ).ChosenIndex]
    {allowed : Set (FinPlace E)} (h_chosen : ∀ ϑ, Set.range (S ϑ).chosenPlace = allowed)
    (h_twist : ∀ ϑ, Set.range (S ϑ).twistPlace = (ϑ.Q : Set (FinPlace E)))
    (h_support : ∀ w, (ω ^ (j : ℤ)) w ≠ 1 ↔ w ∈ allowed)
    (M₀ : Modulus E) (h_le : ∀ ϑ, ((S ϑ).levelModulus 2).ideal ≤ M₀.ideal)
    (ϑ : Twist E level)
    (Λ : Matrix (CarrierIndex m) (FirstFactorIndex R m j) M₀.ResidueRing)
    (rows : InfinitePlace E → Fin (halfGap - (t + 1) / 2) → Fin (2 * m) → FlatIndex m)
    (Y : Matrix (FlatIndex m) (FlatIndex m) E) (rowRep : Gf E (FlatIndex m))
    {l : R → ℤ} :
    let labels (a : R) := if signsWAt number k j a = 1 then (number a : ℕ) else r - 1 - number a
    let signs := signsWAt number k j
    let O := positiveFirstOrder signs labels
    let P₀ := carrierTracePolynomial
      (paddedMinorProd (paddedNegativeRow m j k (indexOfNumber number (hk.trans_le hkr)))
        (fun h : Fin (positiveRankAt k j) ↦
          paddedPositiveRow m j (positiveRankAt k j) (indexOfNumber number (hk.trans_le hkr)) h)
        (fun τ ↦ card (DetIndex (fun h : Fin (positiveRankAt k j) ↦ cols τ h)
          (halfGap - (t + 1) / 2)) + card (FirstFactorIndex R m j) + m)
        (fun τ h ↦ cols τ h))
      (carrierClassMinorProduct (m := m) rows Y)
    let W := (padCarrierSpace V m j).sum (stdSpace E (FlatIndex m))
    IsPosFirstOrder signs O →
    (∀ a b : R, signs a = signs b → O a < O b → l a < l b) →
    l.Injective →
    (∀ a : R, labels a = #{b : R | signs b = signs a ∧ signs a * l a < signs a * l b}) →
    (∀ (τ : InfinitePlace E) (i : ℕ), card {a : R // signs a = 1} < i → cols τ i = 0) →
    IsAdelicHol O (fun τ ↦ staircaseWeight (FirstFactorIndex R m j) signs labels
      (Pi.single 1 (cols τ)) (-((firstFactorCharExp t k j : ℤ) + -((w₀ τ + j * gap : ℕ) : ℤ))))
      (fun g ↦ ∫ x : G E (1 ⊕ᵥ -1), carrierForm E m x *
        modKernel (signedSpace E (1 ⊕ᵥ -1)) W (upsilonU1 ^ m)
          (carrierChar base m t k gap j) M₀ (traceChar Λ) P₀ x
          (G.sum (G.sum (g, 1), (1, rowRep))) ∂(signedSpace E (1 ⊕ᵥ -1)).quotMeasure) := by
  intro labels signs O P₀ W h_order hl h_inj h_number h_cols_zero
  let ν := firstFactorChar (ThetaLift.liftChar base levelChar gap ϑ.toTameChar j) t k j
  let : ν.HasWeight _ _ := firstFactorChar_liftChar_hasWeight h_base hχ gap t k j ϑ.toTameChar
  obtain ⟨c, h_period⟩ := exists_carrierIntegral_eq_mul_stdClassSum_of_targetParameter
    number V hk hkr hj₀ hj h_dim hm hk_even ht h_t_rank cols weight w₀ h_cols h_count
    base levelChar h_base hχ S h_chosen h_twist h_support M₀ h_le ϑ Λ rows Y rowRep
  rw [funext h_period]
  exact ThetaLift.Rows.isAdelicHol_mul_stdClassSum_modKernelStdSpace
    V ν h_order hl h_inj h_number h_cols_zero _ _ _ _ c

end Exchange

namespace New.Data

/-!
## The third exchange

The exchange identity for the spaces `W = E^{3m} ⊕ W'`, `V″` and `S`, summed over the classes of
`E^{3m}`, equates a double class sum of kernels with the function `𝖥_i = traceDatumCarrierPeriod j i`, up to a
number whose modulus depends on the twist only through Hecke values and norms. Here `V″` is the
standard definite space on `(FirstFactorIndex D.RowIndex D.m j)`. The characters are `χ' = twistedChiMPow ϑ j`,
`ν″ = firstFactorChar (D.liftChar ϑ j) D.t D.k j` and `ν♭ υ ^ m = carrierChar D.chiZero D.m D.t D.k D.gap j`, where `ν♭ = ν″ / χ'` does not depend on
the twist.

The datum of the left side becomes a product at a smaller level. This is stated for rows `w` modulo
`ϖ²` of which the rows of `Λ` are combinations. For the rows of `Λ` stacked above `ϖ • 1`, the
level `rowFixingLevel` is `J_Λ` and `columnDatum` is the datum `Ψ_Λ` on `W_j`.
-/


section LineIdentity

open Function Fintype Matrix Rows WeilData Sum Additive Exchange
variable {P : Parameters} {D : Data P}

open NumberField (InfinitePlace)

variable (ϑ : (ClassField.Twist D.E (D.M * D.N))) (j : D.LiftIndex)

/-- The theta kernel of `(W, V″)` in the third exchange: `W = E^{3m} ⊕ W'`, and `V″` is the standard
definite space on `(FirstFactorIndex D.RowIndex D.m j)`. The characters are `twistedChiMPow ϑ j * carrierChar D.chiZero D.m D.t D.k D.gap j` and
`ν″ = firstFactorChar (D.liftChar ϑ j) D.t D.k j`, the character of the `j`-th lift times a power of υ; here
`carrierChar D.chiZero D.m D.t D.k D.gap j` is `ν″ υ ^ m / twistedChiMPow ϑ j`, which is free of the twist. The datum is `Ψ`,
and the polynomial is `stackedDetProd` of the constant rows `constantRows` of `i`, read through the
bijection `(Exchange.positiveColumnEquiv D.basisNumber D.m j (D.posRank j) (rowRank_add_stage_eq_posRank_add_chainLength j))` between its column indices and the positive part of the basis. It is taken at
the point `(h', g, 1, 1, h♭)` of `U(W)` and the point `h` of `U(V″)`. -/
def thirdExchangeKernel (bases : (Exchange.ShortRowBases D.m D.piM)) (i : (Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2))) (g : UnitaryGroups.G D.E (D.signsW j))
    (Ψ : Matrix (FirstFactorIndex D.RowIndex D.m j) ((CarrierIndex D.m) ⊕ (FirstFactorIndex D.RowIndex D.m j))
      (D.twistModulus ϑ 2).ResidueRing → ℂ)
    (h' : Gf D.E (CarrierIndex D.m)) (h : Gf D.E (FirstFactorIndex D.RowIndex D.m j)) : ℂ :=
  Exchange.thirdExchangeKernel (D.spaceW j) D.m j
    (ClassField.AutChar.twistedPower D.chiM j ϑ.toTameChar *
      carrierChar D.chiZero D.m D.t D.k D.gap j)
    (firstFactorChar (ThetaLift.liftChar D.chiZero D.chiM D.gap ϑ.toTameChar j) D.t D.k j)
    (D.twistModulus ϑ 2) Ψ
    (renameRowsCols id ((signedBasisEquiv D.basisNumber D.m j (D.posRank j) j.2.2
        (rowRank_add_stage_eq_posRank_add_chainLength D.r D.k D.m j D.r_add_one D.k_pos)) ∘ inl)
      (stackedDetProd ((Exchange.positiveColumnEquiv D.basisNumber D.m j (D.posRank j) (Exchange.rowRank_add_stage_eq_posRank_add_chainLength D.r D.k D.m j D.r_add_one D.k_pos))) (Exchange.constantRows D.m j (D.posRank j) (untwistedDescentPair j).colsPlus (Exchange.RowChoice.rows i.rowChoice) (UnitaryGroups.Space.classBasisRows bases i.rowChoice.1))))
    g i.rowChoice.classRep h' h

/-- The left side of the third exchange: the class sum over `U(V″)` of the kernel with the datum
`(x' x″) ↦ χ' (det x″) ψ^inv_Λ (x″⁻¹ x')`, summed over the classes `h'` of `E^{3m}` against the
coefficients `carrierCoeff` at `h'`. -/
def thirdExchangeLeftSide (bases : (Exchange.ShortRowBases D.m D.piM)) (i : (Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2))) (g : UnitaryGroups.G D.E (D.signsW j)) : ℂ :=
  Exchange.thirdExchangeLeftSide D.m j
    (ClassField.AutChar.twistedPower D.chiM j ϑ.toTameChar)
    (D.twistModulus ϑ 2) (D.untwistedModulus 2)
    (New.Rows.reduceToChosenModulusSq (S := D.levelPlaces ϑ.toTameChar))
    (liftResidueChar (D.twistModulus ϑ 2) D.chiMLocal ϑ.toTameChar j)
    i.matrix (thirdExchangeKernel (bases := bases) ϑ j i g)

/-- The third exchange gives `c ϑ * thirdExchangeLeftSide ϑ j i g = traceDatumCarrierPeriod j i g`
for every `i` and `g`, with `‖c ϑ‖ ^ 2 = C / heckeValueProd j ϑ` for a common `C`. The denominator is
the product over the three
pairs `(ν, z)` of `exchangePair j` of the squared `L`-values at `1, …, z` of `(ν ϑ ^ (± 1))⁻¹`,
without the factors at the chosen places and `ϑ.Q`, and of powers of the norms of these places.
Here `i` ranges over `ChoiceIndex j` and `g` over the adelic unitary group of `W_j = D.spaceW j`.
The right-hand side is the integral of `carrierForm` against a theta kernel.
Formerly `exists_mul_thirdExchangeLeftSide_eq_choiceFn`. -/
lemma exists_mul_thirdExchangeLeftSide_eq_traceDatumCarrierPeriod (bases : (Exchange.ShortRowBases D.m D.piM)) : ∃ (C : ℂ) (c : (ClassField.Twist D.E (D.M * D.N)) → ℂ), ∀ ϑ : (ClassField.Twist D.E (D.M * D.N)),
    ‖c ϑ‖ ^ 2 = C / heckeValueProd j ϑ ∧
    ∀ (i : (Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2))) (g : UnitaryGroups.G D.E (D.signsW j)),
      c ϑ * thirdExchangeLeftSide (bases := bases) ϑ j i g = traceDatumCarrierPeriod (bases := bases) j i g := by
  have h_card : card (FirstFactorIndex D.RowIndex D.m j) = card (CarrierIndex D.m) + 2 * mainPairPoint D.m D.k := by
    simp [↓card_rowIndex]
    grind [mainPairPoint]
  have h_large : 2 * card (Fin D.m) + 2 ≤ card ((CarrierIndex D.m) ⊕ (FirstFactorIndex D.RowIndex D.m j)) := by
    grind [card_sum, card_fin]
  have h_t_rank : 11 * D.m + 1 ≤ D.t := by
    have hmk := D.hundred_mul_m_le_k
    have hkr := D.k_le_r
    have hrt := D.r_add_six_le_t
    omega
  obtain ⟨C, c, hc⟩ := Exchange.exists_mul_thirdExchangeLeftSide_eq_carrierIntegral
    (extra := D.reducedHalfGap) (t := D.t) (gap := D.gap) D.basisNumber (D.spaceW j)
    D.k_pos D.k_le_r j.2.2 (rowRank_add_stage_eq_posRank_add_chainLength D.r D.k D.m j D.r_add_one D.k_pos)
    D.m_even D.t_odd h_t_rank h_card h_large (untwistedDescentPair j).colsPlus (D.liftWeight 0)
    (fun τ ↦ by simpa only [← D.liftWeight_add 0, Nat.zero_add] using card_detIndex_add_firstFactorCharExp j τ)
    D.chiZero D.chiM D.chiZero_hasWeight D.chiM_hasWeight
    (fun ϑ ↦ D.levelPlaces ϑ.toTameChar) (fun _ ↦ FinPlace.range_ofAbovePrimeDividing D.piM_mul_star)
    (fun _ ↦ Subtype.range_coe) (D.chiMLocal_zpow_ne_one_iff_isChosen j (by grind) (by grind))
    (D.untwistedModulus 2) (fun _ ↦ levelModulus_ideal_le)
  refine ⟨C, c, fun ϑ ↦ ⟨?_, fun i g ↦ ?_⟩⟩
  · have h_norm := (hc ϑ).1
    dsimp only at h_norm
    conv at h_norm =>
      rhs
      rw [places_twistModulus]
    exact h_norm
  · exact (hc ϑ).2 i.matrix i.rowChoice.rows
      (UnitaryGroups.Space.classBasisRows bases i.rowChoice.1) g i.rowChoice.classRep

/-- If `u * w` is the matrix `Λ` of `i`, the left side of the third exchange is the theta
series `kernelClassSum` on `U(W_j)`: the class sum, at the level cut out by the rows `w`, of kernels
with the vectors `leftSideSeries ϑ j i h`. -/
lemma thirdExchangeLeftSide_eq_kernelClassSum (bases : (Exchange.ShortRowBases D.m D.piM)) {a : Type} [Fintype a]
    {w : Matrix a (FirstFactorIndex D.RowIndex D.m j) (D.untwistedModulus 2).ResidueRing} {i : (Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2))}
    {u : Matrix (CarrierIndex D.m) a (D.untwistedModulus 2).ResidueRing} (hw : u * w = i.matrix)
    (g : UnitaryGroups.G D.E (D.signsW j)) :
    thirdExchangeLeftSide (bases := bases) ϑ j i g =
      kernelClassSum (D.descentPair ϑ j)
        (firstFactorChar (ThetaLift.liftChar D.chiZero D.chiM D.gap ϑ.toTameChar j) D.t D.k j) w
      (.trans .inl .inl)
      ((Exchange.leftSideSeries (n := D.RowIndex) D.m j
           (D.twistModulus ϑ 2) (D.untwistedModulus 2)
           (New.Rows.reduceToChosenModulusSq (S := D.levelPlaces ϑ))
           (Exchange.firstFactorChar (ThetaLift.liftChar D.chiZero D.chiM D.gap ϑ.toTameChar j) D.t D.k j)
           (ClassField.AutChar.twistedPower D.chiM j ϑ.toTameChar) (Exchange.ChoiceIndex.matrix i)
           (Exchange.RowChoice.classRep (Exchange.ChoiceIndex.rowChoice i))
           (Exchange.stackedDetProdCoords (untwistedDescentPair j).colsPlus
             (Exchange.positiveColumnEquiv D.basisNumber D.m j (D.posRank j)
               (Exchange.rowRank_add_stage_eq_posRank_add_chainLength D.r D.k D.m j D.r_add_one D.k_pos))
             (Exchange.constantRows D.m j (D.posRank j) (untwistedDescentPair j).colsPlus
               (Exchange.RowChoice.rows (Exchange.ChoiceIndex.rowChoice i)) (UnitaryGroups.Space.classBasisRows bases (Prod.fst (Exchange.ChoiceIndex.rowChoice i))))))) g := by
  let σ := signedBasisEquiv D.basisNumber D.m j (D.posRank j) j.2.2
    (rowRank_add_stage_eq_posRank_add_chainLength D.r D.k D.m j D.r_add_one D.k_pos)
  let order := positiveColumnEquiv D.basisNumber D.m j (D.posRank j)
    (rowRank_add_stage_eq_posRank_add_chainLength D.r D.k D.m j D.r_add_one D.k_pos)
  let pick := indexOfNumber D.basisNumber (D.k_pos.trans_le D.k_le_r) ∘
    (Fin.val : Fin (D.posRank j) → ℕ)
  have h_cols : (untwistedDescentPair j).colsPlus = fun τ h ↦
      (targetParameterAt D.k (D.weight τ) D.halfGap (h - 1) -
        (targetParameterAt D.k (D.weight τ) D.halfGap h ⊔
          ((D.t : ℤ) / 2 - liftWeightAt (D.weight τ) D.halfGap j)) - 1).toNat := by
    funext τ h
    simp only [untwistedDescentPair, descentPair, Data.liftWeight, sub_eq_add_neg]
  have h_rank : D.posRank j < card (FirstFactorIndex D.RowIndex D.m j) := by
    rw [Exchange.card_firstFactorIndex j.property.2, D.card_rowIndex]
    have h_rank := D.r_add_one
    have h_stage := j.property.2
    change D.k + (j : ℕ) - 1 < D.r + 9 * D.m + 1
    omega
  have h_neg := DiscreteSeries.negCount_signsWAt_of_rank_add_one
    D.basisNumber D.r_add_one j.property.1 j.property.2
  have h_sign := padSigns_eq_blockSigns_signedBasisEquiv D.basisNumber D.k_pos D.k_le_r j.2.2
    (rowRank_add_stage_eq_posRank_add_chainLength D.r D.k D.m j D.r_add_one D.k_pos)
  have h_rename : (regroupEquiv D.RowIndex D.m j).symm ∘ σ ∘ inl =
      (inl ∘ pick ⊕ᵥ (inr ∘ inr)) := by
    funext x
    rcases x with q | a <;>
      simp [σ, pick, signedBasisEquiv_coe_regroup D.basisNumber D.k_pos D.k_le_r j.2.2
        (rowRank_add_stage_eq_posRank_add_chainLength D.r D.k D.m j D.r_add_one D.k_pos)]
  have h_number (q : Fin (D.posRank j)) (a : D.RowIndex) :
      D.signsW j a = 1 ∧ (untwistedDescentPair j).numbering a = q ↔ a = pick q := by
    have h_q : (q : ℕ) < D.k + (j : ℕ) - 1 := q.isLt
    have h_r : (q : ℕ) < D.r := by
      have h_m := j.2.2
      have h_rank := D.r_add_one
      omega
    simp only [pick, Function.comp_apply, untwistedDescentPair, descentPair, ← D.basisNumber_eq_rowBasisNumber]
    grind [indexOfNumber, indexOfCappedNumber, D.basisNumber.eq_symm_apply, signsW, signsWAt]
  have h_tame :=
    Exchange.isTameFor_twistedPower_levelModulus j ϑ (D.levelPlaces ϑ.toTameChar)
      D.range_chosenPlace Subtype.range_coe 2 D.chiM_hasWeight
      (D.chiMLocal_zpow_ne_one_iff_isChosen j (by grind) (by grind))
  have h_a := isTameFor_mul_carrierChar_of_detCount D.m D.t D.k D.gap j h_tame D.chiZero_hasWeight
    (fun τ ↦ by simpa only [Nat.zero_add] using D.liftWeight_add 0 τ j)
    (card_detIndex_add_firstFactorCharExp j)
  rw [← firstFactorLiftChar_mul_upsilonU1_pow D.chiZero D.chiM ϑ.toTameChar D.m D.t D.k D.gap j] at h_a
  have h_class := Exchange.thirdExchangeLeftSide_eq_classSum_of_targetParameter
    (k := D.k) (t := D.t) (halfGap := D.halfGap) (D.spaceW j)
    (ClassField.AutChar.twistedPower D.chiM j ϑ.toTameChar)
    (firstFactorChar (ThetaLift.liftChar D.chiZero D.chiM D.gap ϑ.toTameChar j) D.t D.k j)
    (D.twistModulus ϑ 2) (D.untwistedModulus 2)
    (New.Rows.reduceToChosenModulusSq (S := D.levelPlaces ϑ.toTameChar))
    (liftResidueChar (D.twistModulus ϑ 2) D.chiMLocal ϑ.toTameChar j)
    w i.matrix hw i.rowChoice.classRep D.weight (Exchange.RowChoice.rows i.rowChoice)
    (UnitaryGroups.Space.classBasisRows bases i.rowChoice.1) order σ
    D.k_pos j.property.1 D.t_odd (by have := j.property.2; omega) h_rank
    (by change negCount (signsWAt D.basisNumber D.k j) + j = D.m; rw [h_neg, Nat.sub_add_cancel j.2.2]) h_sign
    (untwistedDescentPair j).numbering pick h_number h_rename (untwistedDescentPair j).colsPlus h_cols g
    (by
      convert h_a using 1
      funext τ
      simp only [Fintype.card_fin]
      exact congrArg (fun N : ℕ ↦ (D.m : ℤ) - N) (Fintype.card_congr (Equiv.refl _)))
  unfold New.Data.thirdExchangeLeftSide New.Data.thirdExchangeKernel kernelClassSum
  rw [← firstFactorLiftChar_mul_upsilonU1_pow D.chiZero D.chiM ϑ.toTameChar D.m D.t D.k D.gap j]
  exact h_class

end LineIdentity

/-!
## Level and holomorphy of 𝖥_i

Conventions: `New.Data.spaceW j` is the space W_j, `New.Data.orderW j` its order with positive
vectors first, `New.Data.conjHolomorphicWeight j` the weight of the parameter −`New.Data.paramW`,
and `New.Data.kernelWeight j` the weight of the complementary theta kernel.
-/

section NaturalFormHolomorphic

open Matrix Rows Function Exchange
open NumberField (InfinitePlace)
variable {P : Parameters} {D : Data P} {j : D.LiftIndex}

/-- A good form `F` on `W_j`, as a function on `U(W_j)`, lies in `ThetaLift.Rows.rapidOfLevel` for every
level `a` divisible by `New.Data.piM`: it is automorphic of level `a` and rapidly decreasing. -/
lemma goodForm_mem_rapidOfLevel (F : D.GoodForm (D.spaceW j))
    {a : NumberField.RingOfIntegers D.E} (ha : D.piM ∣ a) :
    (F : UnitaryGroups.G D.E (D.signsW j) → ℂ) ∈ rapidOfLevel (D.spaceW j) a := by
  obtain ⟨⟨⟨f, hf_form⟩, hf_principal⟩, -⟩ := F
  exact ThetaLift.Rows.mem_rapidOfLevel_of_isCuspKernel
    D.isCuspKernel_typeKernel_paramW hf_form
    (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
    (Space.mem_levelSpace_formRep_iff.1 hf_principal)
    (fun ⟨_, _, hw, _⟩ ↦ hw) ha

/-- For a good form `F` on `W_j`, the product of `F` with the function `traceDatumCarrierPeriod j i` on `U(W_j)`
is automorphic of level `D.piM ^ 2` and rapidly decreasing.
Formerly `mul_choiceFn_mem_rapidOfLevel`. -/
lemma mul_traceDatumCarrierPeriod_mem_rapidOfLevel (bases : (Exchange.ShortRowBases D.m D.piM)) (F : D.GoodForm (D.spaceW j)) (i : (Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2))) :
    (F : UnitaryGroups.G D.E (D.signsW j) → ℂ) * traceDatumCarrierPeriod (bases := bases) j i ∈ rapidOfLevel (D.spaceW j) (D.piM ^ 2) := by
  have h_cols : (untwistedDescentPair j).colsPlus = fun τ h ↦
      (targetParameterAt D.k (D.weight τ) D.halfGap (h - 1) -
        (targetParameterAt D.k (D.weight τ) D.halfGap h ⊔
          ((D.t : ℤ) / 2 - liftWeightAt (D.weight τ) D.halfGap j)) - 1).toNat := by
    funext τ h
    simp only [untwistedDescentPair, descentPair, Data.liftWeight, sub_eq_add_neg]
  have h_t_rank : 11 * D.m + 1 ≤ D.t := by
    have hmk := D.hundred_mul_m_le_k
    have hkr := D.k_le_r
    have hrt := D.r_add_six_le_t
    omega
  let S := D.levelPlaces (1 : ClassField.Twist D.E (D.M * D.N)).toTameChar
  have h_prod := NumberFields.span_singleton_eq_prod_asIdeal S.chosenPlace D.piM_ne_zero
    D.range_chosenPlace (S.apart.injective.comp Sum.inl_injective) D.intValuation_piM
  have h_twist : (∏ i : S.TwistIndex, (S.twistPlace i).asIdeal) = 1 :=
    Finset.prod_eq_one fun i _ ↦ (Finset.notMem_empty _ i.property).elim
  have h_modulus : (S.levelModulus 2).ideal = Ideal.span {D.piM ^ 2} := by
    simp only [LevelPlaces.levelModulus, ite_true, h_twist, mul_one, ← h_prod, Ideal.span_singleton_pow]
  exact Exchange.mul_carrierIntegral_mem_rapidOfLevel_of_targetParameter
    (gap := D.gap) D.basisNumber (D.spaceW j) D.k_pos D.k_le_r j.2.1 j.2.2 D.r_add_one
    D.m_even D.k_even D.t_odd h_t_rank (untwistedDescentPair j).colsPlus D.weight (D.liftWeight 0) h_cols
    (fun τ ↦ by
      rw [← D.liftWeight_add 0, Nat.zero_add]
      exact card_detIndex_add_firstFactorCharExp j τ)
    D.chiZero D.chiM D.chiZero_hasWeight D.chiM_hasWeight
    (fun ϑ ↦ D.levelPlaces ϑ.toTameChar) (fun _ ↦ FinPlace.range_ofAbovePrimeDividing D.piM_mul_star)
    (fun _ ↦ Subtype.range_coe) (D.chiMLocal_zpow_ne_one_iff_isChosen j (by grind) (by grind))
    (D.untwistedModulus 2) (fun _ ↦ levelModulus_ideal_le) 1 i.matrix i.rowChoice.rows
    (UnitaryGroups.Space.classBasisRows bases i.rowChoice.1) i.rowChoice.classRep
    h_modulus (F : UnitaryGroups.G D.E (D.signsW j) → ℂ)
    (goodForm_mem_rapidOfLevel F (dvd_pow_self D.piM two_ne_zero))

/-- The function `traceDatumCarrierPeriod j i` on `U(W_j)` is holomorphic for the order `orderW j`, of weight
`u″ = u - u°`. Here `u = conjHolomorphicWeight j` and `u° = kernelWeight j`.
Formerly `isAdelicHol_choiceFn`. -/
lemma isAdelicHol_traceDatumCarrierPeriod (bases : (Exchange.ShortRowBases D.m D.piM)) (i : (Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2))) :
    IsAdelicHol (orderW j) (conjHolomorphicWeight j - kernelWeight j) (traceDatumCarrierPeriod (bases := bases) j i) := by
  have h_cols : (untwistedDescentPair j).colsPlus = fun τ h ↦
      (targetParameterAt D.k (D.weight τ) D.halfGap (h - 1) -
        (targetParameterAt D.k (D.weight τ) D.halfGap h ⊔
          ((D.t : ℤ) / 2 - liftWeightAt (D.weight τ) D.halfGap j)) - 1).toNat := by
    funext τ h
    simp only [untwistedDescentPair, descentPair, Data.liftWeight, sub_eq_add_neg]
  have h_t_rank : 11 * D.m + 1 ≤ D.t := by
    have hmk := D.hundred_mul_m_le_k
    have hkr := D.k_le_r
    have hrt := D.r_add_six_le_t
    omega
  have h_fit := D.fitsParams_descentPair ClassField.TameChar.one j
  have h_result := Exchange.isAdelicHol_carrierIntegral_of_targetParameter
    (gap := D.gap) D.basisNumber (D.spaceW j) D.k_pos D.k_le_r j.2.1 j.2.2 D.r_add_one
    D.m_even D.k_even D.t_odd h_t_rank (untwistedDescentPair j).colsPlus D.weight (D.liftWeight 0) h_cols
    (fun τ ↦ by
      rw [← D.liftWeight_add 0, Nat.zero_add]
      exact card_detIndex_add_firstFactorCharExp j τ)
    D.chiZero D.chiM D.chiZero_hasWeight D.chiM_hasWeight
    (fun ϑ ↦ D.levelPlaces ϑ.toTameChar) (fun _ ↦ FinPlace.range_ofAbovePrimeDividing D.piM_mul_star)
    (fun _ ↦ Subtype.range_coe) (D.chiMLocal_zpow_ne_one_iff_isChosen j (by grind) (by grind))
    (D.untwistedModulus 2) (fun _ ↦ levelModulus_ideal_le) 1 i.matrix i.rowChoice.rows
    (UnitaryGroups.Space.classBasisRows bases i.rowChoice.1) i.rowChoice.classRep
    (l := D.paramW 1) (isPosFirstOrder_orderW (j := j))
    (fun _ _ ↦ h_fit.param_lt_of_positiveFirstOrder_lt 1)
    (h_fit.paramsCorrespond 1).hasGap_left.injective (h_fit.numbering_eq 1)
    h_fit.colsPlus_eq_zero
  unfold traceDatumCarrierPeriod
  simpa only [Pi.sub_def, conjHolomorphicWeight_eq_add_kernelWeight, add_sub_cancel_right,
    ← D.liftWeight_add 0, Nat.zero_add] using! h_result

end NaturalFormHolomorphic

end New.Data

end
