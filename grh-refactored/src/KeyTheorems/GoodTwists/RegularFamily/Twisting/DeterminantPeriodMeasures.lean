module

public import AutomorphicTheory.AutomorphicForm.Levels.ExchangeModuli
public import AutomorphicTheory.ThetaLift.PairLifts.CharacterLiftNorm
public import NumberTheory.ClassField.NumberTheory.Twists.TrivialTwist
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.CriticalPairRatios
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.LValueRatios

public import KeyTheorems.GoodTwists.RegularFamily.Twisting.ClassSums
public import AutomorphicTheory.ThetaLift.Chains.TameCharacterMeasures
public import KeyTheorems.GoodTwists.RegularFamily.SelmerHypothesesData
public import KeyTheorems.GoodTwists.LiftRepresentations.SelmerHypotheses
public import KeyTheorems.GoodTwists.Selmer.AuxiliaryPrimes -- shake: keep
public import KeyTheorems.Exchange.DefiniteClassSums
public import AutomorphicTheory.AutomorphicForm.Levels.FirstFactorModulus
public import AutomorphicTheory.ThetaLift.Kernels.DefiniteKernelSize
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPartIntegrality
public import KeyTheorems.GoodTwists.Periods.DeterminantKernel
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPart
public import KeyTheorems.Exchange.SiegelWeil.Tower.FiniteTateIntegral

/-! # Determinant periods as twist measures

The rank-two determinant period, scaled by a kernel denominator and a common
stabilizer multiple, gives an integral twist measure at critical point one.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift

@[expose] public section


open Exchange

open ThetaLift.Rows

open GoodTwists

open Exchange

open PoincareMap

open Matrix Finset Complex Rows WeilData HeckeChar AdmissibleData AlgHeckeChar AutChar HasWeight Unitary

namespace CyclotomicTower
namespace Parameters

/-- The rank-two kernel scale for the square of the primary level and the
determinant powers given by the negative weights. Formerly
`AdmissibleData.CriticalPair.detPeriodScale`. -/
noncomputable def rankTwoDetPeriodKernelScale
    (P : Parameters) (s level : ℕ) (weight : NumberField.InfinitePlace (P.E s) → ℕ) : ℂ :=
  modKernelScaleAt P s (level ^ 2) ((∑ τ, (weight τ - 1)) * 2) (Fin 2) (Fin 2)

end Parameters
end CyclotomicTower

namespace ClassField
namespace CriticalPair

/-- The squared norm of the rank-two determinant period scaled by the
kernel scale and the supplied group order. Formerly
`AdmissibleData.CriticalPair.detPeriodMeasure`. -/
noncomputable def detPeriodMeasure
    {P : Parameters} {s level : ℕ} {allowed : Set (FinPlace (P.E s))}
    {pointUpper : ℕ} {weightUpper : ℝ}
    (pair : CriticalPair (P.E s) allowed pointUpper weightUpper) (primary groupOrder : ℕ)
    (modulus : Modulus (P.E s)) (ϑ : TameChar (P.E s) level) : ℂ :=
  ‖groupOrder * P.rankTwoDetPeriodKernelScale s primary pair.negWeight *
    detPeriod (Fin 2) (pair.character * ϑ.toAutChar * upsilonU1 ^ 1)
      (fun τ ↦ pair.negWeight τ - 1) modulus (pair.tamePart * ϑ.tamePart)‖ ^ 2

open scoped Classical in
/-- A nonzero scale that makes the squared rank-two determinant period integral gives
the twist measure at critical point one. The insertion exponents are zero and one,
and the measure interpolates squared ratios. Formerly `isTwistMeasure_detPeriodMeasure`
used the kernel scale and group order of the arithmetic family. -/
private theorem isTwistMeasure_of_scaled_detPeriod
    {E : Type} [Field E] [CMType E] [WeilData E] {level : ℕ} {allowed : Set (FinPlace E)}
    {pointUpper : ℕ} {weightUpper : ℝ}
    {pair : CriticalPair E allowed pointUpper weightUpper} (h_ram : pair.IsRamified)
    (hz : pair.z = 1) (h_allowed : allowed.Finite)
    (modulus : TameChar E level → Modulus E) {scale : ℂ} (h_scale : scale ≠ 0)
    (h_support : ∀ ϑ, (modulus ϑ).places = allowed ∪ (ϑ.Q : Set (FinPlace E)))
    (h_nonempty : ∀ ϑ, Nonempty ↑(modulus ϑ).places)
    (h_disjoint : ∀ ϑ : TameChar E level, Disjoint allowed (ϑ.Q : Set (FinPlace E))) :
    let Λ (ϑ : TameChar E level) :=
      detPeriod (Fin 2) (pair.character * ϑ.toAutChar * upsilonU1 ^ 1) (fun τ ↦ pair.negWeight τ - 1)
        (modulus ϑ) (pair.tamePart * ϑ.tamePart)
    (∀ ϑ : TameChar E level, ϑ.IsIntegralMeasure (fun ϑ' ↦ ‖scale * Λ ϑ'‖ ^ 2)) →
    pair.IsTwistMeasure {0, 1} 1 (fun ϑ ↦ ‖scale * Λ ϑ‖ ^ 2) := by
  intro Λ h_measure
  obtain ⟨C, hC, h_period⟩ :=
    exists_pos_mul_norm_detPeriod_sq_eq_lValueProd h_ram modulus h_support h_nonempty h_disjoint
  have Λ_twist (ϑ : Twist E level) : Λ ϑ.1 ≠ 0 ∧ C * ‖Λ ϑ.1‖ ^ 2 =
      Exchange.lValueProd (allowed ∪ ϑ.Q) (pair.character * ϑ.toAutChar)⁻¹ 1 :=
    h_period ϑ
  refine ⟨?_, h_measure, fun ϑ ϑ' v hv hQ hχ hψ ↦ ?_, fun ϑ ↦ ?_⟩
  · have h_ne_zero : Λ ClassField.TameChar.one ≠ 0 := (Λ_twist 1).1
    simp [h_scale, h_ne_zero]
  · -- The squared norm of `(1 - X) * (1 - v.q * X)` is the stated product of inverse Euler factors.
    have h_allowed_v : v ∉ allowed := fun ha ↦
      Set.disjoint_left.1 (h_disjoint ϑ') ha (show v ∈ ϑ'.Q by simp [hQ])
    have h_notMem : v ∉ (modulus ϑ).places := by
      simp [h_support, h_allowed_v, hv]
    have h_places : (modulus ϑ').places = insert v (modulus ϑ).places := by
      ext w
      simp only [h_support, hQ, Set.mem_union, Finset.mem_coe, Finset.mem_insert, Set.mem_insert_iff]
      tauto
    have h_period : Λ ϑ' = SiegelWeil.qPochhammer v.q 2
        ((pair.character * ϑ.toAutChar * upsilonU1 ^ 1).frobValue (Fin 2) v)⁻¹ * Λ ϑ :=
      ClassField.CriticalPair.detPeriod_mul_upsilonU1_insert
        (h_support ϑ) h_notMem h_places hχ hψ
    simp [h_period, ↓← mul_conj', AutChar.frobValue, AutChar.spaceChar, ← ofReal_pow,
      prod_range, inv_eq_conj, prod_mul_distrib, -HeckeChar.atUniformizer_apply]
    ring
  · -- Compare `Λ_twist` at `ϑ` and at `1`: the two values of `lValueProd` differ by the factor
    -- in `lValueProd_eq_mul_prod_ratio_sq`, and `C ≠ 0` cancels.
    have h_sq : (‖Λ ϑ.1‖ : ℂ) ^ 2 =
        ‖Λ ClassField.TameChar.one‖ ^ 2 * (ϑ.normQ * pair.ratio ϑ.toTameChar ^ 2) := by
      have h_ratio : Exchange.lValueProd (allowed ∪ ϑ.Q)
          (pair.character * ϑ.toAutChar ^ (1 : ℤˣ).val)⁻¹ pair.z = ϑ.normQ ^ pair.z ^ 2 *
            (Exchange.lValueProd allowed pair.character⁻¹ pair.z *
              ∏ k ∈ Icc 1 pair.z, (pair.lowerPoint k).ratio ϑ.1 1 ^ 2) :=
        ClassField.CriticalPair.lValueProd_eq_mul_prod_ratio_sq pair 1 ϑ.toTameChar h_allowed (h_disjoint ϑ.toTameChar)
      have hC_ne : C ≠ 0 := hC.ne'
      have h_one : C * ‖Λ ClassField.TameChar.one‖ ^ 2 = _ := (Λ_twist 1).2
      have h_ϑ := (Λ_twist ϑ).2
      -- With `z = 1` the product has one factor, the square of the ratio; divide by `C` after
      -- casting the identities for `ϑ` and `1` to `ℝ`.
      simp [ClassField.CriticalPair.ratio, ClassField.CriticalPair.lowerPoint, hz,
        Twist.toAutChar_one, Twist.Q_one] at h_ratio h_one h_ϑ ⊢
      norm_cast at *
      apply mul_left_cancel₀ hC_ne
      rw [h_ϑ, h_ratio, ← h_one]
      ring
    simp only [norm_mul, mul_pow, ofReal_mul, pow_one, h_sq]
    ring

end CriticalPair
end ClassField

/-- At an integral point the kernel scale bounds the determinant kernel by one,
with degree given by the rank times the sum of the exponents at infinity.
Formerly `ClassField.CriticalPair.detPeriodScale_spec` supplied homogeneity and integral
coefficients for the rank-two determinant polynomial. -/
private lemma ThetaLift.Rows.IsModKernelScale.norm_scaled_detKernel_le_one
    {P : Parameters} {s δ q p : ℕ} [Fact p.Prime] [PadicPlace p]
    {n : Type} [Fintype n] [DecidableEq n]
    {c : NumberField.InfinitePlace (P.E s) → ℕ} {scale : ℂ}
    (h_scale : IsModKernelScale n n P s δ (univ.sum c * Fintype.card n) scale)
    {α : AutChar (P.E s)}
    {ψ : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    (h_weight : α.HasWeight (-c ·) ψ)
    {𝔪 : Modulus (P.E s)} {Ψ : Matrix n n 𝔪.ResidueRing → ℂ}
    (h_modulus : (↑(q * δ) : NumberField.RingOfIntegers (P.E s)) ∈ 𝔪.ideal)
    (h_datum : ∀ x, Ψ x ∈ Seesaw.integralAway q) (hp : p.Coprime q)
    {g : Gf (P.E s) n} (hg : g ∈ integralAbove n p) :
    ‖ιₚ (scale * detKernel n α c 𝔪 Ψ g)‖ ≤ 1 := by
  classical
  have h_homog :
      (∏ τ, (variableMinor τ id id : MvPolynomial (NumberField.InfinitePlace (P.E s) × n × n) ℂ) ^ c τ)
        |>.IsHomogeneous (univ.sum c * Fintype.card n) := by
    rw [isHomogeneous_iff_aeval_smul_X]
    simp [variableMinor, det_apply', prod_pow_eq_pow_sum, prod_smul, ← smul_sum, smul_pow, pow_mul]
    intro t _
    rw [← pow_mul, ← pow_mul, mul_comm (Fintype.card n) (∑ i, c i)]
  refine h_scale.norm_le_one h_weight h_weight h_modulus h_datum h_homog hp (by simp) hg
    ⟨∏ τ, det (of (.X ⟨τ, ·, ·⟩)) ^ c τ, ?_⟩
  simp [variableMinor, det_apply]

/-! ## Standard data -/

namespace ClassField
namespace CriticalPair

/-- Multiplying the rank-two determinant period by the kernel scale and a
common multiple of the stabilizer orders gives, after taking the squared norm,
an integral measure. For twists with a fixed support, the periods use the same
modulus, and their values are finite sums of character evaluations with
coefficients integral away from the support. Formerly
`AdmissibleData.CriticalPair.detPeriodScale_spec`. -/
private lemma detPeriodScale_spec
    {P : Parameters} {s level primary chosenGroupOrder : ℕ}
    {allowed : Set (FinPlace (P.E s))} {pointUpper : ℕ} {weightUpper : ℝ}
    (pair : CriticalPair (P.E s) allowed pointUpper weightUpper)
    (modulus : TameChar (P.E s) level → Modulus (P.E s))
    (h_primary : primary ≠ 0)
    (h_support : ∀ ϑ, (modulus ϑ).places = allowed ∪ (ϑ.Q : Set (FinPlace (P.E s))))
    (h_same : ∀ ϑ ϑ', ϑ'.Q = ϑ.Q → modulus ϑ' = modulus ϑ)
    (h_modulus : ∀ ϑ,
      (↑(ϑ.normQ * primary ^ 2) : NumberField.RingOfIntegers (P.E s)) ∈ (modulus ϑ).ideal)
    (h_aut : ∀ x : Gf (P.E s) (Fin 2),
      Nat.card (classAut stdRatPoints (stdLevel (P.E s) (Fin 2)) x) ∣ chosenGroupOrder) :
    let N := P.rankTwoDetPeriodKernelScale s primary pair.negWeight
    N ≠ 0 ∧ ∀ ϑ : TameChar (P.E s) level, ϑ.IsIntegralMeasure fun ϑ' : TameChar (P.E s) level ↦
      ‖chosenGroupOrder * N *
        detPeriod (Fin 2) (pair.character * ϑ'.toAutChar * upsilonU1 ^ 1)
          (fun τ ↦ pair.negWeight τ - 1) (modulus ϑ') (pair.tamePart * ϑ'.tamePart)‖ ^ 2 := by
  classical
  let c (τ : NumberField.InfinitePlace (P.E s)) : ℕ := pair.negWeight τ - 1
  have weight (ϑ : TameChar (P.E s) level) :
      (pair.character * ϑ.toAutChar * upsilonU1 ^ 1).HasWeight (-c ·) (pair.tamePart * ϑ.tamePart) :=
    ClassField.CriticalPair.hasWeight_mul_upsilonU1 pair ϑ
  obtain ⟨hN, ker_int⟩ := modKernelScale_spec (Fin 2) (Fin 2) P s (primary ^ 2)
    (univ.sum c * 2) (pow_ne_zero _ h_primary)
  refine ⟨hN, isIntegralMeasure_norm_sq_scaled_detPeriod pair modulus h_support h_same h_aut ?_⟩
  intro ϑ p _ _ hp g hg
  exact ThetaLift.Rows.IsModKernelScale.norm_scaled_detKernel_le_one
    (by simpa only [Fintype.card_fin, Parameters.rankTwoDetPeriodKernelScale, c] using ker_int)
    (weight .one) (h_modulus ϑ)
    (by simp [ite_mem, Pi.single_apply]) hp hg

open scoped Classical in
/-- At a ramified critical pair with point `1`, the scaled rank-two
determinant-period measure is nonzero at the trivial character and
interpolates the squared ratios of the twisted and untwisted `L`-values.
The insertion factors have exponents `0` and `1`. Formerly
`AdmissibleData.CriticalPair.isTwistMeasure_detPeriodMeasure`. -/
theorem isTwistMeasure_detPeriodMeasure
    {P : Parameters} {s level primary groupOrder : ℕ} {allowed : Set (FinPlace (P.E s))}
    {pointUpper : ℕ} {weightUpper : ℝ}
    {pair : CriticalPair (P.E s) allowed pointUpper weightUpper} (h_ram : pair.IsRamified)
    (hz : pair.z = 1) (h_allowed : allowed.Finite)
    (modulus : TameChar (P.E s) level → Modulus (P.E s))
    (h_primary : primary ≠ 0) (h_group : groupOrder ≠ 0)
    (h_support : ∀ ϑ, (modulus ϑ).places = allowed ∪ (ϑ.Q : Set (FinPlace (P.E s))))
    (h_same : ∀ ϑ ϑ', ϑ'.Q = ϑ.Q → modulus ϑ' = modulus ϑ)
    (h_modulus : ∀ ϑ,
      (↑(ϑ.normQ * primary ^ 2) : NumberField.RingOfIntegers (P.E s)) ∈ (modulus ϑ).ideal)
    (h_aut : ∀ x : Gf (P.E s) (Fin 2),
      Nat.card (classAut stdRatPoints (stdLevel (P.E s) (Fin 2)) x) ∣ groupOrder)
    (h_nonempty : ∀ ϑ, Nonempty ↑(modulus ϑ).places)
    (h_disjoint : ∀ ϑ : TameChar (P.E s) level,
      Disjoint allowed (ϑ.Q : Set (FinPlace (P.E s)))) :
    pair.IsTwistMeasure {0, 1} 1 (fun ϑ ↦ pair.detPeriodMeasure primary groupOrder (modulus ϑ) ϑ) := by
  obtain ⟨hN, h_measure⟩ := detPeriodScale_spec (chosenGroupOrder := groupOrder)
    pair modulus h_primary h_support h_same h_modulus h_aut
  exact isTwistMeasure_of_scaled_detPeriod h_ram hz h_allowed modulus
    (mul_ne_zero (Nat.cast_ne_zero.2 h_group) hN) h_support h_nonempty h_disjoint h_measure

end CriticalPair
end ClassField
