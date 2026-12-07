module

public meta import Mathlib.Tactic.Eqns
public import AutomorphicTheory.ThetaLift.DescentPair.ThetaLift
public import AutomorphicTheory.ThetaLift.DescentPair.CriticalCharacterPairLift
public import AutomorphicTheory.ThetaLift.DescentPair.PairLiftLocalFactors
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.DefiniteThetaLift
public import AutomorphicTheory.ThetaLift.DescentPair.VectorKernel
public import Representations.DiscreteSeries.YoungDiagram.General.RegularParameters.CompatibleDiagramBoxes
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import AutomorphicTheory.ThetaFunction.Weil.DualPair.GaloisLaw
public import AutomorphicTheory.ThetaFunction.NumberTheory.Field.CyclotomicFrames
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import NumberTheory.ClassField.NumberTheory.Twists.CriticalPairs
public import NumberTheory.ClassField.NumberTheory.Twists.PairLiftDenominator
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists

/-!
# The lift of a character and its squared norm as a Hecke L-value

The normalization uses the integral vacuum and derivative scales. For a lift from the definite
line to a group of even rank at least four, the squared norm is expressed using the partial
Hecke L-value and the local factors.

## Relation to the literature

Source: variant of known. G. Shimura, On some arithmetic properties of modular forms of one and
several variables, 1975. The lift is from the definite line, with local factors for the chosen
level and the tame twist. See
`AutomorphicTheory.ThetaLift.SiegelWeil.RallisInner.SharpData` for the doubling formula.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Weil


open Exchange

open PoincareMap

noncomputable section

namespace ClassField.CriticalPair

variable {E n : Type} [Field E] [CMType E] [Fintype n]
  {allowed : Set (FinPlace E)} {pointUpper levelModulus : ℕ} {weightUpper : ℝ}
  {p : CriticalPair E allowed pointUpper weightUpper}

/-- The product of the two residue characters is trivial off the level if the level contains
both the allowed places of the critical pair and the support of the tame twist. -/
protected lemma mul_tamePart_eq_one_of_subset (ϑ : ClassField.TameChar E levelModulus)
    (places : LevelPlaces E) (h_allowed : allowed ⊆ Set.range places.chosenPlace)
    (h_twist : (ϑ.Q : Set (FinPlace E)) ⊆ Set.range places.twistPlace := by
      intro w hw
      exact ⟨⟨w, hw⟩, rfl⟩) :
    ∀ w ∉ places.places, p.tamePart w * ϑ.tamePart w = 1 := by
  intro w hw
  have h_p : w ∉ allowed := fun h ↦ by
    obtain ⟨i, hi⟩ := h_allowed h
    exact hw ⟨.inl i, hi⟩
  have h_ϑ : w ∉ ϑ.Q := fun h ↦ by
    obtain ⟨i, hi⟩ := h_twist h
    exact hw ⟨.inr i, hi⟩
  rw [p.tamePart_eq_one w h_p, ϑ.tamePart_eq_one w h_ϑ, mul_one]

/-- The rank-`n` lift data of the critical pair twisted by `ϑ`, with row lengths
`p.negWeight τ - p.z` and the character `p.character * ϑ.toAutChar`. -/
protected abbrev lValueData (H : p.HasLiftRank n) (ϑ : ClassField.TameChar E levelModulus)
    (places : LevelPlaces E)
    (h_unramified : ∀ w ∉ places.places, p.tamePart w * ϑ.tamePart w = 1) : LValueData E n where
  toLevelPlaces := places
  rowLength := fun τ ↦ p.negWeight τ - p.z
  u1Char := p.character * ϑ.toAutChar
  tamePart := p.tamePart * ϑ.tamePart
  hasWeight := by simpa [H, p.le_negWeight] using p.hasWeight.mul ϑ.hasWeight
  one_lt_card := by lia
  unramified := h_unramified

/-- The lift data for a twist at the level formed by the chosen places and the twist support. -/
protected abbrev lValueDataAtChosenPlaces (p : CriticalPair E allowed pointUpper weightUpper)
    {I : Type} [Fintype I] (H : p.HasLiftRank n) (chosen : I → FinPlace E)
    (h_apart : ∀ ϑ : ClassField.TameChar E levelModulus,
      IsConjApart (Sum.elim chosen (Subtype.val : ↥ϑ.Q → FinPlace E)))
    (h_unram : ∀ (ϑ : ClassField.TameChar E levelModulus) (w : FinPlace E),
      w ∉ Set.range chosen ∪ ↑ϑ.Q → p.tamePart w * ϑ.tamePart w = 1)
    (ϑ : ClassField.TameChar E levelModulus) : LValueData E n :=
  ClassField.CriticalPair.lValueData H ϑ
    (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q (h_apart ϑ))
    (fun w hw ↦ h_unram ϑ w (by simpa [LevelPlaces.ofFamilyAndFinset] using hw))

end ClassField.CriticalPair

namespace ThetaLift.LValueData

open Fintype

/-- The pair lift scaled by the integral vacuum factor and the derivative scale
`t * P.jetScale s` raised to the sum of the row lengths. This abbreviation retains
scalar multiplication for the pointwise integrality proofs. -/
abbrev pairLiftWithVacuumAndJetScale {P : Parameters} {s : ℕ} {n : Type}
    [Fintype n] [DecidableEq n] (X : LValueData (P.E s) n) (t : ℂ) : X.descentPair.FormV :=
  (P.vacuumScale s ^ card n * (t * P.jetScale s) ^ (∑ τ, X.rowLength τ)) • X.pairLift

end ThetaLift.LValueData

namespace ClassField.CriticalPair

open Fintype

variable {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
  {allowed : Set (FinPlace (P.E s))} {pointUpper levelModulus : ℕ} {weightUpper : ℝ}
  {p : CriticalPair (P.E s) allowed pointUpper weightUpper}

/-- The scalar for a lift of rank `rank`, with the integral vacuum scale and the derivative scale
formed from the level generator `π` and the jet scale at step `s` of the tower. -/
protected noncomputable abbrev liftNormalization
    (p : CriticalPair (P.E s) allowed pointUpper weightUpper) (π : ℂ) (rank : ℕ) : ℂ :=
  P.vacuumScale s ^ rank * (star π * P.jetScale s) ^ p.rowLengthSum

variable (H : p.HasLiftRank n) (ϑ : ClassField.TameChar (P.E s) levelModulus)
  (places : LevelPlaces (P.E s))
  (h_unramified : ∀ w ∉ places.places, p.tamePart w * ϑ.tamePart w = 1) (π : ℂ)

/-- The lift scaled by the integral vacuum factor and the derivative scale. -/
protected def normalizedPairLiftAtLevel :
    (ClassField.CriticalPair.lValueData H ϑ places h_unramified).descentPair.FormV :=
  (ClassField.CriticalPair.lValueData H ϑ places h_unramified).pairLiftWithVacuumAndJetScale (star π)

/-- The normalized lift is scaled by the explicit powers of the vacuum and derivative scales. -/
protected lemma normalizedPairLiftAtLevel_eq_scale_smul :
    ClassField.CriticalPair.normalizedPairLiftAtLevel H ϑ places h_unramified π =
      (P.vacuumScale s ^ card n * (star π * P.jetScale s) ^ p.rowLengthSum) •
        (ClassField.CriticalPair.lValueData H ϑ places h_unramified).pairLift := rfl

attribute [eqns ClassField.CriticalPair.normalizedPairLiftAtLevel_eq_scale_smul]
  ClassField.CriticalPair.normalizedPairLiftAtLevel

/-- The algebraic part of the L-value is the squared norm of the normalized lift divided by
the norm of the twist modulus to the power `card n - 1`. -/
protected def algPartAtLevel : ℂ :=
  ‖ClassField.CriticalPair.normalizedPairLiftAtLevel H ϑ places h_unramified π‖ ^ 2 /
    ϑ.normQ ^ (card n - 1)

/-- Write the algebraic part in terms of the squared norm of the normalized lift. -/
protected lemma algPartAtLevel_eq_norm_sq_div :
    ClassField.CriticalPair.algPartAtLevel H ϑ places h_unramified π =
      ‖ClassField.CriticalPair.normalizedPairLiftAtLevel H ϑ places h_unramified π‖ ^ 2 /
        ϑ.normQ ^ (card n - 1) := rfl

/-- The multiple of the algebraic part that clears denominators and stabilizer orders. -/
protected def integralAlgebraicPartAtLevel (M f groupOrder : ℕ) : ℂ :=
  (groupOrder * p.liftDenominator M f P.d ^ 2 : ℕ) *
    ClassField.CriticalPair.algPartAtLevel H ϑ places h_unramified π

end ClassField.CriticalPair

/-!
## The lift of the constant function and the squared norm

This section concerns the unscaled lift `ThetaLift.LValueData.pairLift` from `U(1)` to the definite
`U(n)`, for lift data `X`. Here `ClassField.AutChar.L μ S` is the `L`-function of `x ↦ μ(x / x̄)` without
the factors at `S` and its conjugates, and `SchurModule.hookNumber` is the squared Fock norm of the highest
vector of a weight.
-/

namespace ThetaLift

open Matrix Fintype ComplexConjugate MeasureTheory Fock Complex SiegelWeil Rows Finset MulAction
  Space Subgroup

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] (X : LValueData E n)

/-! ### The lift is a multiple of the theta lift of `1` -/

omit [DecidableEq n] in
/-- For lift data `X` let `W = X.descentPair.W` be the source of the theta lift: the standard
positive definite hermitian space of rank one over the CM field `E`, with adelic unitary group
`U(1) = G E X.descentPair.signs`. The constant function `1` on this group is a form of parameter
`0`: it is automorphic, bounded, and fixed by right convolution over the real points with
`typeKernel 0 X.descentPair.signs` if this kernel is integrable (`UnitaryGroups.Space.IsForm`). -/
lemma _root_.ThetaLift.LValueData.isForm_const_one :
    X.descentPair.W.IsForm (FormKernel.ofHC 0 X.descentPair.signs) fun _ : G E X.descentPair.signs ↦
      1 := by
  -- It is the function attached to the constant algebraic form whose value is a unit vector.
  let ψ : AlgForm Unit X.descentPair.columnCount (0 : NumberField.InfinitePlace E → ℤ) :=
    ⟨fun _ ↦ highestVector X.descentPair.columnCount 0, by simp [smoothFunctions, rightStabilizer],
      fun γ g ↦ by simp [weightRep]⟩
  have h_one : ofAlgForm 0 1 ψ = fun _ : G E (1 : Unit → ℤˣ) ↦ 1 := funext fun g ↦ by
    simpa [algFormCoeff_apply, ψ] using gramForm_highestVector_self fun w ↦ (X.isHCParam_zero w).1
  rw [← h_one]
  exact isForm_ofAlgForm X.isHCParam_zero ψ

/-- The constant function `1` as a form of parameter `0` on the source line of `X.descentPair`. -/
def _root_.ThetaLift.LValueData.constForm : X.descentPair.FormW 0 :=
  ⟨fun _ ↦ 1, X.isForm_const_one⟩

/-- The theta lift of the constant function `1` on the source line of `X.descentPair`. -/
noncomputable def _root_.ThetaLift.LValueData.thetaLiftOfOne [WeilData E] : X.descentPair.FormV :=
  X.descentPair.thetaLift X.fitsParams_descentPair X.constForm

/-- Evaluate the theta lift of `1` using the constant form on the source line. -/
lemma _root_.ThetaLift.LValueData.thetaLiftOfOne_eq [WeilData E] :
    X.thetaLiftOfOne = X.descentPair.thetaLift X.fitsParams_descentPair X.constForm := rfl

/-- The lift `X.pairLift` is the theta lift `Θ_W 1` of the constant function `1` on `U(1)`, times
the index of the principal level at the chosen places. -/
theorem _root_.ThetaLift.LValueData.pairLift_eq_smul_thetaLiftOfOne [WeilData E] :
    X.pairLift = (stdLevelIndex X.chosenLevel : ℂ) •
      X.thetaLiftOfOne := by
  -- Pair both sides with a form `y`. As `Θ_W 1 = ∫ θ_W(g, ·) dg`, the product with `Θ_W 1` is the
  -- integral of the descent `⟨θ_W(g, ·), y⟩` of `y`, which depends only on the class of `g` at
  -- the level; so the integral is a class sum.
  refine ext_inner_right ℂ fun y ↦ ?_
  have h_descent := X.descentPair.isForm_normalizedDescent X.fitsParams_descentPair y
  let f (g : Gf E Unit) : ℂ := inner ℂ (X.kernelForm g) y
  have h_avg (g : Gf E Unit) : ∫ x : GInf E (1 : Unit → ℤˣ),
    X.descentPair.normalizedDescent y (x, g) = f g := by
    simp [f, X.normalizedDescent_eq_inner_kernelForm]
  have h_level : X.chosenLevel ≤ rightStabilizer f :=
    X.kernelForm_invariant.2.trans fun k hk g ↦ congrArg (inner ℂ · y) (hk g)
  have h_sum : inner ℂ X.pairLift y = stdClassSum X.chosenLevel f := by
    simp [f, X.inner_pairLift 1, X.normalizedDescent_eq_inner_kernelForm]
  have h_lift : inner ℂ (X.descentPair.thetaLift X.fitsParams_descentPair X.constForm) y =
      (stdLevelIndex X.chosenLevel : ℂ)⁻¹ * stdClassSum X.chosenLevel f :=
    calc _ = ∫ g, X.descentPair.normalizedDescent y g ∂X.descentPair.W.quotMeasure := by
          rw [DescentPair.thetaLift_eq_integral, ← inner_conj_symm, ← integral_inner
            (X.descentPair.integrable_smul_vectorKernelForm X.fitsParams_descentPair X.constForm),
            ← integral_conj]
          simp [LValueData.constForm, DescentPair.normalizedDescent_eq_inner_vectorKernelForm]
      _ = _ := integral_quotMeasure_eq_classSum h_descent.rat_mul h_avg _ h_level
        h_descent.continuous
  rw [inner_smul_left, map_natCast, X.thetaLiftOfOne_eq, h_lift, h_sum, mul_inv_cancel_left₀ (by simp)]

/-- The lift `X.pairLift` has the Hecke polynomials of a lift of the trivial system of
eigenvalues. That is, at a split place `w` of norm `q` with neither `w` nor `w̄` among the places of
`X`, it is spherical with Hecke polynomial `∏_{l < N - 1} (1 - q ^ l α T) * (1 - q ^ (N - 1) α β⁻¹
T)`. Here `N = card n`, and `α`, `β` are the values `ClassField.AutChar.frobValue` at `w` of the characters
`charW`, `charV` of the descent datum `X.descentPair`, for the spaces of ranks `1` and `N`. -/
lemma _root_.ThetaLift.LValueData.hasLiftHeckePolynomial_pairLift [WeilData E] :
    X.descentPair.HasLiftHeckePolynomial X.pairLift 1 := by
  intro w hw hw_off
  -- The constant `1` on `U(1)` has the polynomial `1 - Y`; transfer it along the theta lift.
  have h_one : HasHeckePolynomial (X.descentPair.W.formRep (typeKernel 0 X.descentPair.signs)) hw
      (qPochhammer w.q (card Unit)) X.constForm :=
    hasHeckePolynomial_qPochhammer hw fun _ ↦ rfl
  have h_poly (Y : ℂ) :
      heckePolyEval Unit w ((1 : FinPlace E → ℕ → ℂ) w) Y = qPochhammer w.q (card Unit) Y := by
    simp [heckePolyEval, sub_eq_add_neg, sum_range_succ]
  obtain ⟨h_fixed, h_hecke⟩ :=
    X.descentPair.hasHeckePolynomial_thetaLift X.fitsParams_descentPair hw hw_off h_one
  have h_val : X.pairLift.val.val = (stdLevelIndex X.chosenLevel : ℂ) •
      (X.descentPair.thetaLift X.fitsParams_descentPair X.constForm).val.val :=
    congrArg (·.val.val) X.pairLift_eq_smul_thetaLiftOfOne
  rw [h_val]
  refine ⟨Submodule.smul_mem _ _ h_fixed, fun T ↦ ?_⟩
  simp only [map_smul, h_poly]
  rw [h_hecke, smul_comm]

/-! ### The inner product formula, the Euler product and the norm -/

/-- The inner product formula for the constant function `1` on `U(1)`. Let `X` be lift data of rank
`N = card n > 2`. The squared norm of the lift of `1` is a product of six factors:
* the volumes of `[U(1)]` and `[U(n)]` divided by the index of `X.chosenLevel`;
* the dimension of the weight, the cardinality of the index set `WeylIndex` of a basis;
* its hook number, the squared Fock norm of its highest vector;
* the index of the level `levelOf descentResidueLevel` of `U(n)` in the integral points;
* `X.blockMeanSquare`, the product of `q ^ (-N)` over the chosen places and `(q - 1) / q` over the
  twist places, with `q` the norm of the place;
* the sum `vacuumSum` of the coefficients `(b(det g) * finMultiplier g ^ N)⁻¹` of the vacuum, with
  `b = charV = X.u1Char * upsilonU1 ^ (N / 2)` and `finMultiplier` the multiplier of the Weil
  representation. Here `g` runs over representatives of the finite points of `U(1)` modulo those
  integral at every place other than the places of `X` and their conjugates. -/
theorem _root_.ThetaLift.LValueData.inner_thetaLift_constForm_self [WeilData E] (h_rank : 2 < Fintype.card n) :
    inner ℂ (X.descentPair.thetaLift X.fitsParams_descentPair X.constForm)
        (X.descentPair.thetaLift X.fitsParams_descentPair X.constForm) =
      (stdSpace E Unit).quotMeasure.real .univ * (stdSpace E n).quotMeasure.real .univ /
          stdLevelIndex X.chosenLevel *
        card (WeylIndex n X.descentPair.columnCount) *
        hookNumber X.descentPair.columnCount (rankAt fun _ : NumberField.InfinitePlace E ↦ n) *
        (levelOf X.descentPair.placeAt (descentResidueLevel X.descentPair.toLevelPlaces
          X.descentPair.incl)).relIndex
          (stdLevel E n) *
        X.blockMeanSquare * vacuumSum Unit (Fintype.card n) X.descentPair.charV
          X.places.conjClosureᶜ := by
  let O : DescentPair E Unit n := X.descentPair
  let σ : ℂ := vacuumSum Unit (card n) O.charV X.places.conjClosureᶜ
  let v : PairFock E O.signs (1 : n → ℤˣ) :=
    polyVector (realSigns E (homSigns 1 1)) (O.fockPoly (highestVector O.columnCount O.paramV))
  let θ₁ : G E (1 : n → ℤˣ) → ℂ :=
    lift O.pairThetaKernel (O.fockDatum (highestVector O.columnCount O.paramV)) fun _ ↦ 1
  have h_lift : ofAlgForm O.paramV 1 (O.thetaLift X.fitsParams_descentPair X.constForm).val =
    θ₁ := by
    rw [O.ofAlgForm_thetaLift, X.fitsParams_descentPair.isArrow_fockDatum.coe_formLift]
    rfl
  have h_one : (fun _ : G E O.signs ↦ (1 : ℂ)) ∈ (stdSpace E Unit).RapidAutomorphicForm :=
    ((stdSpace E Unit).isAutomorphic_const 1).mem_rapidAutomorphicForm fun _ _ ↦ rfl

  have h_rallis : (stdSpace E n).petersson θ₁ θ₁ =
      (stdSpace E n).quotMeasure.real .univ * (X.blockMeanSquare / stdLevelIndex X.chosenLevel) *
        ∫ x : GInf E O.signs,
          fockInner v (realPairWeil O.detExp (fun τ ↦ -(X.rowLength τ : ℤ)) (x, 1) v) *
            O.W.petersson (fun _ ↦ 1) fun g : G E O.signs ↦
              rallisSeries (card n) O.charV X.places.conjClosureᶜ (fun _ ↦ 1) (g * (x, 1)) :=
    (X.isSharp_blockDatum.petersson_lift_eq_integral (by simpa) O.charW O.detExp v h_one h_one
      fun _ _ _ ↦ rfl).right
  -- Translations fix `1`, so its series is the constant `σ`; the real points fix `v`.
  have h_series (x : GInf E O.signs) : O.W.petersson (fun _ ↦ 1) (fun g : G E O.signs ↦
      rallisSeries (card n) O.charV X.places.conjClosureᶜ (fun _ ↦ 1) (g * (x, 1))) =
        O.W.petersson 1 1 * σ := by
    simp [rallisSeries_const, petersson, σ]
  have h_real : ∫ x : GInf E O.signs,
        fockInner v (realPairWeil O.detExp (fun τ ↦ -(X.rowLength τ : ℤ)) (x, 1) v) *
          O.W.petersson 1 1 =
      hookNumber O.columnCount (rankAt fun _ : NumberField.InfinitePlace E ↦ n) *
        ((stdSpace E Unit).quotMeasure.real .univ : ℂ) :=
    X.integral_fockInner_realPairWeil
  simp only [h_series, ← mul_assoc, integral_mul_const, h_real] at h_rallis
  rw [LevelPlaces.LevelForm.inner_eq_petersson (stdSpace E n) O.isHCParam_paramV, h_lift, h_rallis]
  ring

/-- The Euler product `eulerProd placeSign` over the finite places of `E`, with the signs
`placeSign`, does not vanish at `k` for natural `k > 1`. If `E` is unramified over its maximal real
subfield `F` at the finite places, this product at `k` is `ζ_F(2 k)`. -/
lemma eulerProd_placeSign_ne_zero {k : ℕ} (hk : 1 < k) :
    eulerProd (K := E) placeSign k ≠ 0 := by
  simp [eulerProd_eq_exp_neg_tsum_log_of_norm_le_one norm_placeSign_le (Nat.one_lt_cast.2 hk)]

omit [DecidableEq n] in
/-- For lift data `X` let the rank be `card n = 2 * k` with `1 < k`. The function `placeSign` gives
`1` at a place fixed by complex conjugation and the two signs to the two places of a split pair, so
its Euler product `eulerProd placeSign k`, of the factors `(1 - placeSign w * q_w ^ (-k))⁻¹` over
the places `w` of `E`, is `ζ_F(2 k)` for the maximal real subfield `F` when `E` is unramified over
`F` at the finite places, which this lemma does not assume. Setting the signs to zero on
`X.places.conjClosure`, the places of `X` and their conjugates, omits these factors, and so
multiplies the product by `1 - q ^ (-card n)` for each place of `X` of norm `q`. -/
lemma _root_.ThetaLift.LValueData.eulerProd_indicator_placeSign {k : ℕ} (h_rank : 2 * k = card n) (hk : 1 < k) :
    eulerProd (X.places.conjClosureᶜ.indicator placeSign) k =
      eulerProd (K := E) placeSign k *
        ∏ i : X.ChosenIndex ⊕ X.TwistIndex, (1 - (((X.placeAt i).q : ℂ) ^ Fintype.card n)⁻¹) := by
  -- `S` is the finite set of the places of `X` and their conjugates. These places are split, so
  -- each pair contributes `1 - q ^ (-2 k)`.
  let S : Finset (FinPlace E) := univ.map ⟨star ∘ X.placeAt ⊕ᵥ X.placeAt,
    (star_injective.comp X.apart.injective).sumElim X.apart.injective X.apart.star_ne⟩
  have hS_eq : (S : Set (FinPlace E)) = X.places.conjClosure := by
    ext w
    have h_mem : w ∈ S ↔ (∃ i, star (X.placeAt i) = w) ∨ ∃ i, X.placeAt i = w := by
      simp only [S, mem_map, mem_univ, true_and, Sum.exists, Function.Embedding.coeFn_mk,
        Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    grind [star_star]
  have h_erase : eulerProd ((S : Set (FinPlace E))ᶜ.indicator placeSign) k =
      eulerProd (K := E) placeSign k *
        ∏ w ∈ S, (1 - placeSign w * (w.q : ℂ) ^ (-((k : ℝ) : ℂ))) := by
    obtain ⟨-, -, h_eq⟩ := eulerProd_erase norm_placeSign_le S
    exact h_eq k (mod_cast hk)
  rw [← hS_eq, h_erase, prod_map, prod_sum_type, ← prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun i _ ↦ ?_)
  simp [cpow_neg, placeSign_factor_mul (X.apart.star_ne i i), ← pow_mul', h_rank]

/-- The volume factor in the squared norm of an unnormalized pair lift from `U(1)` to `U(n)`.
It is the product of the two quotient volumes on the standard spaces, divided by the Euler product
of `placeSign` evaluated at `card n / 2`. -/
noncomputable def pairLiftVolumeFactor (E : Type) [Field E] [CMType E]
    (n : Type) [Fintype n] [DecidableEq n] : ℂ :=
  (stdSpace E n).quotMeasure.real ⊤ * (stdSpace E Unit).quotMeasure.real ⊤ /
    eulerProd (K := E) placeSign (card n / 2 : ℕ)

/-- The factor in the squared norm of the pair lift coming from volumes, chosen places,
the hook number and the Weyl dimension. -/
noncomputable def _root_.ThetaLift.LValueData.pairLiftNormFactor [WeilData E] : ℂ :=
  pairLiftVolumeFactor E n * (∏ i : X.ChosenIndex, ((X.chosenPlace i).q - 1) : ℕ) *
    hookNumber X.descentPair.columnCount (rankAt fun _ : NumberField.InfinitePlace E ↦ n) *
    card (WeylIndex n X.descentPair.columnCount)

/-- The squared norm of the lift `X.pairLift`. Here `X` consists of chosen and twist places, row
lengths, and a character `μ = X.u1Char` of `U(1)(𝔸)` of weight `-(X.rowLength τ + k)` at each
infinite place `τ`, whose tame part is trivial off these places; `X.pairLift` is the theta lift
to the definite `U(n)` of the constant `1` on `U(1)` for these data, times the index of
`X.chosenLevel`.

Let the rank be `2 * k` with `1 < k`. The constant `C` is the product of the volumes of `[U(n)]`
and `[U(1)]` divided by `eulerProd placeSign k`. For the maximal real subfield `F` of `E`, this
denominator equals `ζ_F(2 k)` when `E/F` is unramified at all finite places. Then `C ≠ 0` and the
squared norm is the product of `C`,
the product of the numbers `q - 1` of the places `X.chosenPlace`, the hook number of the weight
`X.descentPair.columnCount`, its dimension, the value `L(k)` and `N(Q) ^ (card n - 1)`. Here
`L = X.u1Char⁻¹.L X.places` is the `L`-function of the character `x ↦ μ(x / x̄)⁻¹` of `E`, without
the factors at the places of `X` and their conjugates, and `N(Q)` is the product of the norms of the
places `X.twistPlace`. -/
lemma _root_.ThetaLift.LValueData.inner_pairLift_self_eq_L [WeilData E]
    {k : ℕ} (h_rank : 2 * k = card n) (hk : 1 < k) :
    pairLiftVolumeFactor E n ≠ 0 ∧
    inner ℂ X.pairLift X.pairLift =
      X.pairLiftNormFactor * X.u1Char⁻¹.L X.places k *
        (∏ i : X.TwistIndex, (X.twistPlace i).q : ℕ) ^ (card n - 1) := by
  -- The vacuum sum gives the quotient of the partial `L`-value by the partial Euler product of
  -- `placeSign`. When `E/F` is unramified at finite places, this is the corresponding partial
  -- product for `ζ_F(2 k)`. The omitted factors combine with the level index and the mean square.
  obtain rfl : k = card n / 2 := by lia
  have h_index : (∏ i, ((X.chosenPlace i).q - 1) : ℕ) = (stdLevelIndex X.chosenLevel : ℂ) := by
    simp [X.stdLevelIndex_chosenLevel]
  have h_euler : vacuumSum Unit (card n) X.descentPair.charV X.places.conjClosureᶜ =
      X.u1Char⁻¹.L X.places (card n / 2 : ℕ) / eulerProd (K := E) placeSign (card n / 2 : ℕ) *
        ∏ i, (1 - (((X.placeAt i).q : ℂ) ^ card n)⁻¹)⁻¹ := by
    rw [show X.descentPair.charV = X.u1Char * WeilData.upsilonU1 ^ (card n / 2) from rfl,
      vacuumSum_eq_L_div_eulerProd X.hasWeight X.unramified h_rank.symm hk,
      X.eulerProd_indicator_placeSign h_rank hk, prod_inv_distrib, ← div_div, div_eq_mul_inv]
  refine ⟨by simp [pairLiftVolumeFactor, measureReal_univ_ne_zero, eulerProd_placeSign_ne_zero hk], ?_⟩
  unfold LValueData.pairLiftNormFactor pairLiftVolumeFactor
  -- The mean square, the index and the omitted factors are collected into `N(Q) ^ (2 k - 1)`.
  rw [X.pairLift_eq_smul_thetaLiftOfOne, X.thetaLiftOfOne_eq, inner_smul_left, inner_smul_right, map_natCast,
    X.inner_thetaLift_constForm_self (by lia), h_euler, h_index,
    ← X.levelEulerCorrection_eq_twistNorm_pow, Set.top_eq_univ, Set.top_eq_univ]
  field_simp

end ThetaLift

end
