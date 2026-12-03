module

public import New.LowerBound.GridPaths.Paths
public import Representations.SchurModule.YoungDiagram.General.DeterminantProducts.StackedDeterminant
public import New.LowerBound.ComparisonGeometry.ComparisonData
public import New.AutomorphicForm.Levels.ExchangeModuli
public import New.YoungDiagram.Indices.LabelsAndIndexTypes
public import AutomorphicTheory.ThetaLift.Weil.HolomorphicTheta.HolomorphicData
public import New.NumberTheory.Twists.TwistConductorPlaces
public import New.NumberTheory.Levels.LevelM.ChosenIdeles
public import New.YoungDiagram.Grids.TargetParameter
public import New.AutomorphicForm.Levels.TwistLevels
public import New.AutomorphicForm.Spaces.GradedLiftSpaces
public import New.AutomorphicForm.FormSpaces.PrincipalForms
public import New.ThetaLift.LowerRow.RowLiftData
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import New.YoungDiagram.Indices.RowIndices
public import New.ThetaLift.UpperRow.LiftLawsModuloN
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import New.YoungDiagram.Indices.LiftRanks
public import New.AutomorphicForm.Levels.SourceLevel
public import New.AutomorphicForm.Levels.SourceForms
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import New.ThetaLift.UpperRow.ColumnLiftData
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import New.AutomorphicForm.Levels.ChosenLevel
public import New.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders
public import New.Setting.Sizes.ResidueCharacterOrder
public import New.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import AutomorphicTheory.ThetaLift.Chains.LiftChains
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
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
public import New.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import New.ThetaLift.PairLifts.AlgebraicPart
public import New.NumberTheory.Twists.LValues.LValueRatios
public import KeyTheorems.Exchange.SiegelWeil.Tower.FiniteTateIntegral
public import New.NumberTheory.Twists.TrivialTwist
public import New.NumberTheory.Twists.LValues.CriticalPairRatio
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.HeckeValueNormRatios
public import New.ThetaLift.SingleLifts.TwistGoodLifts
public import New.NumberTheory.Twists.CriticalPairRamification
public import New.LowerBound.RegularFamily
public import New.ThetaLift.PairLifts.CharacterLiftNorm
public import AutomorphicTheory.ThetaLift.DescentPair.PointForms
public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts
public import NumberTheory.NumberFields.NumberTheory.General.PadicPlaces
public import NumberTheory.ProductFormula.PrimePadicIso
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.ModulusNormPowers

/-!
# Ratios of Hecke values and heights of functions of the twist

This file treats functions of an `m`-fold twist `ϑ` with modulus Q. Here `ϖ` generates the product
of the chosen places, and `D.twistModulus ϑ e` is the modulus `ϖ ^ e Q`, with exponent e at the
chosen places and 1 at the places of Q. It defines the ratios of Hecke values and the absolute
value of a function of the twist up to a constant and a power of the norm of Q.
Inverting a product of ramified ratios gives a bound at each p-adic embedding.

## Main definitions and results

* `ClassField.AutChar.lValueNormRatioProd`, `New.Data.HasAbsUpToNormPower`: ratios of Hecke values, and the absolute
  value of a function of the twist up to a constant and a power of the norm of Q.
* `New.Data.CriticalPair.isTameFor_mul_and_lValueProd_eq`: for a ramified pair with character ν and
  a twist ξ, the character νξ and its inverse are tame, and their products of `L`-values are
  expressed by the ratios of Hecke values.

Notions from other files:
* `New.Data.MFoldTwist`: a twist ϑ whose tame part has ψ_wⁿ non-trivial for all w in Q and
  1 ≤ n ≤ m.
* `New.Data.CriticalPair`: an integer 1 ≤ z ≤ t and a character ν of weight −c, z ≤ c ≤ 4b, with
  tame part supported on the chosen places.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open Exchange

open ProductFormula

noncomputable section

namespace New.Data

open Finset Fintype Exchange Rows Modulus MulChar

variable {P : Parameters} {D : Data P} {c c' : D.MFoldTwist → ℂ}

/-- The residue ring of `ϖ^e · Q` has cardinality `(∏_{w chosen} N w)^e * ϑ.normQ`.
Here `ϑ.normQ = ∏_{w ∈ ϑ.Q} N w` and `(ϖ)` is the product of the chosen places. -/
lemma card_residueRing_twistModulus (e : ℕ) (ϑ : D.TameChar) :
    Fintype.card (D.twistModulus ϑ e).ResidueRing =
      (∏ i : (i : Fin 2) × D.ChosenPlace i, (D.chosenPlace i).q) ^ e * ϑ.normQ := by
  -- the places of `Q` in `D.levelPlaces ϑ` are the elements of `ϑ.Q`
  have h_twist :
      ∏ i : (D.levelPlaces ϑ).TwistIndex, ((D.levelPlaces ϑ).twistPlace i).q = ϑ.normQ :=
    prod_coe_sort ϑ.Q FinPlace.q
  rw [LevelPlaces.card_levelModulus_residueRing, h_twist]
  rfl

section Moduli

variable {f f' : D.MFoldTwist → ℝ}

/-- The character `ν` of a pair and its inverse have the same `L`-function away from the chosen
places and their conjugates. -/
lemma CriticalPair.L_inv (p : D.CriticalPair) :
    p.character⁻¹.L {w : FinPlace D.E | D.IsChosen w} =
      p.character.L {w : FinPlace D.E | D.IsChosen w} :=
  p.hasWeight.L_inv p.tamePart_eq_one

/-- For the character `ν` of a critical pair and a tame character `ϑ` of modulus `Q`, the character
`ν ϑ` and its inverse have the same `L`-function away from the chosen places, the places of `Q` and
their conjugates. -/
lemma CriticalPair.L_mul_inv (p : D.CriticalPair) (ϑ : D.TameChar) :
    (p.character * ϑ.toAutChar)⁻¹.L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) =
      (p.character * ϑ.toAutChar).L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) := by
  refine (p.hasWeight.mul ϑ.hasWeight).L_inv fun w hw ↦ ?_
  simp [p.tamePart_eq_one w (fun h ↦ hw (.inl h)), ϑ.tamePart_eq_one w (fun h ↦ hw (.inr h))]

/-- The real norm-ratio product over `1 ≤ i ≤ z` for `p = (ν, z)`, regarded as a complex number,
is the product of `CriticalPair.ratio` at `p.lowerPoint i = (ν, i)` with sign `1`. The former name
`ofReal_lRatioProd` named the coercion of the product defined for the chosen places. -/
lemma CriticalPair.ofReal_lValueNormRatioProd (p : D.CriticalPair) (ϑ : D.TameChar) :
    (p.character.lValueNormRatioProd ϑ.toAutChar {w : FinPlace D.E | D.IsChosen w} ϑ.Q p.z : ℂ) =
      ∏ z ∈ Icc 1 p.z, (p.lowerPoint z).ratio ϑ := by
  rw [AutChar.lValueNormRatioProd, Complex.ofReal_prod]
  exact prod_congr rfl fun z hz ↦ by
    simp [CriticalPair.ratio, AutChar.lValueNormRatio, CriticalPair.lowerPoint, mem_Icc.1 hz]

/-- For a critical pair `p` (a character `ν = p.character` and an integer `z = p.z`) and a tame
character `ϑ` with places `ϑ.Q`, the number `lValueProd` up to `z` for `(ν ϑ)⁻¹` and the chosen
places together with `ϑ.Q` is a product of three factors. They are `lValueProd` for `ν` and the
chosen places, `ϑ.normQ ^ z ^ 2`, and the square of the product of ratios
of Hecke L-values. -/
lemma CriticalPair.lValueProd_mul_inv_eq (p : D.CriticalPair) (ϑ : D.TameChar) :
    lValueProd ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) (p.character * ϑ.toAutChar)⁻¹ p.z =
      lValueProd {w : FinPlace D.E | D.IsChosen w} p.character p.z * (ϑ.normQ : ℝ) ^ p.z ^ 2 *
        p.character.lValueNormRatioProd ϑ.toAutChar {w : FinPlace D.E | D.IsChosen w} ϑ.Q p.z ^ 2 := by
  have h_inv : lValueProd {w : FinPlace D.E | D.IsChosen w} p.character⁻¹ p.z =
      lValueProd {w : FinPlace D.E | D.IsChosen w} p.character p.z := by simp [lValueProd, p.L_inv]
  have h_eq :
      (lValueProd ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) (p.character * ϑ.toAutChar)⁻¹ p.z : ℂ) =
        (ϑ.normQ : ℂ) ^ p.z ^ 2 *
          (lValueProd {w : FinPlace D.E | D.IsChosen w} p.character p.z *
            (p.character.lValueNormRatioProd ϑ.toAutChar {w : FinPlace D.E | D.IsChosen w} ϑ.Q p.z : ℂ) ^ 2) := by
    simpa [prod_pow, ← p.ofReal_lValueNormRatioProd, h_inv] using p.lValueProd_eq_mul_prod_ratio_sq 1 ϑ
  rw [mul_left_comm, ← mul_assoc] at h_eq
  exact_mod_cast h_eq

/-- At the powers of the trivial twist the product of the ratios of Hecke values is `1`.
The former name `lRatioProd_one_pow` used the product specialized to the chosen places. -/
lemma CriticalPair.lValueNormRatioProd_one_pow (p : D.CriticalPair) (n : ℕ) :
    let ξ := (1 : D.MFoldTwist).pow n
    p.character.lValueNormRatioProd ξ.toAutChar {w : FinPlace D.E | D.IsChosen w} ξ.Q p.z = 1 := by
  simp only [AutChar.lValueNormRatioProd]
  refine prod_eq_one fun z hz ↦ ?_
  -- the ratio at the trivial twist is `L / L`, and it is not zero
  have h_ne : p.character⁻¹.L {w : FinPlace D.E | D.IsChosen w} z ≠ 0 := by
    simpa [CriticalPair.ratio, AutChar.lValueNormRatio, CriticalPair.lowerPoint, mem_Icc.1 hz,
      TameChar.pow, toAutChar_one_and_toTwist_one_and_Q_one]
      using (p.lowerPoint z).ratio_ne_zero ((1 : D.MFoldTwist).pow n) 1
  simp [AutChar.lValueNormRatio, TameChar.pow, toAutChar_one_and_toTwist_one_and_Q_one, h_ne]

variable (D c f) in
/-- `c` has absolute value `f` up to a norm power: `‖c ϑ‖² = C (Nm Q)ᵏ (f ϑ)²` for all `m`-fold
twists `ϑ`, with `Q` the modulus of `ϑ` and with a real `C` independent of `ϑ`. The case `C = 0`,
where `c` vanishes for all twists, is allowed. -/
def HasAbsUpToNormPower (k : ℤ) : Prop :=
  ClassField.HasAbsUpToNormPower (fun ϑ : D.MFoldTwist ↦ ϑ.normQ) c f k

variable (D c f) in
/-- The modulus law with an integer exponent supplied by the proof of the law. -/
abbrev HasAbsUpToSomeNormPower : Prop :=
  ∃ k : ℤ, D.HasAbsUpToNormPower c f k

/-- If `c` has absolute value `f` up to a norm power and `c'` has absolute value `f'` up to a norm
power, then `c * c'` has absolute value `f * f'` up to a norm power. -/
lemma HasAbsUpToSomeNormPower.mul (hcf : D.HasAbsUpToSomeNormPower c f)
    (hcf' : D.HasAbsUpToSomeNormPower c' f') : D.HasAbsUpToSomeNormPower (c * c') (f * f') :=
  ClassField.HasAbsUpToSomeNormPower.mul (fun ϑ ↦ by simp [prod_eq_zero_iff]) hcf hcf'

/-- A function of the twist whose squared norm is a constant times a power of the norm of `𝔪 = ϖᵉ Q`
has absolute value `1` up to a norm power. -/
lemma HasAbsUpToSomeNormPower.of_norm_sq_eq_mul_card_zpow (e : ℕ) (C : ℝ) (k : ℤ)
    (hc : ∀ ϑ : D.MFoldTwist, ‖c ϑ‖ ^ 2 = C * card (D.twistModulus ϑ e).ResidueRing ^ k) :
    D.HasAbsUpToSomeNormPower c 1 := by
  refine ⟨k, C * (((∏ i, (D.chosenPlace i).q) ^ e : ℕ) : ℝ) ^ k, fun ϑ ↦ ?_⟩
  simp [hc, card_residueRing_twistModulus, mul_zpow, mul_assoc]

lemma HasAbsUpToSomeNormPower.one : D.HasAbsUpToSomeNormPower 1 1 :=
  ClassField.HasAbsUpToSomeNormPower.one _

lemma HasAbsUpToSomeNormPower.const (a : ℂ) : D.HasAbsUpToSomeNormPower (fun _ : D.MFoldTwist ↦ a) 1 :=
  ClassField.HasAbsUpToSomeNormPower.const _ a

lemma HasAbsUpToSomeNormPower.inv (h : D.HasAbsUpToSomeNormPower c f) : D.HasAbsUpToSomeNormPower c⁻¹ f⁻¹ :=
  ClassField.HasAbsUpToSomeNormPower.inv h

/-- If each `γ a` has absolute value `F a` up to a norm power, then the product of the `γ a` has as
absolute value up to a norm power the product of the `F a`. -/
lemma HasAbsUpToSomeNormPower.prod {A : Type} {s : Finset A} {γ : A → D.MFoldTwist → ℂ}
    {F : A → D.MFoldTwist → ℝ} (h : ∀ a ∈ s, D.HasAbsUpToSomeNormPower (γ a) (F a)) :
    D.HasAbsUpToSomeNormPower (∏ a ∈ s, γ a) (∏ a ∈ s, F a) :=
  ClassField.HasAbsUpToSomeNormPower.prod (fun ϑ ↦ by simp [prod_eq_zero_iff]) h

/-- At a fixed norm exponent, divide by the value at the trivial twist to cancel the constant. -/
lemma HasAbsUpToNormPower.norm_div_eq {c : D.MFoldTwist → ℂ} {f : D.MFoldTwist → ℝ}
    {k : ℤ} (h_abs : D.HasAbsUpToNormPower c f k) (hf_one : f 1 = 1)
    (hf : ∀ ϑ : D.MFoldTwist, 0 ≤ f ϑ) (hc : c 1 ≠ 0) (ϑ : D.MFoldTwist) :
    ‖c ϑ / c 1‖ = (ϑ.normQ : ℝ) ^ (k / 2 : ℝ) * f ϑ :=
  ClassField.HasAbsUpToNormPower.norm_div_eq h_abs (by simp [toAutChar_one_and_toTwist_one_and_Q_one])
    hf_one hf hc ϑ

/-- Let `p = (ν, z)` be a critical pair, `e ≠ 0`, and `c` a complex function of the `m`-fold twist
`ϑ`. Write `Q` for the modulus of `ϑ` and `𝔪 = ϖᵉ Q`, with `(ϖ)` the product of the chosen places.
Suppose `‖c ϑ‖²` is a constant `C` times `lValueProd` up to `z` for `(ν ϑⁿ)⁻¹` and the places of
`𝔪`. Then `‖c ϑ‖² = C' N(Q)ᵏ (f ϑ)²` with `C'` and `k` independent of `ϑ`, where `f ϑ` is the
product `AutChar.lValueNormRatioProd` of the ratios of Hecke values at `ϑⁿ`. -/
lemma CriticalPair.hasAbsUpToNormPower_of_norm_sq_eq_lValueProd {c : D.MFoldTwist → ℂ}
    (p : D.CriticalPair) (e : ℕ) [NeZero e] (n : ℕ) {C : ℝ}
    (hc : ∀ ϑ : D.MFoldTwist, ‖c ϑ‖ ^ 2 =
      C * lValueProd (D.twistModulus ϑ e).places (p.character * ϑ.toAutChar ^ n)⁻¹ p.z) :
    D.HasAbsUpToSomeNormPower c (fun ϑ : D.MFoldTwist ↦
      let ξ := ϑ.pow n
      p.character.lValueNormRatioProd ξ.toAutChar {w : FinPlace D.E | D.IsChosen w} ξ.Q p.z) := by
  refine ⟨(p.z ^ 2 : ℕ), C * lValueProd {w | D.IsChosen w} p.character p.z, fun ϑ ↦ ?_⟩
  let ξ := ϑ.pow n
  have h_prod : lValueProd ({w | D.IsChosen w} ∪ ϑ.Q) (p.character * ϑ.toAutChar ^ n)⁻¹ p.z =
      lValueProd {w | D.IsChosen w} p.character p.z * (ϑ.normQ : ℝ) ^ p.z ^ 2 *
        p.character.lValueNormRatioProd ξ.toAutChar {w : FinPlace D.E | D.IsChosen w} ξ.Q p.z ^ 2 :=
    p.lValueProd_mul_inv_eq ξ
  rw [hc, places_twistModulus, h_prod, zpow_natCast]
  ring

variable (D) in
/-- `F` is the product of the ratios of Hecke values of a ramified pair at the `n`-th powers of the
twists, for some `1 ≤ n ≤ m`. -/
def IsRamifiedRatio (F : D.MFoldTwist → ℝ) : Prop :=
  ∃ (p : D.CriticalPair) (n : D.LiftIndex), p.IsRamified ∧
    ∀ ϑ : D.MFoldTwist,
      let ξ := ϑ.pow n
      F ϑ = p.character.lValueNormRatioProd ξ.toAutChar {w : FinPlace D.E | D.IsChosen w} ξ.Q p.z

/-- At a twist of coprime modulus, each reciprocal ratio indexed by `s` contributes
at most `exp (D.t * ρ)`, and the modulus power contributes norm one.
The product is bounded by `exp (s.card * (D.t * ρ))`. -/
lemma norm_padic_inv_rpow_mul_prod_le {A : Type} {s : Finset A}
    {R : A → D.MFoldTwist → ℝ} (hR : ∀ a ∈ s, D.IsRamifiedRatio (R a))
    (ι : PrimePadicIso) (ϑ : D.MFoldTwist) (hϑ : (ι.prime : ℕ).Coprime ϑ.normQ)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h_ram : ∀ (j : D.LiftIndex) (p : D.CriticalPair) (u : ℤˣ), p.IsRamified →
      ‖ι.iso (p.ratio (ϑ.powTwist j) u)⁻¹‖ ≤ Real.exp ρ) (e : ℤ) :
    ‖ι.iso ((((ϑ.normQ : ℝ) ^ (e / 2 : ℝ) * ∏ a ∈ s, R a ϑ : ℝ) : ℂ)⁻¹)‖ ≤
      Real.exp (s.card * (D.t * ρ)) := by
  have h_factor (a : A) (ha : a ∈ s) : ‖ι.iso (((R a ϑ : ℝ) : ℂ)⁻¹)‖ ≤ Real.exp (D.t * ρ) := by
    obtain ⟨p, j, hp, h_eq⟩ := hR a ha
    rw [h_eq, p.ofReal_lValueNormRatioProd, ← prod_inv_distrib, map_prod, norm_prod]
    calc _ ≤ ∏ z ∈ Icc 1 p.z, Real.exp ρ :=
          prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun z _ ↦ h_ram j (p.lowerPoint z) 1 hp)
      _ = Real.exp (p.z * ρ) := by
        rw [prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by exact_mod_cast p.z_mem.2) hρ)
  have h_unit : ‖ι.iso (((ϑ.normQ : ℝ) ^ (e / 2 : ℝ) : ℝ) : ℂ)‖ = 1 := by
    simpa using ι.norm_map_ofReal_nat_rpow_eq_one hϑ ((e : ℚ) / 2)
  rw [Complex.ofReal_mul, mul_inv, map_mul, norm_mul, map_inv₀, norm_inv,
    h_unit, inv_one, one_mul, Complex.ofReal_prod, ← prod_inv_distrib, map_prod, norm_prod]
  calc _ ≤ ∏ a ∈ s, Real.exp (D.t * ρ) := prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) h_factor
    _ = _ := by rw [prod_const, ← Real.exp_nat_mul]

/-- A function `G` of the twist that is a ramified ratio (`IsRamifiedRatio`) is nonnegative at every
`m`-fold twist `ϑ`. -/
lemma IsRamifiedRatio.nonneg {G : D.MFoldTwist → ℝ} (h : D.IsRamifiedRatio G)
    (ϑ : D.MFoldTwist) : 0 ≤ G ϑ := by
  obtain ⟨p, n, -, h_eq⟩ := h
  rw [h_eq, AutChar.lValueNormRatioProd]
  exact prod_nonneg fun _ _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)

lemma IsRamifiedRatio.apply_one {G : D.MFoldTwist → ℝ} (h : D.IsRamifiedRatio G) : G 1 = 1 := by
  obtain ⟨p, n, -, h_eq⟩ := h
  rw [h_eq, p.lValueNormRatioProd_one_pow]

lemma quotientPair_character (n : D.LiftIndex) (i : ℕ) :
    (D.quotientPair n).character = D.untwistedLiftChar (i + n) / D.untwistedLiftChar i := by
  simp [quotientPair, untwistedLiftChar, pow_add, ← mul_assoc]

/-- The tame part of `quotientPair n` is nontrivial exactly at the chosen places, since
`1 ≤ n ≤ m`. -/
lemma isRamified_quotientPair (n : D.LiftIndex) : (D.quotientPair n).IsRamified := by
  intro w
  exact D.chiMLocal_zpow_ne_one_iff_isChosen (n.val : ℤ) (by grind [n.2]) (by grind [n.2]) w

variable (D) in
/-- The product of the ratios of Hecke values of the character
`D.untwistedLiftChar j / D.untwistedLiftChar i` at the twist `ϑ ^ (j - i)` (truncated subtraction),
over the points `1 ≤ z ≤ t`. The characters `D.untwistedLiftChar j = D.chiZero * (υ ^ (-D.gap) *
D.chiM) ^ j` of U(1)(𝔸), with `υ = WeilData.upsilonU1`, form a geometric progression. -/
noncomputable def quotientRatio (i j : ℕ) (ϑ : D.MFoldTwist) : ℝ :=
  let ξ := ϑ.pow (j - i)
  (D.untwistedLiftChar j / D.untwistedLiftChar i).lValueNormRatioProd
    ξ.toAutChar {w : FinPlace D.E | D.IsChosen w} ξ.Q D.t

/-- The ratio comparing lifts `i` and `i + n` is the norm-ratio product of the critical pair for
their character quotient. The former name `quotientRatio_add_eq_lRatioProd` used the product
specialized to the chosen places. -/
lemma quotientRatio_add_eq_lValueNormRatioProd (n : D.LiftIndex) (i : ℕ) (ϑ : D.MFoldTwist) :
    let ξ := ϑ.pow n
    D.quotientRatio i (i + n) ϑ =
      (D.quotientPair n).character.lValueNormRatioProd
        ξ.toAutChar {w : FinPlace D.E | D.IsChosen w} ξ.Q (D.quotientPair n).z := by
  rw [quotientRatio, Nat.add_sub_cancel_left, quotientPair_character n i]
  rfl

/-- For `i < j ≤ m`, `D.quotientRatio i j` is a ramified ratio (`IsRamifiedRatio`), with
`n = j − i`. It is the product of the ratios of Hecke values of
`D.untwistedLiftChar j / D.untwistedLiftChar i` at the powers ϑ^(j − i). -/
lemma isRamifiedRatio_quotientRatio {i j : ℕ} (hij : i < j) (hj : j ≤ D.m) :
    D.IsRamifiedRatio (D.quotientRatio i j) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hij
  let dist : D.LiftIndex := ⟨n + 1, n.succ_pos, by omega⟩
  exact ⟨D.quotientPair dist, dist, isRamified_quotientPair dist,
    quotientRatio_add_eq_lValueNormRatioProd dist i⟩

end Moduli

/-- For every nonzero `a` modulo `𝔪₀ = ϖQ`, there is a `c` with `χ (1 + c * a) ≠ 0` and
`χ (1 + c * a) ≠ 1`. Tameness gives the product of local characters for `χ`, nontrivial at each
place of the squarefree modulus `𝔪₀`. -/
lemma isPrimitiveMulChar_of_isTameFor {ϑ : D.TameChar} {ν : AutChar D.E}
    {γ : NumberField.InfinitePlace D.E → ℤ} {χ : MulChar (D.twistModulus ϑ 1).ResidueRing ℂ}
    (h_tame : IsTameFor (D.twistModulus ϑ 1) ν γ χ) : IsPrimitiveMulChar χ := by
  -- Some residue of `a` is nonzero, say at `w`, and `ψ w x ≠ 1` for some unit `x`. Choose `c` so
  -- that `1 + c * a` is `x` at `w` and `1` at the other places.
  intro a ha
  obtain ⟨-, ψ, -, hψ, hχ⟩ := h_tame
  obtain ⟨w, hw, ha'⟩ : ∃ᵉ (w : FinPlace D.E) (hw : w ∈ (D.twistModulus ϑ 1).places),
      modulusResidue (D.twistModulus ϑ 1) hw a ≠ 0 := by
    -- The modulus is a product of distinct primes: Chinese remainder theorem, for `a` as a
    -- `1 × 1` matrix.
    by_contra! h_zero
    simpa [← Matrix.ext_iff, ha, h_zero] using
      matrix_eq_iff_map_modulusResidue_eq (x := !![a]) (y := 0) (D.levelPlaces ϑ).apart.injective
        (D.levelPlaces ϑ).ideal_levelModulus_one
  obtain ⟨x, hx⟩ : ∃ x : (ResField w)ˣ, ψ w x ≠ 1 := ne_one_iff.1 ((hψ w).2 hw)
  obtain ⟨b, hb⟩ : ∃ b : NumberField.RingOfIntegers D.E,
      modulusResidue (D.twistModulus ϑ 1) hw (Ideal.Quotient.mk (D.twistModulus ϑ 1).ideal b) =
        (x - 1) / modulusResidue (D.twistModulus ϑ 1) hw a :=
    algebraMap_ResField_surjective w ((x - 1) / modulusResidue (D.twistModulus ϑ 1) hw a)
  -- `c` is `b` times the idempotent that is `1` at `w` and `0` elsewhere.
  let c : (D.twistModulus ϑ 1).ResidueRing :=
    Modulus.reduction (D.twistModulus ϑ 1) ⟨idem {w}, idem_mem_Ô {w}⟩ *
      Ideal.Quotient.mk (D.twistModulus ϑ 1).ideal b
  have h_self : modulusResidue (D.twistModulus ϑ 1) hw (1 + c * a) = x := by simp [c, hb, ha']
  have h_other (v : (D.twistModulus ϑ 1).places) (hv : v ≠ ⟨w, hw⟩) :
      modulusResidue (D.twistModulus ϑ 1) v.2 (1 + c * a) = 1 := by
    have h_ne : v.1 ≠ w := fun h ↦ hv (Subtype.ext h)
    simp [c, h_ne]
  have h_apply : χ (1 + c * a) = ψ w x := by
    rw [hχ, charOfTamePart_apply, finprod_eq_single _ (Subtype.mk w hw), h_self]
    intro v hv
    simp [h_other v hv]
  exact ⟨c, by simp [h_apply, apply_eq_zero_iff], by rwa [h_apply]⟩

/-- For a ramified critical pair with character `ν` of weight `-negWeight`, a twist `ξ` of modulus
`Q` and `e ≠ 0`, the character `ν ξ` is tame for `𝔪 = ϖᵉ Q` with weight `-negWeight`: its tame part
`ψ = p.tamePart * ξ.tamePart` is non-trivial exactly at the places of `𝔪`, and its character on
`O_E / 𝔪` is `charOfTamePart 𝔪 ψ = ∏_{w ∣ 𝔪} ψ_w`. -/
lemma CriticalPair.isTameFor_mul (p : D.CriticalPair) (hp : p.IsRamified) (ξ : D.Twist) (e : ℕ)
    [NeZero e] :
    IsTameFor (D.twistModulus ξ.toTameChar e) (p.character * ξ.toAutChar)
      (fun τ : NumberField.InfinitePlace D.E ↦ -p.negWeight τ)
      (charOfTamePart (D.twistModulus ξ.toTameChar e) (p.tamePart * ξ.tamePart)) := by
  exact isTameFor_of_hasWeight ξ (by simpa using p.hasWeight.mul ξ.hasWeight) hp

/-- For a ramified critical pair with character `ν` of weight `-negWeight`, a twist `ξ` of modulus
`Q` and `e ≠ 0`, the character `(ν ξ)⁻¹` is tame for `𝔪 = ϖᵉ Q` with weight `negWeight`. -/
lemma CriticalPair.isTameFor_mul_inv (p : D.CriticalPair) (hp : p.IsRamified) (ξ : D.Twist) (e : ℕ)
    [NeZero e] :
    IsTameFor (D.twistModulus ξ.toTameChar e) (p.character * ξ.toAutChar)⁻¹
      (fun τ : NumberField.InfinitePlace D.E ↦ p.negWeight τ)
      (charOfTamePart (D.twistModulus ξ.toTameChar e) (p.tamePart * ξ.tamePart))⁻¹ := by
  simpa [Pi.neg_def] using (p.isTameFor_mul hp ξ e).inv

/-- For a critical pair `(ν, z)`, a twist `ξ` of modulus `Q`, `e ≠ 0` and a sign, the number
`lValueProd` up to `z` for `(ν ξ) ^ sign` and the places of `𝔪 = ϖᵉ Q` equals the number for `ν` and
the chosen places, times `N(Q) ^ z ^ 2` and the square of the product of the ratios of Hecke
values. -/
lemma CriticalPair.lValueProd_mul_zpow_eq (p : D.CriticalPair) (ξ : D.Twist) (e : ℕ) [NeZero e]
    (sign : ℤˣ) :
    lValueProd (D.twistModulus ξ.toTameChar e).places ((p.character * ξ.toAutChar) ^ sign.val) p.z =
      lValueProd {w : FinPlace D.E | D.IsChosen w} p.character p.z *
        (ξ.normQ : ℝ) ^ p.z ^ 2 *
          p.character.lValueNormRatioProd ξ.toAutChar {w : FinPlace D.E | D.IsChosen w} ξ.Q p.z ^ 2 := by
  rw [places_twistModulus, ← p.lValueProd_mul_inv_eq]
  obtain rfl | rfl := Int.units_eq_one_or sign
  · simp only [Units.val_one, zpow_one, lValueProd, p.L_mul_inv]
  · simp

/-- Let `p = (ν, z)` be a ramified critical pair of `D` of weight `-negWeight`, so the tame part of
`ν` is non-trivial exactly at the chosen places. Let `ξ` be a twist, a tame character whose tame
part is non-trivial at each place of its modulus `Q`. Let `𝔪 = ϖᵉ Q` with `e ≠ 0`, where `ϖ` is the
product of the chosen places. Then `ν ξ` and its inverse are tame for `𝔪`: they have weights
`-negWeight` and `negWeight`, tame part non-trivial exactly at the places of `𝔪`, and character
`charOfTamePart` (or its inverse). For both of them, `lValueProd` equals that for `ν` and the chosen
places, times `ξ.normQ ^ z ^ 2` and the square of `AutChar.lValueNormRatioProd`, the product of the ratios of Hecke
values. -/
theorem CriticalPair.isTameFor_mul_and_lValueProd_eq (p : D.CriticalPair) (hp : p.IsRamified)
    (ξ : D.Twist) (e : ℕ) [NeZero e] :
    IsTameFor (D.twistModulus ξ.toTameChar e) (p.character * ξ.toAutChar)
      (fun τ : NumberField.InfinitePlace D.E ↦ -p.negWeight τ)
      (charOfTamePart (D.twistModulus ξ.toTameChar e) (p.tamePart * ξ.tamePart)) ∧
    IsTameFor (D.twistModulus ξ.toTameChar e) (p.character * ξ.toAutChar)⁻¹
      (fun τ : NumberField.InfinitePlace D.E ↦ p.negWeight τ)
      (charOfTamePart (D.twistModulus ξ.toTameChar e) (p.tamePart * ξ.tamePart))⁻¹ ∧
    ∀ sign : ℤˣ,
      lValueProd (D.twistModulus ξ.toTameChar e).places ((p.character * ξ.toAutChar) ^ sign.val) p.z
        =
        lValueProd {w : FinPlace D.E | D.IsChosen w} p.character p.z *
          (ξ.normQ : ℝ) ^ p.z ^ 2 *
          p.character.lValueNormRatioProd ξ.toAutChar {w : FinPlace D.E | D.IsChosen w} ξ.Q p.z ^ 2 :=
  ⟨p.isTameFor_mul hp ξ e, p.isTameFor_mul_inv hp ξ e, p.lValueProd_mul_zpow_eq ξ e⟩

/-- For a ramified critical pair `(ν, z)`, `1 ≤ n ≤ m` and `e ≠ 0`, the character `(ν ϑⁿ)⁻¹` is tame
for the modulus `twistModulus ϑ e = ϖᵉ Q` ((ϖ) the product of the chosen places, Q the modulus of
ϑ), with weight `negWeight`. -/
lemma CriticalPair.isTameFor_inv_mul_pow (p : D.CriticalPair) (hp : p.IsRamified) (e : ℕ) [NeZero e]
    (n : D.LiftIndex) (ϑ : D.MFoldTwist) :
    IsTameFor (D.twistModulus ϑ e) (p.character * ϑ.toAutChar ^ n.val)⁻¹
      (fun τ : NumberField.InfinitePlace D.E ↦ p.negWeight τ)
      (charOfTamePart (D.twistModulus ϑ e) (p.tamePart * ϑ.tamePart ^ n.val))⁻¹ := by
  obtain ⟨-, h_inv, -⟩ := p.isTameFor_mul_and_lValueProd_eq hp (ϑ.powTwist n) e
  exact h_inv

end New.Data

end
