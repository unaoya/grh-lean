module

public import AutomorphicTheory.ThetaLift.Grid.Paths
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
public import AutomorphicTheory.ThetaLift.Chains.LiftLawsModuloN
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

* `ClassField.AutChar.lValueNormRatioProd`, `ClassField.HasAbsUpToNormPower`: ratios of Hecke values, and the absolute
  value of a function of the twist up to a constant and a power of the norm of Q.
* `ClassField.CriticalPair.isTameFor_mul` and `ClassField.CriticalPair.lValueProd_mul_zpow_eq`:
  the twisted character of a ramified pair is tame, and its product of `L`-values is expressed by
  ratios of Hecke values.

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

namespace AutomorphicForm.LevelPlaces

open Finset

/-- The residue ring of the level has cardinality given by the chosen and twisting prime norms. -/
lemma card_levelModulus_ofFamilyAndFinset {E I : Type} [Field E] [CMType E] [Fintype I]
    (w : I → FinPlace E) (Q : Finset (FinPlace E))
    (h : IsConjApart (Sum.elim w (Subtype.val : ↥Q → FinPlace E))) (e : ℕ) :
    Fintype.card ((ofFamilyAndFinset w Q h).levelModulus e).ResidueRing =
      (∏ i, (w i).q) ^ e * ∏ v ∈ Q, v.q := by
  rw [card_levelModulus_residueRing]
  exact congrArg ((∏ i, (w i).q) ^ e * ·) (prod_coe_sort Q FinPlace.q)

end AutomorphicForm.LevelPlaces

namespace ClassField.CriticalPair

open Finset

variable {E : Type} [Field E] [CMType E] {allowed : Set (FinPlace E)}
  {pointUpper levelModulus : ℕ} {weightUpper : ℝ}

/-- The character `ν` of a pair and its inverse have the same `L`-function away from the chosen
places and their conjugates. -/
lemma L_inv (p : CriticalPair E allowed pointUpper weightUpper) :
    p.character⁻¹.L allowed =
      p.character.L allowed :=
  p.hasWeight.L_inv p.tamePart_eq_one

/-- The real norm-ratio product over `1 ≤ i ≤ z` for `p = (ν, z)`, regarded as a complex number,
is the product of `CriticalPair.ratio` at `p.lowerPoint i = (ν, i)` with sign `1`. The former name
`ofReal_lRatioProd` named the coercion of the product defined for the chosen places. -/
lemma ofReal_lValueNormRatioProd (p : CriticalPair E allowed pointUpper weightUpper) (ϑ : TameChar E levelModulus) :
    (p.character.lValueNormRatioProd ϑ.toAutChar allowed ϑ.Q p.z : ℂ) =
      ∏ z ∈ Icc 1 p.z, (p.lowerPoint z).ratio ϑ := by
  rw [AutChar.lValueNormRatioProd, Complex.ofReal_prod]
  exact prod_congr rfl fun z hz ↦ by
    simp [ratio, AutChar.lValueNormRatio, lowerPoint, mem_Icc.1 hz]

/-- For a critical pair `p` (a character `ν = p.character` and an integer `z = p.z`) and a tame
character `ϑ` with places `ϑ.Q`, the number `lValueProd` up to `z` for `(ν ϑ)⁻¹` and the chosen
places together with `ϑ.Q` is a product of three factors. They are `lValueProd` for `ν` and the
chosen places, `ϑ.normQ ^ z ^ 2`, and the square of the product of ratios
of Hecke L-values. -/
lemma lValueProd_mul_inv_eq (p : CriticalPair E allowed pointUpper weightUpper)
    (ϑ : TameChar E levelModulus) (hAllowed : allowed.Finite)
    (hDisjoint : Disjoint allowed (ϑ.Q : Set (FinPlace E))) :
    lValueProd (allowed ∪ ϑ.Q) (p.character * ϑ.toAutChar)⁻¹ p.z =
      lValueProd allowed p.character p.z * (ϑ.normQ : ℝ) ^ p.z ^ 2 *
        p.character.lValueNormRatioProd ϑ.toAutChar allowed ϑ.Q p.z ^ 2 := by
  have h_inv : lValueProd allowed p.character⁻¹ p.z =
      lValueProd allowed p.character p.z := by simp [lValueProd, p.L_inv]
  have h_eq :
      (lValueProd (allowed ∪ ϑ.Q) (p.character * ϑ.toAutChar)⁻¹ p.z : ℂ) =
        (ϑ.normQ : ℂ) ^ p.z ^ 2 *
          (lValueProd allowed p.character p.z *
            (p.character.lValueNormRatioProd ϑ.toAutChar allowed ϑ.Q p.z : ℂ) ^ 2) := by
    simpa [prod_pow, ← p.ofReal_lValueNormRatioProd, h_inv] using p.lValueProd_eq_mul_prod_ratio_sq 1 ϑ hAllowed hDisjoint
  rw [mul_left_comm, ← mul_assoc] at h_eq
  exact_mod_cast h_eq

/-- At the powers of the trivial twist the product of the ratios of Hecke values is `1`.
The former name `lRatioProd_one_pow` used the product specialized to the chosen places. -/
lemma lValueNormRatioProd_one_pow {m : ℕ} (p : CriticalPair E allowed pointUpper weightUpper)
    (n : ℕ) (hAllowed : allowed.Finite) :
    let ξ := (1 : MFoldTwist E levelModulus m).pow n
    p.character.lValueNormRatioProd ξ.toAutChar allowed ξ.Q p.z = 1 := by
  have h_ne (z : ℕ) (hz : z ∈ Icc 1 p.z) : p.character⁻¹.L allowed z ≠ 0 :=
    p.hasWeight.inv.L_ne_zero hAllowed (neg_ne_zero.2 p.neg_negWeight_ne_zero) (by
      exact_mod_cast (mem_Icc.1 hz).1)
  have hQ : ((1 : MFoldTwist E levelModulus m).pow n).Q = ∅ := rfl
  have h_char : ((1 : MFoldTwist E levelModulus m).pow n).toAutChar = (1 : AutChar E) ^ n := rfl
  dsimp only
  rw [hQ, Finset.coe_empty, h_char, one_pow]
  exact p.character.lValueNormRatioProd_one_empty allowed p.z h_ne

end ClassField.CriticalPair

namespace ClassField.HasAbsUpToNormPower

/-- The exponents add when two norm laws for the same family of twists are multiplied. -/
lemma mul_twistNorm {E : Type} [Field E] [CMType E] {M m : ℕ}
    {c c' : MFoldTwist E M m → ℂ} {f f' : MFoldTwist E M m → ℝ} {k k' : ℤ}
    (hc : HasAbsUpToNormPower (fun ϑ : MFoldTwist E M m ↦ ϑ.normQ) c f k)
    (hc' : HasAbsUpToNormPower (fun ϑ : MFoldTwist E M m ↦ ϑ.normQ) c' f' k') :
    HasAbsUpToNormPower (fun ϑ : MFoldTwist E M m ↦ ϑ.normQ) (c * c') (f * f') (k + k') := by
  obtain ⟨C, h⟩ := hc
  obtain ⟨C', h'⟩ := hc'
  refine ⟨C * C', fun t ↦ ?_⟩
  have ht : (t.normQ : ℝ) ≠ 0 := by simp [Finset.prod_eq_zero_iff]
  rw [Pi.mul_apply, Pi.mul_apply, norm_mul, mul_pow, h, h', _root_.zpow_add₀ ht]
  ring

/-- A common multiplier between residue-ring orders and modulus norms changes only the constant. -/
lemma of_norm_sq_eq_mul_card_zpow {E T : Type} [Field E] [CMType E]
    (M : T → Modulus E) (q : T → ℕ) (a : ℕ)
    (h_card : ∀ i, Fintype.card (M i).ResidueRing = a * q i)
    (C : ℝ) (k : ℤ) {c : T → ℂ}
    (hc : ∀ i, ‖c i‖ ^ 2 = C * Fintype.card (M i).ResidueRing ^ k) :
    ClassField.HasAbsUpToNormPower q c 1 k := by
  refine ⟨C * (a : ℝ) ^ k, fun i ↦ ?_⟩
  simp [hc, h_card, mul_zpow, mul_assoc]

end ClassField.HasAbsUpToNormPower

namespace ClassField

open Finset

variable {E : Type} [Field E] [CMType E] {levelModulus m : ℕ}

/-- A ratio attached to a ramified critical pair at a power of each twist. -/
def IsRamifiedRatio (allowed : Set (FinPlace E)) (pointUpper : ℕ) (weightUpper : ℝ)
    (F : MFoldTwist E levelModulus m → ℝ) : Prop :=
  ∃ (p : CriticalPair E allowed pointUpper weightUpper) (n : Set.Icc 1 m), p.IsRamified ∧
    ∀ ϑ : MFoldTwist E levelModulus m,
      let ξ := ϑ.pow n.val
      F ϑ = p.character.lValueNormRatioProd ξ.toAutChar allowed ξ.Q p.z

variable {allowed : Set (FinPlace E)} {pointUpper : ℕ} {weightUpper : ℝ}
  {F : MFoldTwist E levelModulus m → ℝ}

/-- The product of ratios of absolute values is nonnegative. -/
lemma IsRamifiedRatio.nonneg (h : IsRamifiedRatio allowed pointUpper weightUpper F)
    (ϑ : MFoldTwist E levelModulus m) : 0 ≤ F ϑ := by
  obtain ⟨p, n, -, h_eq⟩ := h
  rw [h_eq, AutChar.lValueNormRatioProd]
  exact prod_nonneg fun _ _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Ramified ratios are one at the trivial twist. -/
lemma IsRamifiedRatio.apply_one (h : IsRamifiedRatio allowed pointUpper weightUpper F)
    (hAllowed : allowed.Finite) : F 1 = 1 := by
  obtain ⟨p, n, -, h_eq⟩ := h
  rw [h_eq]
  exact p.lValueNormRatioProd_one_pow (m := m) (levelModulus := levelModulus) n.val hAllowed

end ClassField

namespace ThetaLift

open Finset

variable {E : Type} [Field E] [CMType E] {levelModulus m : ℕ}

/-- The common ratio of untwisted lift characters separated by a fixed number of stages. -/
lemma quotientPair_character [WeilData E] (χ₀ χ : AutChar E) (gap i n : ℕ) :
    (WeilData.upsilonU1 ^ (-gap : ℤ) * χ) ^ n =
      untwistedLiftChar χ₀ χ gap (i + n) / untwistedLiftChar χ₀ χ gap i := by
  rw [untwistedLiftChar_eq, untwistedLiftChar_eq, pow_add, ← mul_assoc, mul_div_cancel_left]

/-- The L-value ratio of two untwisted lift characters at the power of the twist determined by
the difference between their stages. -/
noncomputable def quotientRatio (liftCharacter : ℕ → AutChar E) (allowed : Set (FinPlace E))
    (t i j : ℕ) (ϑ : MFoldTwist E levelModulus m) : ℝ :=
  let ξ := ϑ.pow (j - i)
  (liftCharacter j / liftCharacter i).lValueNormRatioProd ξ.toAutChar allowed ξ.Q t

variable {allowed : Set (FinPlace E)} {t : ℕ} {weightUpper : ℝ}
  (liftCharacter : ℕ → AutChar E)

/-- The ratio at stages `i` and `i + n` uses the pair for their quotient character. -/
lemma quotientRatio_add_eq_lValueNormRatioProd (p : CriticalPair E allowed t weightUpper)
    {i n : ℕ} (h_char : p.character = liftCharacter (i + n) / liftCharacter i) (h_z : p.z = t)
    (ϑ : MFoldTwist E levelModulus m) :
    let ξ := ϑ.pow n
    quotientRatio liftCharacter allowed t i (i + n) ϑ =
      p.character.lValueNormRatioProd ξ.toAutChar allowed ξ.Q p.z := by
  rw [quotientRatio, Nat.add_sub_cancel_left, ← h_char, h_z]

/-- At two increasing stages the ratio is ramified when the quotient pair is ramified. -/
lemma isRamifiedRatio_quotientRatio
    (pairs : Set.Icc 1 m → CriticalPair E allowed t weightUpper)
    (h_char : ∀ n i, (pairs n).character = liftCharacter (i + n.val) / liftCharacter i)
    (h_z : ∀ n, (pairs n).z = t) (h_ram : ∀ n, (pairs n).IsRamified)
    {i j : ℕ} (hij : i < j) (hj : j ≤ m) :
    IsRamifiedRatio allowed t weightUpper (quotientRatio (levelModulus := levelModulus)
      (m := m) liftCharacter allowed t i j) := by
  let dist : Set.Icc 1 m := ⟨j - i, Nat.sub_pos_of_lt hij, (Nat.sub_le j i).trans hj⟩
  have h_index : i + dist.val = j := Nat.add_sub_of_le hij.le
  refine ⟨pairs dist, dist, h_ram dist, fun ϑ ↦ ?_⟩
  have h_pair := quotientRatio_add_eq_lValueNormRatioProd (i := i) (n := dist.val)
    liftCharacter (pairs dist) (h_char dist i) (h_z dist) ϑ
  exact (congrArg (fun j' ↦ quotientRatio liftCharacter allowed t i j' ϑ) h_index).symm.trans h_pair

/-- Membership in the triangular index set supplies the bounds for the ramified ratio. -/
lemma isRamifiedRatio_of_mem_sigma
    (pairs : Set.Icc 1 m → CriticalPair E allowed t weightUpper)
    (h_char : ∀ n i, (pairs n).character = liftCharacter (i + n.val) / liftCharacter i)
    (h_z : ∀ n, (pairs n).z = t) (h_ram : ∀ n, (pairs n).IsRamified)
    {ij : Σ _ : ℕ, ℕ}
    (hij : ij ∈ (Ioc 0 m).sigma fun i : ℕ ↦ Ioc i m) :
    IsRamifiedRatio allowed t weightUpper (quotientRatio (levelModulus := levelModulus)
      (m := m) liftCharacter allowed t ij.1 ij.2) := by
  obtain ⟨h_lt, h_le⟩ := mem_Ioc.1 (mem_sigma.1 hij).2
  exact isRamifiedRatio_quotientRatio (levelModulus := levelModulus) liftCharacter pairs h_char h_z h_ram h_lt h_le

end ThetaLift

namespace New.Data

open Finset

/-- The number of pairs `1 ≤ i < j ≤ m` is `m.choose 2`.
The former name `card_sigma_Ioc_le` referred to the bound by the square of the interval size. -/
lemma card_sigma_Ioc (m : ℕ) : #((Ioc 0 m).sigma fun i : ℕ ↦ Ioc i m) = m.choose 2 := by
  simp only [Finset.card_sigma, Nat.card_Ioc, Nat.choose_two_right, ← Finset.sum_range_id]
  refine Finset.sum_bij (fun i _ ↦ m - i) ?_ ?_ ?_ ?_
  · intro i hi
    have := mem_Ioc.1 hi
    exact mem_range.2 (by omega)
  · intro i hi j hj hij
    have := (mem_Ioc.1 hi).2
    have := (mem_Ioc.1 hj).2
    omega
  · intro j hj
    have := mem_range.1 hj
    exact ⟨m - j, mem_Ioc.2 (by omega), by omega⟩
  · simp

end New.Data

namespace AutomorphicForm.LevelPlaces

open Finset Fintype Exchange Rows Modulus MulChar

/-- For every nonzero `a` modulo `𝔪₀ = ϖQ`, there is a `c` with `χ (1 + c * a) ≠ 0` and
`χ (1 + c * a) ≠ 1`. Tameness gives the product of local characters for `χ`, nontrivial at each
place of the squarefree modulus `𝔪₀`. -/
lemma isPrimitiveMulChar_of_isTameFor {E : Type} [Field E] [CMType E]
    (S : LevelPlaces E) {ν : AutChar E} {γ : NumberField.InfinitePlace E → ℤ}
    {χ : MulChar (S.levelModulus 1).ResidueRing ℂ}
    (h_tame : IsTameFor (S.levelModulus 1) ν γ χ) : IsPrimitiveMulChar χ := by
  -- Some residue of `a` is nonzero, say at `w`, and `ψ w x ≠ 1` for some unit `x`. Choose `c` so
  -- that `1 + c * a` is `x` at `w` and `1` at the other places.
  intro a ha
  obtain ⟨-, ψ, -, hψ, hχ⟩ := h_tame
  obtain ⟨w, hw, ha'⟩ : ∃ᵉ (w : FinPlace E) (hw : w ∈ (S.levelModulus 1).places),
      modulusResidue (S.levelModulus 1) hw a ≠ 0 := by
    -- The modulus is a product of distinct primes: Chinese remainder theorem, for `a` as a
    -- `1 × 1` matrix.
    by_contra! h_zero
    simpa [← Matrix.ext_iff, ha, h_zero] using
      matrix_eq_iff_map_modulusResidue_eq (x := !![a]) (y := 0) S.apart.injective
        S.ideal_levelModulus_one
  obtain ⟨x, hx⟩ : ∃ x : (ResField w)ˣ, ψ w x ≠ 1 := ne_one_iff.1 ((hψ w).2 hw)
  obtain ⟨b, hb⟩ : ∃ b : NumberField.RingOfIntegers E,
      modulusResidue (S.levelModulus 1) hw (Ideal.Quotient.mk (S.levelModulus 1).ideal b) =
        (x - 1) / modulusResidue (S.levelModulus 1) hw a :=
    algebraMap_ResField_surjective w ((x - 1) / modulusResidue (S.levelModulus 1) hw a)
  -- `c` is `b` times the idempotent that is `1` at `w` and `0` elsewhere.
  let c : (S.levelModulus 1).ResidueRing :=
    Modulus.reduction (S.levelModulus 1) ⟨idem {w}, idem_mem_Ô {w}⟩ *
      Ideal.Quotient.mk (S.levelModulus 1).ideal b
  have h_self : modulusResidue (S.levelModulus 1) hw (1 + c * a) = x := by simp [c, hb, ha']
  have h_other (v : (S.levelModulus 1).places) (hv : v ≠ ⟨w, hw⟩) :
      modulusResidue (S.levelModulus 1) v.2 (1 + c * a) = 1 := by
    have h_ne : v.1 ≠ w := fun h ↦ hv (Subtype.ext h)
    simp [c, h_ne]
  have h_apply : χ (1 + c * a) = ψ w x := by
    rw [hχ, charOfTamePart_apply, finprod_eq_single _ (Subtype.mk w hw), h_self]
    intro v hv
    simp [h_other v hv]
  exact ⟨c, by simp [h_apply, apply_eq_zero_iff], by rwa [h_apply]⟩

end AutomorphicForm.LevelPlaces

namespace ClassField.CriticalPair

open Finset Fintype Exchange Rows Modulus MulChar

variable {E : Type} [Field E] [CMType E] {allowed : Set (FinPlace E)}
  {pointUpper levelModulus : ℕ} {weightUpper : ℝ}

/-- A ramified critical pair remains tame after twisting at the additional level places. -/
lemma isTameFor_mul (p : CriticalPair E allowed pointUpper weightUpper)
    (hp : p.IsRamified) (ξ : Twist E levelModulus) (S : LevelPlaces E) [Nonempty S.ChosenIndex]
    (hChosen : Set.range S.chosenPlace = allowed)
    (hTwist : Set.range S.twistPlace = (ξ.Q : Set (FinPlace E))) (e : ℕ) [NeZero e] :
    IsTameFor (S.levelModulus e) (p.character * ξ.toAutChar)
      (fun τ : NumberField.InfinitePlace E ↦ -p.negWeight τ)
      (charOfTamePart (S.levelModulus e) (p.tamePart * ξ.tamePart)) := by
  refine ⟨S.nonempty_levelModulus_places e true, p.tamePart * ξ.tamePart,
    ?_, fun w ↦ ?_, rfl⟩
  · simpa using p.hasWeight.mul ξ.hasWeight
  have h_places : (S.levelModulus e).places = allowed ∪ (ξ.Q : Set (FinPlace E)) := by
    rw [Rows.places_levelModulus, ← hChosen, ← hTwist]
    ext x
    constructor
    · rintro ⟨i | j, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨j, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr j, rfl⟩
  have h_tame : ξ.tamePart w ≠ 1 ↔ w ∈ ξ.Q :=
    ⟨fun h ↦ not_not.mp fun hw ↦ h (ξ.tamePart_eq_one w hw), ξ.tamePart_ne_one w⟩
  have h_fixed (h : p.tamePart w ≠ 1) : ξ.tamePart w = 1 :=
    S.tamePart_eq_one_of_mem_range_chosenPlace ξ.toTameChar hTwist (hChosen.symm ▸ (hp w).1 h)
  rw [Pi.mul_apply, h_places, Set.mem_union, ← hp w, Finset.mem_coe, ← h_tame]
  by_cases h : p.tamePart w = 1
  · simp [h]
  · simp [h, h_fixed h]

/-- The inverse twist of a ramified critical pair is tame with the opposite weight. -/
lemma isTameFor_mul_inv (p : CriticalPair E allowed pointUpper weightUpper)
    (hp : p.IsRamified) (ξ : Twist E levelModulus) (S : LevelPlaces E) [Nonempty S.ChosenIndex]
    (hChosen : Set.range S.chosenPlace = allowed)
    (hTwist : Set.range S.twistPlace = (ξ.Q : Set (FinPlace E))) (e : ℕ) [NeZero e] :
    IsTameFor (S.levelModulus e) (p.character * ξ.toAutChar)⁻¹
      (fun τ : NumberField.InfinitePlace E ↦ p.negWeight τ)
      (charOfTamePart (S.levelModulus e) (p.tamePart * ξ.tamePart))⁻¹ := by
  simpa [Pi.neg_def] using (p.isTameFor_mul hp ξ S hChosen hTwist e).inv

/-- Twisting by an admissible power uses the same places of the twist in the level modulus. -/
lemma isTameFor_inv_mul_pow {m : ℕ} (p : CriticalPair E allowed pointUpper weightUpper)
    (hp : p.IsRamified) (S : LevelPlaces E) [Nonempty S.ChosenIndex]
    (hChosen : Set.range S.chosenPlace = allowed)
    (e : ℕ) [NeZero e] (n : Set.Icc 1 m) (ϑ : MFoldTwist E levelModulus m)
    (hTwist : Set.range S.twistPlace = (ϑ.Q : Set (FinPlace E))) :
    IsTameFor (S.levelModulus e) (p.character * ϑ.toAutChar ^ n.val)⁻¹
      (fun τ : NumberField.InfinitePlace E ↦ p.negWeight τ)
      (charOfTamePart (S.levelModulus e) (p.tamePart * ϑ.tamePart ^ n.val))⁻¹ :=
  p.isTameFor_mul_inv hp (ϑ.powTwist n) S hChosen hTwist e

/-- The two signs give the same product of critical L-values at the ramified places. -/
lemma lValueProd_mul_zpow_eq (p : CriticalPair E allowed pointUpper weightUpper)
    (ξ : Twist E levelModulus) (M : Modulus E) (hPlaces : M.places = allowed ∪ ξ.Q)
    (hAllowed : allowed.Finite) (hDisjoint : Disjoint allowed (ξ.Q : Set (FinPlace E)))
    (sign : ℤˣ) :
    lValueProd M.places ((p.character * ξ.toAutChar) ^ sign.val) p.z =
      lValueProd allowed p.character p.z * (ξ.normQ : ℝ) ^ p.z ^ 2 *
        p.character.lValueNormRatioProd ξ.toAutChar allowed ξ.Q p.z ^ 2 := by
  rw [hPlaces, ← p.lValueProd_mul_inv_eq ξ.toTameChar hAllowed hDisjoint]
  obtain rfl | rfl := Int.units_eq_one_or sign
  · simp only [Units.val_one, zpow_one, lValueProd, L_inv_mul (p := p) ξ.toTameChar]
  · simp

/-- A squared norm expressed by twisted L-values has the modulus exponent of the critical point. -/
lemma hasAbsUpToNormPower_of_norm_sq_eq_lValueProd {m : ℕ}
    (p : CriticalPair E allowed pointUpper weightUpper) (n : ℕ)
    (M : MFoldTwist E levelModulus m → Modulus E)
    (hPlaces : ∀ ϑ, (M ϑ).places = allowed ∪ ϑ.Q)
    (hAllowed : allowed.Finite) (hDisjoint : ∀ ϑ : MFoldTwist E levelModulus m,
      Disjoint allowed (ϑ.Q : Set (FinPlace E))) {C : ℝ} {c : MFoldTwist E levelModulus m → ℂ}
    (hc : ∀ ϑ, ‖c ϑ‖ ^ 2 = C * lValueProd (M ϑ).places
      (p.character * ϑ.toAutChar ^ n)⁻¹ p.z) :
    ClassField.HasAbsUpToNormPower (fun ϑ : MFoldTwist E levelModulus m ↦ ϑ.normQ) c
      (fun ϑ ↦ let ξ := ϑ.pow n
        p.character.lValueNormRatioProd ξ.toAutChar allowed ξ.Q p.z) ((p.z : ℤ) ^ 2) := by
  refine ⟨C * lValueProd allowed p.character p.z, fun ϑ ↦ ?_⟩
  let ξ := ϑ.pow n
  have h_prod : lValueProd (allowed ∪ ϑ.Q) (p.character * ϑ.toAutChar ^ n)⁻¹ p.z =
      lValueProd allowed p.character p.z * (ϑ.normQ : ℝ) ^ p.z ^ 2 *
        p.character.lValueNormRatioProd ξ.toAutChar allowed ξ.Q p.z ^ 2 :=
    p.lValueProd_mul_inv_eq ξ hAllowed (hDisjoint ϑ)
  rw [hc, hPlaces, h_prod, ← Nat.cast_pow (α := ℤ), zpow_natCast]
  ring

end ClassField.CriticalPair

end
