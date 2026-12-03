module

public import AutomorphicTheory.ThetaLift.DescentPair.RallisOperator
public import AutomorphicTheory.ThetaLift.DescentPair.ThetaLift
public import Foundations.LinearAlgebra.General.Groups.IndexOfProduct
public import AutomorphicTheory.ThetaLift.SiegelWeil.RallisInner.SharpData
public import New.NumberTheory.Twists.TwistConductorPlaces
public import New.NumberTheory.Levels.LevelM.ChosenIdeles
public import New.YoungDiagram.Grids.TargetParameter
public import New.AutomorphicForm.Levels.TwistLevels
public import New.AutomorphicForm.Spaces.GradedLiftSpaces
public import New.AutomorphicForm.FormSpaces.PrincipalForms
public import New.ThetaLift.SingleLifts.DescentPairOfData
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import New.YoungDiagram.Indices.RowIndices
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import New.YoungDiagram.Indices.LiftRanks
public import New.AutomorphicForm.Levels.SourceLevel
public import New.AutomorphicForm.Levels.SourceForms
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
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
public import AutomorphicTheory.ThetaLift.DescentPair.LiftPairings -- shake: keep

/-!
# The lift from W_j and its Rallis inner product

The restriction of the lift of the descent pair to the principal level on
`W_j` is `Data.singleLift`. The Rallis formula expresses the Gram form of
this lift in terms of the coset series and the mass of the block datum.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

open PoincareMap

noncomputable section

namespace New

section ThetaLift

open Set MulChar Space stdLevel DescentPair

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar)

/-- The lift `Θ_{j,ξ}`, for the tame character `ξ = ϑ`, from the forms of level `J_M` on `W_j` to
the forms on `V_j`. It is the restriction of the lift `Θ_W` of the pair `D.descentPair ϑ j`, and `0`
for `j` outside `1, …, m`. -/
noncomputable def Data.singleLift (j : ℕ) :
    D.PrincipalForm (D.spaceW j) →ₗ[ℂ] (D.descentPair ϑ j).FormV :=
  if hj : j ∈ D.LiftIndex then
    (D.descentPair ϑ j).thetaLiftAtPrincipalLevel (D.fitsParams_descentPair ϑ ⟨j, hj⟩)
  else 0

/-- For `1 ≤ j ≤ m`, the lift `D.singleLift ϑ j` is the theta lift of the pair
`D.descentPair ϑ j`. -/
lemma Data.singleLift_apply (j : D.LiftIndex) (y : D.PrincipalForm (D.spaceW j)) :
    D.singleLift ϑ j y = (D.descentPair ϑ j).thetaLift (D.fitsParams_descentPair ϑ j) y.val :=
  LinearMap.congr_fun (dite_eq_left j.property) y

end ThetaLift

/-!
## The lift from W_j, adjoint to the descent

`Θ_{j,ξ}` with `ξ = ϑ`, or `Θ_j` for short, is the lift `D.singleLift ϑ j`, and
`J_M = levelOf D.chosenPlace ⊥` is the level of the forms `D.PrincipalForm`.
-/

section AdjointLift

open Matrix Finset Fintype SiegelWeil Rows Space DescentPair LevelPlaces Fin Function Sum AutChar

attribute [local instance low] Fintype.ofFinite

namespace Data

variable {P : Parameters} (D : Data P)

section FixedTwist

variable (ϑ : D.TameChar)

/-- The term of a coset `γ` in Rallis' formula for two forms `y'`, `y` of principal level on a space
`V` of rank `r`, such as `W_j`. It is `mc(γ)⟨y', R(γ)y⟩` (`ThetaLift.SiegelWeil.cosetTerm`), with the
vacuum coefficient `mc` (the matrix coefficient of the vacuum vector of the Weil representation) for
the rank `r + t = card (D.Y 1)` of `V_j` and the second character `(D.descentPair ϑ j).charV` of the
pair, divided by the number of `(r + t) × r` matrices modulo `π_M Q = D.twistModulus ϑ 1`. Here
`γ` is a coset of finite points modulo those that are integral away from the places of `π_M Q` and
their conjugates. -/
abbrev rallisTerm {s : D.RowIndex → ℤˣ} (j : ℕ) (V : Space D.E D.RowIndex s)
    (y' y : D.PrincipalForm V)
    (γ : Gf D.E D.RowIndex ⧸ localLevel D.RowIndex (D.twistModulus ϑ 1).places.conjClosureᶜ) : ℂ :=
  cosetTerm (card (D.Y 1)) (D.descentPair ϑ j).charV (D.twistModulus ϑ 1).places.conjClosureᶜ y'.val
    y.val γ /
    card (D.Y 1 × D.RowIndex → (D.twistModulus ϑ 1).ResidueRing)

/-- The series `∑_γ mc(γ) γ` of Rallis' formula for the `j`-th lift with the tame character `ϑ`, on
functions on the adelic points of a unitary group of rank `r` with signs `s`. It is
`ThetaLift.SiegelWeil.rallisSeries` for the rank `r + t = card (D.Y 1)` of `V_j`, the character
`(D.descentPair ϑ j).charV`, and the places off `π_M Q = D.twistModulus ϑ 1` and its conjugate. -/
abbrev liftSeries {s : D.RowIndex → ℤˣ} (j : ℕ) : (UnitaryGroups.G D.E s → ℂ) → UnitaryGroups.G D.E s → ℂ :=
  rallisSeries (card (D.Y 1)) (D.descentPair ϑ j).charV (D.twistModulus ϑ 1).places.conjClosureᶜ

/-- The rank `r + t` of `V_j` exceeds twice the rank `r` of `W_j`. -/
lemma two_mul_card_rowIndex_lt : 2 * card D.RowIndex < card (D.RowIndex ⊕ Fin D.t) := by
  grind [card_rowIndex, card_rowIndex_sum_fin]

/-- The series `D.liftSeries ϑ j` of a form of level `J_M` on a space `V` of rank `r` is a form of
level `J_M` on `V`. -/
lemma liftSeries_spec {s : D.RowIndex → ℤˣ} (j : ℕ)
    {V : Space D.E D.RowIndex s} (y : D.PrincipalForm V) :
    V.IsForm (FormKernel.ofHC D.paramW s) (D.liftSeries ϑ j ⇑y.val) ∧
      HasLevel (D.liftSeries ϑ j ⇑y.val) (levelOf D.chosenPlace ⊥) := by
  -- The block datum is sharp for `J_M`. So off `π_M Q` the character is unramified, and `J_M`
  -- contains the integral points.
  have h_sharp := (D.descentPair ϑ j).isSharp_blockDatum (.inr nonempty_modulus_places)
  exact rallisSeries_form_level D.two_mul_card_rowIndex_lt
    h_sharp.isUnramifiedOn h_sharp.inf_supportedOn_le
    (levelOf_le_stdLevel.trans stdLevel_le_localLevel)
    (mem_levelSpace_formRep_iff.1 y.property)

/-- Fix a tame character `ϑ`, a lift index `j` and a space `V` of rank `r` with signs `s`. The forms
`D.PrincipalForm V` are those on `V` of the fixed parameter of `D` and of the level `J_M`,
principal at the chosen places and maximal elsewhere. Let `x`, `y`, `z` be such forms, with `z` the
series `D.liftSeries ϑ j y = ∑_γ mc(γ) γ y`. Here `γ` runs over the finite points of `U(V)` modulo
those integral away from `D.twistModulus ϑ 1` (the product of the chosen places and the places of
`ϑ`) and its conjugate, taken at representatives supported away from these places, and
`mc(γ) = vacuumCoeff (r + t) charV γ = (charV(det γ) · finMultiplier(γ) ^ (r + t))⁻¹`, for the rank
`r + t = card (D.Y 1)` of `V_j` and the character `charV` on that side of the `j`-th pair. Then
`⟨x, z⟩` is the sum of the terms `mc(γ) ⟨x, γ y⟩` (`ThetaLift.SiegelWeil.cosetTerm`). -/
lemma hasSum_cosetTerm_of_eq_liftSeries {s : D.RowIndex → ℤˣ} {j : ℕ}
    {V : Space D.E D.RowIndex s} (x : D.PrincipalForm V) {y z : D.PrincipalForm V}
    (hz : ⇑z.val = D.liftSeries ϑ j ⇑y.val) :
    HasSum (cosetTerm (card (D.Y 1)) (D.descentPair ϑ j).charV
      (D.twistModulus ϑ 1).places.conjClosureᶜ x.val y.val)
      (inner ℂ x z) :=
  V.hasSum_cosetTerm_of_eq_rallisSeries (D.descentPair ϑ j).charV
    (D.twistModulus ϑ 1).places.conjClosureᶜ D.two_mul_card_rowIndex_lt x hz

/-- The Rallis operator sends `y` to the principal-level form with underlying function
`D.liftSeries ϑ j ⇑y.val`. -/
def rallisOperator {s : D.RowIndex → ℤˣ} (j : ℕ) (V : Space D.E D.RowIndex s) :
    Module.End ℂ (D.PrincipalForm V) :=
  let O := D.descentPair ϑ j
  let h_sharp := O.isSharp_blockDatum (.inr nonempty_modulus_places)
  V.rallisOperatorAtLevel _ _ O.charV (D.twistModulus ϑ 1).places.conjClosureᶜ
    D.two_mul_card_rowIndex_lt h_sharp.isUnramifiedOn h_sharp.inf_supportedOn_le
      (levelOf_le_stdLevel.trans stdLevel_le_localLevel)

/-- The underlying function of `D.rallisOperator ϑ j V y` is `D.liftSeries ϑ j ⇑y.val`. -/
lemma coe_rallisOperator_apply {s : D.RowIndex → ℤˣ} (j : ℕ) (V : Space D.E D.RowIndex s)
    (y : D.PrincipalForm V) :
    ⇑(D.rallisOperator ϑ j V y).val = D.liftSeries ϑ j ⇑y.val := rfl

/-- The matrix coefficient `⟨x, R y⟩` of `R = D.rallisOperator ϑ j V` is the sum of the terms
`mc(γ) ⟨x, γ y⟩` (`ThetaLift.SiegelWeil.cosetTerm`). -/
lemma hasSum_inner_rallisOperator {s : D.RowIndex → ℤˣ} (j : ℕ) (V : Space D.E D.RowIndex s)
    (x y : D.PrincipalForm V) :
    HasSum (cosetTerm (card (D.Y 1)) (D.descentPair ϑ j).charV
      (D.twistModulus ϑ 1).places.conjClosureᶜ x.val y.val)
      (inner ℂ x (D.rallisOperator ϑ j V y)) :=
  D.hasSum_cosetTerm_of_eq_liftSeries ϑ x (D.coe_rallisOperator_apply ϑ j V y)

/-- Adjointness for 1 ≤ j ≤ m: the class sum inner product of the lift `D.singleLift ϑ j y` with a
form Ξ on V_j equals the Petersson product on W_j of y with the descent θΞ, the class sum
`(D.descentPair ϑ j).normalizedDescent Ξ` for the pair (W_j, V_j). -/
theorem inner_singleLift {j : D.LiftIndex} (y : D.PrincipalForm (D.spaceW j))
    (Ξ : (D.descentPair ϑ j).FormV) :
    inner ℂ (D.singleLift ϑ j y) Ξ = (D.spaceW j).petersson y.val
      ((D.descentPair ϑ j).normalizedDescent Ξ) := by
  rw [D.singleLift_apply]
  exact (D.descentPair ϑ j).inner_thetaLift (D.fitsParams_descentPair ϑ j) y.val Ξ

/-- The adjoint of the theta lift `D.singleLift ϑ j` sends a form `Ξ` on `V_j` to the form on `W_j`
whose function on the adelic group `U(W_j)(𝔸)` is `θ Ξ`: at `g` it is the sum, over the classes `h`
of `U(V_j)` at the level of `Ξ`, of the conjugate theta kernel at `(g, h)` applied to `Ξ(h)`, each
class divided by the order of its automorphism group. -/
theorem coe_adjoint_singleLift {j : D.LiftIndex} (Ξ : (D.descentPair ϑ j).FormV) :
    (((D.singleLift ϑ j).adjoint Ξ).val : UnitaryGroups.G D.E (D.signsW j) → ℂ) =
      (D.descentPair ϑ j).normalizedDescent Ξ := by
  let O : DescentPair D.E D.RowIndex (D.RowIndex ⊕ Fin D.t) := D.descentPair ϑ j
  -- The form `θ Ξ` has level `J_M`: integral points with trivial reduction fix it.
  have h_level : HasLevel (O.normalizedDescent Ξ) (levelOf D.chosenPlace ⊥) := by
    rintro _ ⟨k, hk : stdLevel.reduceFamily O.chosenPlace k = 1, rfl⟩ g
    change O.normalizedDescent Ξ (g * (1, k.val)) = O.normalizedDescent Ξ g
    simpa using O.normalizedDescent_mul_eq_normalizedDescent_formAction k hk Ξ g
  let descentForm : D.PrincipalForm (D.spaceW j) :=
    ⟨⟨O.normalizedDescent Ξ, O.isForm_normalizedDescent (D.fitsParams_descentPair ϑ j) Ξ⟩,
      mem_levelSpace_formRep_iff.2 h_level⟩
  have h_eq : (D.singleLift ϑ j).adjoint Ξ = descentForm := ext_inner_left ℂ fun y ↦ by
    rw [LinearMap.adjoint_inner_right, inner_singleLift, Submodule.coe_inner, inner_eq_petersson]
  rw [h_eq]

/-- The lift is integration against the kernel: the lift of a form `y` of level `J_M` on `W_j` is
the integral over `g` in `[U(W_j)]` of `y(g)` times the form `ThetaLift.DescentPair.vectorKernelForm` at
`g`. -/
theorem singleLift_eq_integral {j : D.LiftIndex} (y : D.PrincipalForm (D.spaceW j)) :
    D.singleLift ϑ j y = ∫ g : UnitaryGroups.G D.E (D.signsW j),
      y.val g • (D.descentPair ϑ j).vectorKernelForm g ∂(D.spaceW j).quotMeasure :=
  (D.singleLift_apply ϑ j y).trans
    ((D.descentPair ϑ j).thetaLift_eq_integral (D.fitsParams_descentPair ϑ j) y.val)

/-- The vanishing of the normalized descent is membership in the orthogonal complement of
the image of the theta lift at principal level. -/
theorem normalizedDescent_eq_zero_iff_mem_orthogonal_range {j : D.LiftIndex}
    (Ξ : (D.descentPair ϑ j).FormV) :
    (D.descentPair ϑ j).normalizedDescent Ξ = 0 ↔ Ξ ∈ (LinearMap.range (D.singleLift ϑ j))ᗮ := by
  rw [LinearMap.orthogonal_range, LinearMap.mem_ker, ← D.coe_adjoint_singleLift]
  exact ⟨fun h ↦ Subtype.ext (Subtype.ext h), fun h ↦ by rw [h]; rfl⟩

/-- For `1 ≤ j ≤ m`, a form `Ξ` on `V_j` has descent `θ Ξ = 0` exactly when it is orthogonal to the
lifts of all forms of level `J_M` on `W_j`. -/
theorem normalizedDescent_eq_zero_iff {j : D.LiftIndex} (Ξ : (D.descentPair ϑ j).FormV) :
    (D.descentPair ϑ j).normalizedDescent Ξ = 0 ↔
      ∀ y : D.PrincipalForm (D.spaceW j), inner ℂ (D.singleLift ϑ j y) Ξ = 0 := by
  rw [D.normalizedDescent_eq_zero_iff_mem_orthogonal_range, Submodule.mem_orthogonal]
  constructor
  · intro h y
    exact h _ (LinearMap.mem_range_self _ _)
  · rintro h _ ⟨y, rfl⟩
    exact h y

/-- The function `ofAlgForm` on the adelic group of `V_j`, applied to the algebraic form
`D.singleLift ϑ j y`, is the theta lift `formLift` of `y`. -/
lemma ofAlgForm_singleLift {j : D.LiftIndex} (y : D.PrincipalForm (D.spaceW j)) :
    ofAlgForm (D.descentPair ϑ j).paramV 1 (D.singleLift ϑ j y).val =
      formLift (D.descentPair ϑ j).pairThetaKernel (FormKernel.ofHC D.paramW (D.signsW j))
        (FormKernel.ofWeight (stdSpace D.E (D.RowIndex ⊕ Fin D.t))
          (D.descentPair ϑ j).columnCount (D.descentPair ϑ j).detExp
          (D.descentPair ϑ j).isHCParam_paramV)
        ((D.descentPair ϑ j).fockDatum (highestVector (D.descentPair ϑ j).columnCount
          (D.descentPair ϑ j).paramV))
        y.val := by
  rw [D.singleLift_apply]
  exact (D.descentPair ϑ j).ofAlgForm_thetaLift (D.fitsParams_descentPair ϑ j) y.val

end FixedTwist

/-- Let `ϑ` be a tame character, that is a weight `0` character of `U(1)(𝔸)` that is at most tamely
ramified, at a finite set of places, and let `j` lie in `D.LiftIndex`, the integers `1, …, m` for
the number `m = D.m` of lifts of the data. Then the theta lift `D.singleLift ϑ j` by the `j`-th pair
twisted by `ϑ` is injective. -/
theorem singleLift_injective (ϑ : D.TameChar) {j : D.LiftIndex} :
    Injective (D.singleLift ϑ j) := by
  -- The block datum is sharp for `J_M`, so Rallis' formula gives the injectivity of the lift `L`.
  let O : DescentPair D.E D.RowIndex (D.RowIndex ⊕ Fin D.t) := D.descentPair ϑ j
  let L : O.FormW D.paramW →ₗ[ℂ]
      (stdSpace D.E (D.RowIndex ⊕ Fin D.t)).Form (typeKernel O.paramV 1) :=
    formLift O.pairThetaKernel (typeKernel D.paramW O.signs) (typeKernel O.paramV 1)
      (O.fockDatum (highestVector O.columnCount O.paramV))
  have h_rallis := (rallis_inner_product_cosetTerm_spec (S := D.spaceW j)
    (T := stdSpace D.E (D.RowIndex ⊕ Fin D.t)) (D.fitsParams_descentPair ϑ j).isEdge
    D.two_mul_card_rowIndex_lt).2
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
  have h_inj : L y.val = 0 → y.val = 0 :=
    (h_rallis O.charW O.charV (O.isSharp_blockDatum (.inr nonempty_modulus_places)) y.val
      (mem_levelSpace_formRep_iff.1 y.property)).left
  have h_up : ofAlgForm O.paramV 1 (D.singleLift ϑ j y).val = L y.val := D.ofAlgForm_singleLift ϑ y
  have h_zero : L y.val = 0 := Subtype.ext (by rw [← h_up, hy]; exact map_zero _)
  exact Subtype.ext (h_inj h_zero)

/-- Include the Weyl module dimension in the supplied Rallis coefficient. -/
def singleLiftRallisFactor (j : D.LiftIndex) (C : ℂ) : ℂ :=
  C * card (WeylIndex (D.Y 1) (D.descentPair .one j).columnCount)

/-- The Petersson normalization of the real datum for a single lift. -/
noncomputable def singleLiftPeterssonRallisFactor (j : D.LiftIndex) : ℂ :=
  let O := D.descentPair .one j
  rallisPeterssonFactor (stdSpace D.E (D.RowIndex ⊕ Fin D.t)) (fun _ ↦ Exchange.negCount O.signs)
    (fun w ↦ (Fintype.card (D.RowIndex ⊕ Fin D.t) / 2 : ℕ) + O.weight w)
    (typeKernel D.paramW O.signs) (O.fockPoly (highestVector O.columnCount O.paramV))

private lemma rallisGramFactor_descentPair_eq (ϑ : D.TameChar) (j : D.LiftIndex) :
    (D.descentPair ϑ j).rallisGramFactor D.paramW =
      D.singleLiftRallisFactor j (D.singleLiftPeterssonRallisFactor j) *
        (stdLevelIndex (D.descentPair ϑ j).levelGroup * (D.descentPair ϑ j).blockMass) := by
  rw [← mul_assoc]
  rfl

/-- For `1 ≤ j ≤ m` there is a constant `A ≠ 0` such that for every tame character `ϑ` the Gram form
`⟨Θ_j x, Θ_j y⟩` of the theta lift `Θ_j = D.singleLift ϑ j` on the forms of level `J_M` on `W_j` is
`A` times `gramFactor` times the sum over `γ` of `mc(γ)⟨x, γ y⟩ / #matrices`. Here
`π_M Q = D.twistModulus ϑ 1` is the product of the chosen places and the places of `ϑ`. The index
`γ` runs over the finite points (`Gf`) of `U(W_j)` modulo the subgroup `localLevel` of those that
are integral away from the places of `π_M Q` and their conjugates. The coefficient is
`mc(γ) = (charV(det γ) · finMultiplier(γ) ^ (r + t))⁻¹`, with `r + t` the rank of `V_j` and
`#matrices` the number of `(r + t) × r` matrices modulo `π_M Q`. -/
theorem hasSum_rallisTerm_inner_singleLift (j : D.LiftIndex) :
    let A := D.singleLiftRallisFactor j (D.singleLiftPeterssonRallisFactor j)
    A ≠ 0 ∧ ∀ (ϑ : D.TameChar) (x y : D.PrincipalForm (D.spaceW j)),
      HasSum (fun γ : Gf D.E D.RowIndex ⧸ localLevel D.RowIndex
        (D.twistModulus ϑ 1).places.conjClosureᶜ ↦
          A * (D.descentPair ϑ j).gramFactor * D.rallisTerm ϑ j (D.spaceW j) x y γ)
        (inner ℂ (D.singleLift ϑ j x) (D.singleLift ϑ j y)) := by
  intro A
  have hC : D.singleLiftPeterssonRallisFactor j ≠ 0 :=
    (rallis_inner_product_cosetTerm_spec (S := D.spaceW j)
      (T := stdSpace D.E (D.RowIndex ⊕ Fin D.t)) (D.fitsParams_descentPair .one j).isEdge
      D.two_mul_card_rowIndex_lt).1
  refine ⟨mul_ne_zero hC NeZero.out, fun ϑ x y ↦ ?_⟩
  let O := D.descentPair ϑ j
  have h_lift : D.singleLift ϑ j =
      O.thetaLiftAtPrincipalLevel (D.fitsParams_descentPair ϑ j) := dite_eq_left j.property
  rw [h_lift]
  have h_gram := O.hasSum_inner_thetaLiftAtPrincipalLevel (D.fitsParams_descentPair ϑ j)
    D.two_mul_card_rowIndex_lt (O.isSharp_blockDatum (.inr nonempty_modulus_places)) x y
  refine h_gram.congr_fun fun q ↦ ?_
  rw [D.rallisGramFactor_descentPair_eq ϑ j, O.stdLevelIndex_mul_blockMass]
  dsimp [A, rallisTerm]
  have h_rank : card (D.Y 1) = card (D.RowIndex ⊕ Fin D.t) := by
    simp only [← Nat.card_eq_fintype_card]
    rfl
  have h_count : card (D.Y 1 × D.RowIndex → (D.twistModulus ϑ 1).ResidueRing) =
      card ((D.RowIndex ⊕ Fin D.t) × D.RowIndex → (O.levelModulus 1).ResidueRing) := by
    simp only [← Nat.card_eq_fintype_card]
    rfl
  have h_term : cosetTerm (card (D.RowIndex ⊕ Fin D.t)) O.charV
        (D.twistModulus ϑ 1).places.conjClosureᶜ x.val y.val q =
      cosetTerm (card (D.RowIndex ⊕ Fin D.t)) O.charV
        (O.levelModulus 1).places.conjClosureᶜ x.val y.val q := rfl
  rw [h_rank, h_count, h_term]
  simp only [div_eq_mul_inv, ← mul_assoc]
  exact mul_right_comm (A * O.gramFactor) _ _

/-- Multiply the supplied Rallis factor by the factor at the fixed places. -/
def singleLiftGramFactor (j : D.LiftIndex) (A : ℂ) : ℂ :=
  A * (D.descentPair .one j).chosenFactor

/-- The normalized factor gives the Gram sum from the Rallis sum with a supplied coefficient. -/
lemma singleLiftGramFactor_spec (j : D.LiftIndex) {A : ℂ} (hA : A ≠ 0)
    (h_gram : ∀ (ϑ : D.TameChar) (x y : D.PrincipalForm (D.spaceW j)),
      HasSum (fun γ : Gf D.E D.RowIndex ⧸ localLevel D.RowIndex
        (D.twistModulus ϑ 1).places.conjClosureᶜ ↦
          A * (D.descentPair ϑ j).gramFactor * D.rallisTerm ϑ j (D.spaceW j) x y γ)
        (inner ℂ (D.singleLift ϑ j x) (D.singleLift ϑ j y))) :
    let c := D.singleLiftGramFactor j A;
    c ≠ 0 ∧ ∀ (ϑ : D.TameChar) (x y : D.PrincipalForm (D.spaceW j)),
      HasSum (fun γ : Gf D.E D.RowIndex ⧸ localLevel D.RowIndex
        (D.twistModulus ϑ 1).places.conjClosureᶜ ↦
          c * (D.descentPair ϑ j).twistFactor *
            cosetTerm (card (D.Y 1)) (D.descentPair ϑ j).charV
              (D.twistModulus ϑ 1).places.conjClosureᶜ x.val y.val γ)
        (inner ℂ (D.singleLift ϑ j x) (D.singleLift ϑ j y)) := by
  refine ⟨mul_ne_zero hA (chosenFactor_ne_zero _),
    fun ϑ x y ↦ (h_gram ϑ x y).congr_fun fun γ ↦ ?_⟩
  -- The chosen places and the ranks do not depend on `ϑ`.
  have h_factor : (D.descentPair ϑ j).gramFactor / card
    (D.Y 1 × D.RowIndex → (D.twistModulus ϑ 1).ResidueRing) =
      (D.descentPair .one j).chosenFactor * (D.descentPair ϑ j).twistFactor :=
    (D.descentPair ϑ j).gramFactor_div_card
  rw [singleLiftGramFactor, mul_assoc A, ← h_factor, rallisTerm]
  ring

/-- The Gram constant is the Petersson factor times
`card (WeylIndex (D.Y 1) (D.descentPair .one j).columnCount)` times
`(D.descentPair .one j).chosenFactor`. -/
noncomputable def singleLiftGramConstant (j : D.LiftIndex) : ℂ :=
  D.singleLiftGramFactor j (D.singleLiftRallisFactor j (D.singleLiftPeterssonRallisFactor j))

/-- The Gram form of one lift, term by term: for `1 ≤ j ≤ m`, on the forms of level `J_M` on the
rank `r` space `W_j` of the data `D`, `⟨Θ_j x, Θ_j y⟩ = ∑_γ c_j c_Q mc(γ) ⟨x, γ y⟩`, with
`Θ_j = D.singleLift ϑ j` the theta lift to the definite space `V_j` of rank `r + t`. The constant
`c_j ≠ 0` does not depend on the tame character `ϑ`. With `Q` the places of `ϑ`, `c_Q` is
`ThetaLift.DescentPair.twistFactor`. The sum runs over the finite points of `U(W_j)` modulo those that are
integral away from the places of `π_M Q = D.twistModulus ϑ 1` and their conjugates. As in
`ThetaLift.SiegelWeil.cosetTerm`, a coset is represented by a point `γ` supported away from these places,
which acts by right translation. Its coefficient `mc(γ) = (charV(det γ) · finMultiplier(γ) ^
(r + t))⁻¹` (`ThetaLift.SiegelWeil.vacuumCoeff`) is that by which `γ` changes the matrix coefficient of
the unramified vector of the Weil representation, for the character
`charV = (D.descentPair ϑ j).charV` on the side of `V_j`. -/
theorem hasSum_inner_singleLift (j : D.LiftIndex) :
    let c := D.singleLiftGramConstant j
    c ≠ 0 ∧ ∀ (ϑ : D.TameChar) (x y : D.PrincipalForm (D.spaceW j)),
      HasSum (fun γ : Gf D.E D.RowIndex ⧸ localLevel D.RowIndex
        (D.twistModulus ϑ 1).places.conjClosureᶜ ↦
          c * (D.descentPair ϑ j).twistFactor *
            cosetTerm (card (D.Y 1)) (D.descentPair ϑ j).charV
              (D.twistModulus ϑ 1).places.conjClosureᶜ x.val y.val γ)
        (inner ℂ (D.singleLift ϑ j x) (D.singleLift ϑ j y)) := by
  obtain ⟨hA, h_gram⟩ := D.hasSum_rallisTerm_inner_singleLift j
  exact D.singleLiftGramFactor_spec j hA h_gram

/-- **Norm of one lift.** For `1 ≤ j ≤ m` there is a constant `c_j ≠ 0` such that for every tame
character `ϑ` the lift `Θ_j = D.singleLift ϑ j` satisfies `Θ_j^* Θ_j = c_j c_Q R` on the forms of
level `J_M` on `W_j`. Here `c_Q` is `ThetaLift.DescentPair.twistFactor` and `R` is the series of Rallis'
formula (`New.Data.rallisOperator`). -/
theorem adjoint_singleLift_comp_eq (j : D.LiftIndex) :
    let c := D.singleLiftGramConstant j
    c ≠ 0 ∧ ∀ ϑ : D.TameChar,
      (D.singleLift ϑ j).adjoint ∘ₗ D.singleLift ϑ j =
        (c * (D.descentPair ϑ j).twistFactor) • D.rallisOperator ϑ j (D.spaceW j) := by
  intro c
  refine ⟨(D.hasSum_inner_singleLift j).1, fun ϑ ↦ ?_⟩
  let O := D.descentPair ϑ j
  let : Module.Finite ℂ (O.PrincipalFormW D.paramW) :=
    (inferInstance : Module.Finite ℂ (D.PrincipalForm (D.spaceW j)))
  let h_sharp := O.isSharp_blockDatum (.inr nonempty_modulus_places)
  have h_lift : D.singleLift ϑ j =
      O.thetaLiftAtPrincipalLevel (D.fitsParams_descentPair ϑ j) := dite_eq_left j.property
  have h_factor : O.rallisGramFactor D.paramW = c * O.twistFactor := by
    rw [D.rallisGramFactor_descentPair_eq ϑ j, O.stdLevelIndex_mul_blockMass, O.gramFactor_div_card]
    exact (mul_assoc _ _ _).symm
  have h_comp : (D.singleLift ϑ j).adjoint ∘ₗ D.singleLift ϑ j =
      (O.thetaLiftAtPrincipalLevel (D.fitsParams_descentPair ϑ j)).adjoint ∘ₗ
        O.thetaLiftAtPrincipalLevel (D.fitsParams_descentPair ϑ j) :=
    congrArg (fun L : D.PrincipalForm (D.spaceW j) →ₗ[ℂ] O.FormV ↦ L.adjoint ∘ₗ L) h_lift
  have h_right : O.rallisGramFactor D.paramW • O.rallisOperator D.paramW
        D.two_mul_card_rowIndex_lt h_sharp =
      (c * O.twistFactor) • D.rallisOperator ϑ j (D.spaceW j) := by
    rw [h_factor]
    rfl
  exact h_comp.trans ((O.adjoint_thetaLiftAtPrincipalLevel_comp_eq (D.fitsParams_descentPair ϑ j)
    D.two_mul_card_rowIndex_lt h_sharp).trans h_right)

/-- The lift `D.singleLift ϑ j` commutes with the finite group `D.chosenGL = ∏ GL_r(k_w)` of the
chosen places, which acts on the forms on `W_j` by `New.Data.principalRep` and on the forms on `V_j`
by `ThetaLift.DescentPair.formAction`. -/
theorem singleLift_principalRep (ϑ : D.TameChar) {j : D.LiftIndex} (s : D.chosenGL)
    (y : D.PrincipalForm (D.spaceW j)) :
    D.singleLift ϑ j (D.principalRep (D.spaceW j) s y) =
      (D.descentPair ϑ j).formAction s (D.singleLift ϑ j y) := by
  rw [D.singleLift_apply, D.singleLift_apply]
  exact (D.descentPair ϑ j).thetaLift_formRep (D.fitsParams_descentPair ϑ j) _
    (reduceFamily_liftResidue (w := D.chosenPlace) s) y.val

end Data

end AdjointLift

end New

end
