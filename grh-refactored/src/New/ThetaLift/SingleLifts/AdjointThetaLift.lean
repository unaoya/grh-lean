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

namespace ThetaLift.DescentPair

open Fintype NumberField SiegelWeil

variable {E r n : Type} [Field E] [CMType E]
  [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
  (O : DescentPair E r n) {l : InfinitePlace E → r → ℤ}

/-- The Gram factor is the contribution of the infinite and chosen places times the contribution
of the twisting places. -/
lemma rallisGramFactor_eq_chosen_mul_twist :
    O.rallisGramFactor l = O.rallisGramFactorAtChosenPlaces l * O.twistFactor := by
  simp only [rallisGramFactor, rallisGramFactorAtChosenPlaces, mul_assoc,
    O.stdLevelIndex_mul_blockMass, O.gramFactor_div_card]

variable [WeilData E]

/-- At principal level, vanishing of the normalized descent is membership in the orthogonal
complement of the image of the lift. The former name
`New.Data.normalizedDescent_eq_zero_iff_mem_orthogonal_range` referred to the standard pair. -/
theorem normalizedDescent_eq_zero_iff_mem_orthogonal_range_thetaLiftAtPrincipalLevel
    [Nonempty r] [Module.Finite ℂ (O.PrincipalFormW l)] [Module.Finite ℂ O.FormV]
    (h_fit : O.FitsParams l) (Ξ : O.FormV) :
    O.normalizedDescent Ξ = 0 ↔ Ξ ∈ (LinearMap.range (O.thetaLiftAtPrincipalLevel h_fit))ᗮ := by
  rw [LinearMap.orthogonal_range, LinearMap.mem_ker,
    ← O.coe_adjoint_thetaLiftAtPrincipalLevel h_fit Ξ]
  exact ⟨fun h ↦ Subtype.ext (Subtype.ext h), fun h ↦ by rw [h]; rfl⟩

/-- In the stable range, the real and chosen-place factor in the Gram formula is nonzero. -/
lemma rallisGramFactorAtChosenPlaces_ne_zero [Nonempty r]
    (h_fit : O.FitsParams l) (h_stable : 2 * card r < card n) :
    O.rallisGramFactorAtChosenPlaces l ≠ 0 := by
  have hC : O.rallisPeterssonFactor l ≠ 0 :=
    (rallis_inner_product_cosetTerm_spec (S := O.W) (T := stdSpace E n) h_fit.isEdge h_stable).1
  exact mul_ne_zero (mul_ne_zero hC NeZero.out) O.chosenFactor_ne_zero

/-- The pairing of two lifted forms is the Rallis sum with Gram factors at the chosen and
twisting places displayed separately. The former name `hasSum_inner_singleLift` gave the
formula for the family of standard descent pairs. -/
theorem hasSum_inner_thetaLiftAtPrincipalLevel_chosen_mul_twist [Nonempty r]
    (h_fit : O.FitsParams l) (h_stable : 2 * card r < card n)
    (h_sharp : IsSharp O.charV (O.levelModulus 1).places.conjClosure O.blockDatum.val
      (UnitaryGroups.levelOf O.chosenPlace ⊥) O.blockMass) (x y : O.PrincipalFormW l) :
    HasSum (fun q ↦ O.rallisGramFactorAtChosenPlaces l * O.twistFactor *
      cosetTerm (card n) O.charV (O.levelModulus 1).places.conjClosureᶜ x.val y.val q)
      (inner ℂ (O.thetaLiftAtPrincipalLevel h_fit x) (O.thetaLiftAtPrincipalLevel h_fit y)) := by
  simpa only [O.rallisGramFactor_eq_chosen_mul_twist] using
    O.hasSum_inner_thetaLiftAtPrincipalLevel h_fit h_stable h_sharp x y

/-- In the stable range a sharp block datum gives an injective lift on principal forms. -/
theorem thetaLiftAtPrincipalLevel_injective_of_isSharp [Nonempty r]
    (h_fit : O.FitsParams l) (h_stable : 2 * card r < card n)
    (h_sharp : IsSharp O.charV (O.levelModulus 1).places.conjClosure O.blockDatum.val
      (UnitaryGroups.levelOf O.chosenPlace ⊥) O.blockMass) :
    Function.Injective (O.thetaLiftAtPrincipalLevel h_fit) := by
  let L : O.FormW l →ₗ[ℂ] (stdSpace E n).Form (typeKernel O.paramV 1) :=
    formLift O.pairThetaKernel (typeKernel l O.signs) (typeKernel O.paramV 1)
      (O.fockDatum (highestVector O.columnCount O.paramV))
  have h_rallis := (rallis_inner_product_cosetTerm_spec (S := O.W) (T := stdSpace E n)
    h_fit.isEdge h_stable).2
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
  have h_inj : L y.val = 0 → y.val = 0 :=
    (h_rallis O.charW O.charV h_sharp y.val (Space.mem_levelSpace_formRep_iff.1 y.property)).left
  have h_up : ofAlgForm O.paramV 1 (O.thetaLiftAtPrincipalLevel h_fit y).val = L y.val :=
    O.ofAlgForm_thetaLift h_fit y.val
  have h_zero : L y.val = 0 := Subtype.ext (by rw [← h_up, hy]; exact map_zero _)
  exact Subtype.ext (h_inj h_zero)

/-- For a family of descent pairs with common Gram factor at the infinite and chosen places,
that factor is nonzero in the stable range and multiplies each twist factor in the Gram formula. -/
theorem adjoint_thetaLiftAtPrincipalLevel_comp_eq_of_commonGramFactor
    {I : Type} (A : I → DescentPair E r n) (i₀ : I) [Nonempty r]
    [∀ i, Module.Finite ℂ ((A i).PrincipalFormW l)] [∀ i, Module.Finite ℂ (A i).FormV]
    (h_fit : ∀ i, (A i).FitsParams l) (h_stable : 2 * card r < card n)
    (h_sharp : ∀ i, IsSharp (A i).charV ((A i).levelModulus 1).places.conjClosure (A i).blockDatum.val
      (UnitaryGroups.levelOf (A i).chosenPlace ⊥) (A i).blockMass)
    (h_common : ∀ i, (A i).rallisGramFactorAtChosenPlaces l = (A i₀).rallisGramFactorAtChosenPlaces l) :
    let c := (A i₀).rallisGramFactorAtChosenPlaces l
    c ≠ 0 ∧ ∀ i, ((A i).thetaLiftAtPrincipalLevel (h_fit i)).adjoint ∘ₗ
        (A i).thetaLiftAtPrincipalLevel (h_fit i) =
      (c * (A i).twistFactor) • (A i).rallisOperator l h_stable (h_sharp i) := by
  intro c
  refine ⟨(A i₀).rallisGramFactorAtChosenPlaces_ne_zero (h_fit i₀) h_stable, fun i ↦ ?_⟩
  rw [(A i).adjoint_thetaLiftAtPrincipalLevel_comp_eq (h_fit i) h_stable (h_sharp i),
    (A i).rallisGramFactor_eq_chosen_mul_twist, h_common i]

/-- The normalized descent of a form vanishes exactly when its pairing with every lift
of a principal-level form vanishes. -/
theorem normalizedDescent_eq_zero_iff_inner_thetaLiftAtPrincipalLevel_eq_zero
    [Nonempty r] [Module.Finite ℂ (O.PrincipalFormW l)] [Module.Finite ℂ O.FormV]
    (h_fit : O.FitsParams l) (Ξ : O.FormV) :
    O.normalizedDescent Ξ = 0 ↔ ∀ y : O.PrincipalFormW l,
      inner ℂ (O.thetaLiftAtPrincipalLevel h_fit y) Ξ = 0 := by
  rw [O.normalizedDescent_eq_zero_iff_mem_orthogonal_range_thetaLiftAtPrincipalLevel h_fit Ξ,
    Submodule.mem_orthogonal]
  constructor
  · intro h y
    exact h _ (LinearMap.mem_range_self _ _)
  · rintro h _ ⟨y, rfl⟩
    exact h y

end ThetaLift.DescentPair

namespace New

section ThetaLift

open Set MulChar Space stdLevel DescentPair

variable {P : Parameters} (D : Data P) (ϑ : ClassField.TameChar D.E (D.M * D.N))

/-- The lift `Θ_{j,ξ}`, for the tame character `ξ = ϑ`, from the forms of level `J_M` on `W_j` to
the forms on `V_j`. It is the restriction of the lift `Θ_W` of the pair `D.descentPair ϑ j`, and `0`
for `j` outside `1, …, m`. -/
noncomputable def Data.singleLift (j : ℕ) :
    D.PrincipalForm (signedSpace D.E (D.signsW j)) →ₗ[ℂ] (D.descentPair ϑ j).FormV :=
  if hj : j ∈ D.LiftIndex then
    (D.descentPair ϑ j).thetaLiftAtPrincipalLevel (D.fitsParams_descentPair ϑ ⟨j, hj⟩)
  else 0

end ThetaLift

/-!
## The lift from W_j, adjoint to the descent

`Θ_{j,ξ}` with `ξ = ϑ`, or `Θ_j` for short, is the lift `D.singleLift ϑ j`, and
`J_M = levelOf (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) ⊥` is the level
of the forms `D.PrincipalForm`.
-/

section AdjointLift

open Matrix Finset Fintype SiegelWeil Rows Space DescentPair LevelPlaces Fin Function Sum AutChar

attribute [local instance low] Fintype.ofFinite

/-- Appending a block larger than the original index type makes the total rank greater
than twice the original rank. -/
lemma _root_.Fintype.two_mul_card_lt_card_sum_fin {ι : Type*} [Fintype ι] {t : ℕ}
    (h : card ι < t) : 2 * card ι < card (ι ⊕ Fin t) := by
  rw [card_sum, Fintype.card_fin]
  omega

namespace Data

variable {P : Parameters} (D : Data P)

local notation "ιW" => RowBasisIndex (D.n 0) D.m

section FixedTwist

variable (ϑ : ClassField.TameChar D.E (D.M * D.N))

/-- At the principal level of `V`, the operator acts by the Rallis series of the
`j`-th descent pair. -/
def rallisOperator {s : ιW → ℤˣ} (j : ℕ) (V : Space D.E ιW s) :
    Module.End ℂ (D.PrincipalForm V) :=
  let O := D.descentPair ϑ j
  let h_sharp := O.isSharp_blockDatum (.inr ((D.levelPlaces ϑ).nonempty_levelModulus_places 1 true))
  V.rallisOperatorAtLevel _ _ O.charV ((D.levelPlaces ϑ).levelModulus 1 true).places.conjClosureᶜ
    (Fintype.two_mul_card_lt_card_sum_fin (ι := ιW) (t := D.t)
      (by
        rw [D.card_rowIndex]
        have h := D.r_add_six_le_t
        omega))
      h_sharp.isUnramifiedOn h_sharp.inf_supportedOn_le
      (levelOf_le_stdLevel.trans stdLevel_le_localLevel)

/-- The matrix coefficient `⟨x, R y⟩` of `R = D.rallisOperator ϑ j V` is the sum of the terms
`mc(γ) ⟨x, γ y⟩` (`ThetaLift.SiegelWeil.cosetTerm`). -/
lemma hasSum_inner_rallisOperator {s : ιW → ℤˣ} (j : ℕ) (V : Space D.E ιW s)
    (x y : D.PrincipalForm V) :
    HasSum (cosetTerm (card (RowStageIndex (D.n 0) D.t D.m 1)) (D.descentPair ϑ j).charV
      ((D.levelPlaces ϑ).levelModulus 1 true).places.conjClosureᶜ x.val y.val)
      (inner ℂ x (D.rallisOperator ϑ j V y)) :=
  V.hasSum_cosetTerm_of_eq_rallisSeries (D.descentPair ϑ j).charV
    ((D.levelPlaces ϑ).levelModulus 1 true).places.conjClosureᶜ
    (Fintype.two_mul_card_lt_card_sum_fin (ι := ιW) (t := D.t)
      (by
        rw [D.card_rowIndex]
        have h := D.r_add_six_le_t
        omega)) x rfl

/-- The lift is integration against the kernel: the lift of a form `y` of level `J_M` on `W_j` is
the integral over `g` in `[U(W_j)]` of `y(g)` times the form `ThetaLift.DescentPair.vectorKernelForm` at
`g`. -/
theorem singleLift_eq_integral {j : D.LiftIndex}
    (y : D.PrincipalForm (signedSpace D.E (D.signsW j))) :
    D.singleLift ϑ j y = ∫ g : UnitaryGroups.G D.E (D.signsW j),
      y.val g • (D.descentPair ϑ j).vectorKernelForm g ∂(signedSpace D.E (D.signsW j)).quotMeasure := by
  have h_lift : D.singleLift ϑ j =
      (D.descentPair ϑ j).thetaLiftAtPrincipalLevel (D.fitsParams_descentPair ϑ j) :=
    dite_eq_left j.property
  rw [h_lift]
  exact (D.descentPair ϑ j).thetaLift_eq_integral (D.fitsParams_descentPair ϑ j) y.val

end FixedTwist

/-! ## Standard data -/

variable (ϑ : ClassField.TameChar D.E (D.M * D.N)) in
/-- For `1 ≤ j ≤ m`, a form `Ξ` on `V_j` has descent `θ Ξ = 0` exactly when it is orthogonal to the
lifts of all forms of level `J_M` on `W_j`. -/
theorem normalizedDescent_eq_zero_iff {j : D.LiftIndex} (Ξ : (D.descentPair ϑ j).FormV) :
    (D.descentPair ϑ j).normalizedDescent Ξ = 0 ↔
      ∀ y : D.PrincipalForm (signedSpace D.E (D.signsW j)), inner ℂ (D.singleLift ϑ j y) Ξ = 0 := by
  let O := D.descentPair ϑ j
  let : Module.Finite ℂ (O.PrincipalFormW D.paramW) :=
    (inferInstance : Module.Finite ℂ (D.PrincipalForm (signedSpace D.E (D.signsW j))))
  have h_lift : D.singleLift ϑ j = O.thetaLiftAtPrincipalLevel (D.fitsParams_descentPair ϑ j) :=
    dite_eq_left j.property
  rw [h_lift]
  exact O.normalizedDescent_eq_zero_iff_inner_thetaLiftAtPrincipalLevel_eq_zero
    (D.fitsParams_descentPair ϑ j) Ξ

/-- Let `ϑ` be a tame character, that is a weight `0` character of `U(1)(𝔸)` that is at most tamely
ramified, at a finite set of places, and let `j` lie in `D.LiftIndex`, the integers `1, …, m` for
the number `m = D.m` of lifts of the data. Then the theta lift `D.singleLift ϑ j` by the `j`-th pair
twisted by `ϑ` is injective. -/
theorem singleLift_injective
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) {j : D.LiftIndex} :
    Injective (D.singleLift ϑ j) := by
  let O := D.descentPair ϑ j
  have h_lift : D.singleLift ϑ j = O.thetaLiftAtPrincipalLevel (D.fitsParams_descentPair ϑ j) :=
    dite_eq_left j.property
  rw [h_lift]
  exact O.thetaLiftAtPrincipalLevel_injective_of_isSharp (D.fitsParams_descentPair ϑ j)
    (Fintype.two_mul_card_lt_card_sum_fin (ι := ιW) (t := D.t)
      (by
        rw [D.card_rowIndex]
        have h := D.r_add_six_le_t
        omega))
    (O.isSharp_blockDatum (.inr ((D.levelPlaces ϑ).nonempty_levelModulus_places 1 true)))

/-- The Gram constant is the Petersson factor times
`card (WeylIndex (RowStageIndex (D.n 0) D.t D.m 1) (D.descentPair .one j).columnCount)` times
`(D.descentPair .one j).chosenFactor`. -/
noncomputable def singleLiftGramConstant (j : D.LiftIndex) : ℂ :=
  (D.descentPair .one j).rallisGramFactorAtChosenPlaces (fun τ ↦ paramWAt D.basisNumber (targetParameterAt D.k (D.weight τ) D.halfGap))

/-- **Norm of one lift.** For `1 ≤ j ≤ m` there is a constant `c_j ≠ 0` such that for every tame
character `ϑ` the lift `Θ_j = D.singleLift ϑ j` satisfies `Θ_j^* Θ_j = c_j c_Q R` on the forms of
level `J_M` on `W_j`. Here `c_Q` is `ThetaLift.DescentPair.twistFactor` and `R` is the series of Rallis'
formula (`New.Data.rallisOperator`). -/
theorem adjoint_singleLift_comp_eq (j : D.LiftIndex) :
    let c := D.singleLiftGramConstant j
    c ≠ 0 ∧ ∀ ϑ : ClassField.TameChar D.E (D.M * D.N),
      (D.singleLift ϑ j).adjoint ∘ₗ D.singleLift ϑ j =
        (c * (D.descentPair ϑ j).twistFactor) • D.rallisOperator ϑ j (signedSpace D.E (D.signsW j)) := by
  let A (ϑ : ClassField.TameChar D.E (D.M * D.N)) := D.descentPair ϑ j
  let finiteSource (ϑ : ClassField.TameChar D.E (D.M * D.N)) : Module.Finite ℂ ((A ϑ).PrincipalFormW D.paramW) :=
    (inferInstance : Module.Finite ℂ (D.PrincipalForm (signedSpace D.E (D.signsW j))))
  let finiteTarget (ϑ : ClassField.TameChar D.E (D.M * D.N)) : Module.Finite ℂ (A ϑ).FormV :=
    (inferInstance : Module.Finite ℂ (D.descentPair ϑ j).FormV)
  have h := DescentPair.adjoint_thetaLiftAtPrincipalLevel_comp_eq_of_commonGramFactor A .one
    (fun ϑ ↦ D.fitsParams_descentPair ϑ j)
    (Fintype.two_mul_card_lt_card_sum_fin (ι := ιW) (t := D.t)
      (by
        rw [D.card_rowIndex]
        have h := D.r_add_six_le_t
        omega))
    (fun ϑ ↦ (A ϑ).isSharp_blockDatum (.inr ((D.levelPlaces ϑ).nonempty_levelModulus_places 1 true)))
    (fun _ ↦ rfl)
  exact ⟨h.1, fun ϑ ↦ by
    have h_lift : D.singleLift ϑ j = (A ϑ).thetaLiftAtPrincipalLevel (D.fitsParams_descentPair ϑ j) :=
      dite_eq_left j.property
    rw [h_lift]
    exact h.2 ϑ⟩

/-- The lift `D.singleLift ϑ j` commutes with the finite group `D.chosenGL = ∏ GL_r(k_w)` of the
chosen places, which acts on the forms on `W_j` by `New.Data.principalRep` and on the forms on `V_j`
by `ThetaLift.DescentPair.formAction`. -/
theorem singleLift_principalRep
    (ϑ : ClassField.TameChar D.E (D.M * D.N)) {j : D.LiftIndex} (s : D.chosenGL)
    (y : D.PrincipalForm (signedSpace D.E (D.signsW j))) :
    D.singleLift ϑ j (D.principalRep (signedSpace D.E (D.signsW j)) s y) =
      (D.descentPair ϑ j).formAction s (D.singleLift ϑ j y) := by
  have h_lift : D.singleLift ϑ j =
      (D.descentPair ϑ j).thetaLiftAtPrincipalLevel (D.fitsParams_descentPair ϑ j) :=
    dite_eq_left j.property
  rw [h_lift]
  exact (D.descentPair ϑ j).thetaLift_formRep (D.fitsParams_descentPair ϑ j) _
    (reduceFamily_liftResidue (w := (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)) s) y.val

end Data

end AdjointLift

end New

end
