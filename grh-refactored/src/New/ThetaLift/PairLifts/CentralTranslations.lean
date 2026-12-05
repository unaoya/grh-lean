module

public import New.ThetaLift.PairLifts.CharacterLiftNorm -- shake: keep
public import New.NumberTheory.Sizes.ArithmeticScaleBounds
public import AutomorphicTheory.ThetaFunction.NumberTheory.PrimeSums.LocalPrimeSums
public import AutomorphicTheory.AutomorphicForm.General.ShortForms
public import New.AutomorphicForm.Levels.SourceLevelMembership
public import New.AutomorphicForm.SourceForms.RamificationProjection
public import AutomorphicTheory.ThetaFunction.CM.FormalGroup.PrimeNotation
public import AutomorphicTheory.AutomorphicForm.GLn.Dual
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
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import New.YoungDiagram.Indices.RowIndices
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import New.YoungDiagram.Indices.LiftRanks
public import New.AutomorphicForm.Levels.SourceLevel
public import New.AutomorphicForm.Levels.SourceForms
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import AutomorphicTheory.ThetaLift.Chains.SchrodingerAtSplitLevel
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
public import New.Setting.Sizes.ScaleAndTowerBounds
public import New.NumberTheory.Twists.TameCharacters
public import New.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import New.YoungDiagram.Weights.Weights
public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts

/-!
# Central translations of lifts from U(1)

Finite adelic `U(1)` acts on forms on the definite target by scalar translation. Twisting
this action by the character of the lift fixes the lift of the constant function and
commutes with the Hecke operators at split places off the level.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New

open Matrix Submodule Real Seesaw ThetaLift.LValueData

variable {E n : Type} [Field E] [CMType E]
  [Fintype n] [DecidableEq n] (Y : LValueData E n)

/-- The finite points of `U(1)` act on the forms on `U(n)` for the lift data `Y` through translation
by scalar matrices. -/
def _root_.ThetaLift.LValueData.centralRep : Representation ℂ (Gf E Unit) Y.descentPair.FormV :=
  algFormCentralRep.comp (U.det (by simp))

variable [WeilData E] in
/-- Translation by the scalar `z`, multiplied by the value at `det z` of `Y.descentPair.charV`, the
character by which the kernel of the lift twists the action of `U(1)`. -/
def _root_.ThetaLift.LValueData.normalizedCentralOp (z : Gf E Unit) : Module.End ℂ Y.descentPair.FormV :=
  (Y.descentPair.charV.val (detFin 1 z) : ℂ) • Y.centralRep z

/-- Under `Y.centralRep`, an element `z` of `Gf E Unit` acts on the underlying algebraic forms by
right translation (`algFormRep`) by the scalar matrix `scalarFin n` of `det z`. -/
lemma _root_.ThetaLift.LValueData.coe_centralRep_apply (z : Gf E Unit) (y : Y.descentPair.FormV) :
    (Y.centralRep z y).val =
      algFormRep Y.descentPair.columnCount Y.descentPair.detExp (scalarFin n (U.det (by simp) z))
        y.val :=
  rfl

/-- Translation by a scalar preserves the inner product of forms on `U(n)`. -/
lemma _root_.ThetaLift.LValueData.inner_centralRep_centralRep (z : Gf E Unit) (x y : Y.descentPair.FormV) :
    inner ℂ (Y.centralRep z x) (Y.centralRep z y) = inner ℂ x y := by
  change (Y.centralRep z x).innerAt 1 (Y.centralRep z y) = x.innerAt 1 y
  -- The product is a multiple of the translation-invariant pairing `smoothPairing`.
  unfold LevelPlaces.LevelForm.innerAt
  exact congrArg (_ * ·) (smoothPairing_formTranslation _ _ x.toSmoothForm y.toSmoothForm)

variable [WeilData E] in
/-- For data `Y` of a lift from `U(1)` to `U(n)` and `z` in `U(1)(𝔸_f)`, the adjoint of the
normalized translation `T z = Y.normalizedCentralOp z` is `T z⁻¹`: `⟪x, T z y⟫ = ⟪T z⁻¹ x, y⟫`. -/
lemma _root_.ThetaLift.LValueData.inner_normalizedCentralOp (z : Gf E Unit) (x y : Y.descentPair.FormV) :
    inner ℂ x (Y.normalizedCentralOp z y) = inner ℂ (Y.normalizedCentralOp z⁻¹ x) y := by
  have h_adj : inner ℂ x (Y.centralRep z y) = inner ℂ (Y.centralRep z⁻¹ x) y := by
    rw [← Y.inner_centralRep_centralRep z (Y.centralRep z⁻¹ x), Representation.self_inv_apply]
  have h_conj :
      starRingEnd ℂ (Y.descentPair.charV.val (detFin 1 z⁻¹)) = Y.descentPair.charV.val
        (detFin 1 z) := by
    simp [← Circle.coe_inv_eq_conj, ← MonoidHom.inr_apply]
  simp only [normalizedCentralOp, LinearMap.smul_apply, inner_smul_left, inner_smul_right, h_adj,
    h_conj]

section KernelAction

variable [WeilData E]

-- Keeps definitional checks from unfolding the finite sums.
/-- For lift data `Y` and `z`, `g` in `Gf E Unit` (the finite adelic `U(1)`), the normalized
translation `normalizedCentralOp` at `z⁻¹` carries the theta kernel at `g`, as a form on `U(n)`
(`kernelForm`), to the kernel at `g * z`. -/
lemma _root_.ThetaLift.LValueData.normalizedCentralOp_kernelForm (z g : Gf E Unit) :
    Y.normalizedCentralOp z⁻¹ (Y.kernelForm g) = Y.kernelForm (g * z) := by
  -- `z⁻¹` is the scalar `ν = det z⁻¹`, and the pair of scalars `(ν, ν)` acts in the Weil
  -- representation on `blockDatum` by a number. So translating the kernel by `ν` on `U(n)` amounts
  -- to translating it by `z` on `U(1)`, up to the scalar in `Y.normalizedCentralOp`.
  let ν : unitary (𝔸f E) := U.det (by simp) z⁻¹
  have hν : scalarFin Unit ν = z⁻¹ := by ext; simp [ν, Gf.atPlace, scalarFin, U.det]
  let χ : ℂ := Y.descentPair.charV.val (detFin 1 z⁻¹)
  have h_datum :
      pairWeilFinite (stdSpace E Unit) (stdSpace E n) Y.descentPair.charW Y.descentPair.charV
        (z⁻¹, scalarFin n ν) Y.descentPair.blockDatum = χ⁻¹ • Y.descentPair.blockDatum := by
    simp [← hν, pairWeilFinite_scalarFin, χ, Prod.mk_one_one]
  refine Subtype.ext ?_
  ext k : 2
  change χ • Y.kernelValue 1 Y.descentPair.blockDatum g (k * scalarFin n ν) =
    Y.kernelValue 1 Y.descentPair.blockDatum (g * z) k
  simpa [χ, kernelValue, ← mul_apply_eq_comp, ← map_mul, eq_inv_smul_iff₀, smul_mulVec] using
    congrArg (fun f ↦ Y.kernelValue 1 f.val (g * z) k) h_datum

/-- The normalized central translations fix `Y.pairLift`, the class-sum normalization of
the theta lift of the constant function `1`. -/
lemma _root_.ThetaLift.LValueData.normalizedCentralOp_pairLift (z : Gf E Unit) :
    Y.normalizedCentralOp z Y.pairLift = Y.pairLift :=
  calc Y.normalizedCentralOp z Y.pairLift
      = stdClassSum Y.chosenLevel fun g ↦ Y.normalizedCentralOp z (Y.kernelForm g) :=
        map_classSum _ _
    _ = stdClassSum Y.chosenLevel fun g ↦ Y.kernelForm (g * z⁻¹) := by
        simp [← normalizedCentralOp_kernelForm]
    _ = Y.pairLift := (Y.pairLift_eq_stdClassSum_translate z⁻¹).symm

end KernelAction

/-- On algebraic forms of the weight of `Y`, translation by a scalar matrix commutes with every
translation. -/
lemma _root_.ThetaLift.LValueData.commute_algFormRep_scalarFin (ν : unitary (𝔸f E)) (g : Gf E n) :
    Commute (algFormRep Y.descentPair.columnCount Y.descentPair.detExp (scalarFin n ν))
      (algFormRep Y.descentPair.columnCount Y.descentPair.detExp g) :=
  (commute_scalarFin g).map _

/-- On an algebraic form `φ` of the weight of `Y`, translation (`algFormRep`) by the scalar matrix
`scalarFin n ν` commutes with translation by `g`: applying the two in either order gives the same
form. -/
lemma _root_.ThetaLift.LValueData.algFormRep_scalarFin_apply_comm (ν : unitary (𝔸f E)) (g : Gf E n)
    (φ : AlgForm (E := E) n Y.descentPair.columnCount Y.descentPair.detExp) :
    algFormRep Y.descentPair.columnCount Y.descentPair.detExp (scalarFin n ν)
        (algFormRep Y.descentPair.columnCount Y.descentPair.detExp g φ) =
      algFormRep Y.descentPair.columnCount Y.descentPair.detExp g
        (algFormRep Y.descentPair.columnCount Y.descentPair.detExp (scalarFin n ν) φ) := by
  rw [← Module.End.mul_apply, (Y.commute_algFormRep_scalarFin ν g).eq, Module.End.mul_apply]

/-- Central translations preserve the image of an element `e` of the group algebra of the residue
units at the chosen places. -/
lemma _root_.ThetaLift.LValueData.centralRep_mem_range_groupAlgAction (z : Gf E Unit)
    {e : MonoidAlgebra ℂ (Y.descentPair.ChosenGL Unit)} {y : Y.descentPair.FormV}
    (hy : y ∈ (Y.descentPair.groupAlgAction e).range) :
    Y.centralRep z y ∈ (Y.descentPair.groupAlgAction e).range := by
  refine DescentPair.range_groupAlgAction_mem_invtSubmodule _
    (fun g ↦ LinearMap.ext fun x ↦ Subtype.ext ?_) hy
  -- The action `Y.descentPair.formAction g` is a right translation times a number.
  rw [Module.End.mul_apply, Module.End.mul_apply, coe_centralRep_apply, DescentPair.coe_formAction,
    DescentPair.coe_formAction, coe_centralRep_apply, map_smul,
    algFormRep_scalarFin_apply_comm]

-- Keeps definitional checks from unfolding the finite sums.
/-- Let `Y` be data for a theta lift from `U(1)` to the definite `U(n)` over the CM field `E`,
with space of algebraic forms `Y.descentPair.FormV` on `U(n)`. Translation `Y.centralRep z` by a
scalar `z ∈ U(1)(𝔸_f)` commutes with the operator
`heckePolyOnForms = ∑ i, (-X) ^ i q ^ (i (i - 1) / 2) T_{w,i}`, for any number `X` and any split
place `w` of norm `q` such that `w` and its conjugate are off the level. -/
lemma _root_.ThetaLift.LValueData.centralRep_heckePolyOnForms (z : Gf E Unit) {w : FinPlace E}
    (hw : star w ≠ w) (hS : w ∉ Y.descentPair.places.conjClosure) (X : ℂ)
      (y : Y.descentPair.FormV) :
    Y.centralRep z (Y.descentPair.heckePolyOnForms hw hS X y) =
      Y.descentPair.heckePolyOnForms hw hS X (Y.centralRep z y) := by
  -- `Y.centralRep z` is translation by a scalar matrix, which commutes with every translation.
  have h_coe (x : Y.descentPair.FormV) : (Y.descentPair.heckePolyOnForms hw hS X x).val =
      heckePolyOp (algFormRep Y.descentPair.columnCount Y.descentPair.detExp) hw X x.val := rfl
  refine Subtype.ext ?_
  rw [coe_centralRep_apply, h_coe, h_coe, coe_centralRep_apply]
  refine map_heckePolyOp (σ := RingHom.id ℂ) _ X fun g _ ↦ ?_
  exact Y.algFormRep_scalarFin_apply_comm _ g y.val

variable [WeilData E]

/-- Let `Y` be data for a theta lift from `U(1)` to the definite `U(n)` over the CM field `E`,
with space of algebraic forms `Y.descentPair.FormV` on `U(n)`, and `T z = Y.normalizedCentralOp z`
the translation by the scalar `z ∈ U(1)(𝔸_f) = Gf E Unit` times the value of the character
`Y.descentPair.charV` at `z`. Let `j : ℂ → ℂ_ℓ` be an embedding for a prime `ℓ`. If `z` is integral
at the places above `ℓ`, then `T z⁻¹` preserves the forms whose values are all integral at `j`
(`IntegralForm j`). -/
lemma _root_.ThetaLift.LValueData.normalizedCentralOp_inv_mem_integralForm {ℓ : ℕ} [Fact ℓ.Prime] (j : PadicPlace ℓ)
    {z : Gf E Unit} (hz : z ∈ integralAbove Unit ℓ) {Ξ : Y.descentPair.FormV}
    (hΞ : Ξ ∈ LevelPlaces.LevelForm.IntegralForm j) :
    Y.normalizedCentralOp z⁻¹ Ξ ∈ LevelPlaces.LevelForm.IntegralForm j := by
  intro g
  let k : Gf E n := scalarFin n (U.det (by simp) z⁻¹)
  have hk : k ∈ integralAbove n ℓ := by
    -- The entries of `k` and `k⁻¹` are `0` or the entry of `z⁻¹`, resp. `z`.
    simp only [mem_localLevel, mem_intGL, ← map_inv, k] at hz ⊢
    simp_all [scalarFin, U.det, diagonal, apply_ite, Gf.atPlace, -map_inv]
  have h_norm : ‖ιₚ (Y.descentPair.charV.1 (detFin 1 z⁻¹) : ℂ)‖ = 1 :=
    Y.charV_hasWeight.norm_apply_detFin_eq_one (hg := inv_mem hz)
  have h_value : Y.normalizedCentralOp z⁻¹ Ξ g = (Y.descentPair.charV.1 (detFin 1 z⁻¹) : ℂ) • Ξ
    (g * k) := rfl
  calc weylGauge Y.descentPair.columnCount Y.descentPair.detExp g (Y.normalizedCentralOp z⁻¹ Ξ g)
      = weylGauge Y.descentPair.columnCount Y.descentPair.detExp g (Ξ (g * k)) := by
        rw [h_value, weylGauge_smul, h_norm, one_mul]
    _ = weylGauge Y.descentPair.columnCount Y.descentPair.detExp (g * k) (Ξ (g * k)) :=
        (weylGauge_mul_of_mem_integralAbove (hk := hk) ..).symm
    _ ≤ 1 := hΞ (g * k)

/-- Let `Y` be data for a theta lift from `U(1)` to the definite `U(n)` over the CM field `E`,
with space of algebraic forms `Y.descentPair.FormV` on `U(n)`, lift `Y.pairLift`, and
`T z = Y.normalizedCentralOp z` the translation by the scalar `z ∈ U(1)(𝔸_f) = Gf E Unit` times
the value of the character `Y.descentPair.charV` at `z`. Let all stabilisers `classAut` of `U(1)` at
the chosen level be trivial, and let `s c` represent the class `c` modulo the rational points `Γf`
and that level. If `y` is orthogonal to `Y.pairLift`, then the descent
`Y.descentPair.normalizedDescent` from `U(n)` to `U(1)`, the adjoint of the lift, kills
`∑ c, T (s c) y`. -/
lemma _root_.ThetaLift.LValueData.sum_normalizedCentralOp_mem_ker_normalizedDescent
    (h_aut : ∀ g : Gf E Unit, classAut stdRatPoints Y.chosenLevel g = ⊥)
    {s : StdClasses Y.chosenLevel → Gf E Unit}
    (hs : ∀ c : StdClasses Y.chosenLevel,
      DoubleCoset.mk (stdSpace E Unit).Γf Y.chosenLevel (s c) = c)
    {y : Y.descentPair.FormV} (hy : y ∈ (ℂ ∙ Y.pairLift)ᗮ) :
    ∑ c : StdClasses Y.chosenLevel, Y.normalizedCentralOp (s c) y ∈
      Y.descentPair.normalizedDescent.ker := by
  -- At `(x, g)` the descent is the inner product with `Y.kernelForm g`, and the translates of this
  -- kernel add up to `Y.pairLift`.
  funext ⟨x, g⟩
  have h_lift := Y.pairLift_eq_sum_kernelForm h_aut hs
  have h_translate :
      ∑ c : StdClasses Y.chosenLevel, Y.normalizedCentralOp (s c)⁻¹ (Y.kernelForm g) =
        Y.pairLift := by
    rw [← Y.normalizedCentralOp_pairLift g⁻¹, h_lift, map_sum]
    simp only [normalizedCentralOp_kernelForm, mul_comm' g]
  calc Y.descentPair.normalizedDescent (∑ c, Y.normalizedCentralOp (s c) y) (x, g)
      = inner ℂ (∑ c, Y.normalizedCentralOp (s c)⁻¹ (Y.kernelForm g)) y := by
        simp only [normalizedDescent_eq_inner_kernelForm, inner_sum, sum_inner,
          inner_normalizedCentralOp]
    _ = 0 := by
        rw [h_translate]
        exact mem_orthogonal_singleton_iff_inner_right.1 hy

/-- Let `Y` be data for a theta lift from `U(1)` to the definite `U(n)` over the CM field `E`,
with space of algebraic forms `Y.descentPair.FormV` on `U(n)`, lift `Y.pairLift`, and
`T z = Y.normalizedCentralOp z` the translation by the scalar `z ∈ U(1)(𝔸_f) = Gf E Unit` times
the value of the character `Y.descentPair.charV` at `z`. Let all stabilisers of `U(1)` at the chosen
level be trivial and let `s c` represent the class `c`. Let `e` be an element of the group algebra
of the residue units at the chosen places. For a subspace `Z` the false lifts at a split place `w`
off the level are the forms in `Z` and in the image of `e` that the Hecke polynomial
`heckePolyOnForms` of `w`, evaluated at `liftHeckeRoot w`, kills. Let `Ξ` be orthogonal to them at
all such `w` for `Z` the kernel of the descent `normalizedDescent` to `U(1)`. Then
`∑ c, T (s c)⁻¹ Ξ` is orthogonal to them for `Z` the orthogonal complement of the line
`ℂ ∙ Y.pairLift`. -/
lemma _root_.ThetaLift.LValueData.isOrthogonalToFalseLifts_sum_normalizedCentralOp_inv
    (h_aut : ∀ g : Gf E Unit, classAut stdRatPoints Y.chosenLevel g = ⊥)
    {s : StdClasses Y.chosenLevel → Gf E Unit}
    (hs : ∀ c : StdClasses Y.chosenLevel,
      DoubleCoset.mk (stdSpace E Unit).Γf Y.chosenLevel (s c) = c)
    {e : MonoidAlgebra ℂ (Y.descentPair.ChosenGL Unit)} {Ξ : Y.descentPair.FormV}
    (hΞ : Y.descentPair.IsOrthogonalToFalseLifts e Y.descentPair.normalizedDescent.ker Ξ) :
    Y.descentPair.IsOrthogonalToFalseLifts e (ℂ ∙ Y.pairLift)ᗮ
      (∑ c : StdClasses Y.chosenLevel, Y.normalizedCentralOp (s c)⁻¹ Ξ) := by
  rintro w hw hS y ⟨⟨hy_range, hy_hecke⟩, hy_orth⟩
  -- The scalars preserve the image of `e` and the kernel of the Hecke polynomial.
  have h_mem (z : Gf E Unit) :
      Y.normalizedCentralOp z y ∈ (Y.descentPair.groupAlgAction e).range ⊓
        (Y.descentPair.heckePolyOnForms hw hS (Y.descentPair.liftHeckeRoot w)).ker := by
    refine smul_mem _ _ ⟨Y.centralRep_mem_range_groupAlgAction z hy_range, ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← centralRep_heckePolyOnForms,
      LinearMap.mem_ker.1 hy_hecke, map_zero]
  -- So the sum of the translates of `y` lies in the space to which `Ξ` is orthogonal.
  have h_zero : inner ℂ (∑ c, Y.normalizedCentralOp (s c) y) Ξ = 0 :=
    hΞ w hw hS _ ⟨sum_mem fun c _ ↦ h_mem (s c),
      Y.sum_normalizedCentralOp_mem_ker_normalizedDescent h_aut hs hy_orth⟩
  simpa [inner_sum, inner_normalizedCentralOp, ← sum_inner] using h_zero

end New

end
