module

public import New.AutomorphicForm.LevelTrace
public import New.AutomorphicForm.Spaces.SeesawSpaces
public import Lib.Adelic.Adeles.AdelicPairSplitCore
public import Lib.General.LinearAlgebra.HermiteAlgorithm
public import Lib.Weil.DualPair.TwoEdges
public import Lib.Weil.DualPairIntegrals.AdaptedSplitting
public import Lib.Weil.Periods.ConstantTerm
public import New.NumberTheory.Fields.ChosenPlaces.UpperBoundChosenPlaces
public import New.NumberTheory.Fields.ChosenIdeles
public import New.YoungDiagram.TargetParameter
public import New.AutomorphicForm.Levels.TwistLevels
public import New.AutomorphicForm.Spaces.UpperBoundSpaces
public import New.AutomorphicForm.Forms
public import New.ThetaLift.RowLiftData
public import Lib.Weil.Seesaw
public import New.ThetaLift.AuxiliaryPair
public import New.ThetaFunction.Vacuum.IntegralVacuumCore
public import New.YoungDiagram.LabelsAndIndexTypesCore
public import New.ThetaLift.LiftLawsModuloNCore
public import New.NumberTheory.Fields.SplitLevel.SplitLevelFacts
public import New.YoungDiagram.LiftRankIndices
public import New.AutomorphicForm.Levels.UpperBoundLevels
public import New.AutomorphicForm.SourceForms
public import New.AutomorphicForm.RamifiedSourceForms.ScalarFinAtPlace
public import New.ThetaLift.ColumnLiftData
public import Lib.ClassField.Avatar.HeckeBaseChange
public import Lib.ClassField.HeckeCharacter.TameModulus
public import Lib.GLn.Branching.IntegralMap
public import Lib.Weil.DualPair.LevelModulus
public import New.AutomorphicForm.Levels.FoundationLevels
public import New.NumberTheory.Fields.ChosenPlaces.LiftChainChosenPlaces
public import New.Setting.LiftChainSizes
public import New.NumberTheory.Fields.SplitLevel.LiftChainSplitLevel
public import New.ThetaLift.LiftChainsCore
public import Lib.General.LinearAlgebra.BlockEmbeddings
public import Lib.Shimura.HeckeTower.HeckeData
public import Lib.Weil.CompactLift.ThetaKernelDefs
public import New.NumberTheory.Fields.FieldSizes.FoundationFieldSizes
public import New.Setting.Fields.SizesCore
public import New.NumberTheory.Fields.LevelAndTwists
public import New.NumberTheory.Fields.ChosenPlaces.FoundationChosenPlaces
public import Lib.LocalGL.Shintani.LabelCharacters
public import New.NumberTheory.Fields.SplitLevel.FoundationSplitLevel
public import Lib.ClassField.HeckeCharacter.SplitTameCharacters
public import Lib.General.LinearAlgebra.TensorChains
public import New.YoungDiagram.Weights
public import New.NumberTheory.Fields.SplitLevel.UpperBoundSplitLevel
public import New.Lattice.GradedLattices
public import New.ThetaLift.AdmissibleTranslateCombinations
public import Lib.Weil.Periods.Grading
public import Lib.Adelic.AutomorphicForms.PAdicGauge
public import Lib.Adelic.Unitary.NegativeSignCounts
public import Lib.ClassField.HeckeCharacter.AlgebraicValues
public import Lib.Weil.DualPair.WeilAction
public import New.YoungDiagram.Parameters

/-!
# The Poincaré map

The Poincaré map `𝒫 = D.poincareAt g t : 𝒜(X₀) → 𝒜(Y₀)` sends a source form `φ` to the form that
represents the Bessel period of `φ` in the Petersson inner product.

Notions from other files:
* `V.Form e`: the automorphic forms of archimedean type `e` on the adelic unitary group
  `G E s = GInf E s × Gf E n` of `V`; `V.quotMeasure` integrates over the quotient by the rational
  points, and `HasLevel z J` says that `z` is right invariant under `J ⊆ Gf E n`.
* `D.SourceForm` is the space `𝒜(X₀)` of algebraic forms on the definite unitary group of `X₀`,
  with values in a Weyl module and of level `D.levelX 0`. `D.PrincipalForm (D.spaceY 0)` is the
  space `𝒜(Y₀)` of forms on the group `G₀` of `Y₀` whose archimedean type is the discrete series of
  doubled parameter `D.paramW` and whose level is `J_M = D.chosenLevel`, the group of integral
  finite adelic points that reduce to `1` at every prime divisor of `D.piM`.
* `Y.besselGroup` is the adelic Bessel subgroup `R(𝔸)` of a grading `Y`, and `Y.besselMeasure`
  integrates over `[R] = R(F) \ R(𝔸)`. For `Y = D.gradingY 0` the group is written `R₀`.
* `Y.sourceFn t φ` is the function `𝒲_φ (u h) = ψ_U (u) · t (ρ (h_∞⁻¹) φ (h_f))` on `R(𝔸)`. Here
  `u` is unipotent, `h` lies in the unitary group of `X`, `ψ_U` is the generic character,
  `ρ = conjWeylRep` is the action on the values of `φ`, and `t` is a linear form on these values.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

@[expose] public section

open MeasureTheory ComplexConjugate
noncomputable section
namespace New

namespace Data
variable {P : Parameters} (D : Data P) (g : GInf D.E (D.signsY 0))
  (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)

/-- For a source form `φ` on `X₀`, the function `𝒲_φ = sourceFn t φ` on the Bessel group `R₀(𝔸)`
of `D.gradingY 0` is continuous, left invariant under the rational points, and transforms by the
generic character under the unipotent part. -/
lemma isEquivariant_sourceFn (φ : D.SourceForm) :
    (D.gradingY 0).IsEquivariant ((D.gradingY 0).sourceFn t φ.1) :=
  (D.gradingY 0).isEquivariant_sourceFn (odd_two_mul_add_one D.ϱ) t φ.1

/-- The Bessel period `∫_{[R₀]} 𝒲_φ (r) conj (y (r g)) dr`, linear in the source form `φ` and
conjugate linear in the form `y` on `Y₀`. Here `g` is an archimedean point of `G₀`, and `𝒲_φ` is
formed with the linear form `t`. -/
def besselPeriod : D.SourceForm →ₗ[ℂ] D.PrincipalForm (D.spaceY 0) →ₗ⋆[ℂ] ℂ :=
  have h_int (φ : D.SourceForm) (y : D.PrincipalForm (D.spaceY 0)) : Integrable
      (fun r : (D.gradingY 0).besselGroup ↦
        (D.gradingY 0).sourceFn t φ.1 r * conj (y.1 (r.1 * (g, 1))))
      (D.gradingY 0).besselMeasure :=
    (D.isEquivariant_sourceFn t φ).integrable_mul y.1.2.toIsAutomorphic.conj (g, 1)
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ)
    (fun (φ : D.SourceForm) (y : D.PrincipalForm (D.spaceY 0)) ↦
      ∫ r : (D.gradingY 0).besselGroup, (D.gradingY 0).sourceFn t φ.1 r * conj (y.1 (r.1 * (g, 1)))
        ∂(D.gradingY 0).besselMeasure)
    (fun φ ψ y ↦ by
      simp [Grading.sourceFn_add, add_mul, integral_add (h_int φ y) (h_int ψ y)])
    (fun c φ y ↦ by simp [Grading.sourceFn_smul, mul_assoc, integral_const_mul])
    (fun φ y y' ↦ by
      simp [Space.Form.add_apply, mul_add, integral_add (h_int φ y) (h_int φ y')])
    (fun c φ y ↦ by
      simp [Space.Form.smul_apply, mul_left_comm _ (conj c), integral_const_mul])

/-- Let `g` be an archimedean point of the unitary group `G₀` of `Y₀`, let `φ` be a source form and
`t` a linear form on the Weyl module of its values. Let `y` be a form on `G₀` of discrete series
type `D.paramW` and principal level `D.chosenLevel`. Then `D.besselPeriod g t φ y = ∫_{[R₀]} 𝒲_φ (r)
conj (y (r g)) dr`. -/
lemma besselPeriod_apply (φ : D.SourceForm) (y : D.PrincipalForm (D.spaceY 0)) :
    D.besselPeriod g t φ y =
      ∫ r : (D.gradingY 0).besselGroup,
        (D.gradingY 0).sourceFn t φ.1 r * conj (y.1 (r.1 * (g, 1)))
        ∂(D.gradingY 0).besselMeasure :=
  rfl

/-- The Poincaré map `𝒫 : 𝒜(X₀) → 𝒜(Y₀)` for an archimedean point `g` of `G₀` and a linear form
`t`: the form `𝒫 φ` represents the Bessel period of `φ`. The measure on `[R₀]` is `besselMeasure`;
another Haar measure on `R₀(𝔸)` would multiply `𝒫` by a positive constant, which can be absorbed
in `t`. -/
def poincareAt (g : GInf D.E (D.signsY 0)) (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) :
    D.SourceForm →ₗ[ℂ] D.PrincipalForm (D.spaceY 0) :=
  rieszMap (D.besselPeriod g t)

/-- The defining property of the Poincaré map `𝒫 = D.poincareAt g t`. Let `g` be an archimedean
point of the unitary group `G₀` of `Y₀`, let `φ` be a source form and `t` a linear form on the Weyl
module `ρ = conjWeylRep` of its values. Let `y` be a form on `G₀` of level `D.chosenLevel` whose
archimedean type is the discrete series of doubled parameter `D.paramW`. Then the Petersson product
`⟨y, 𝒫 φ⟩` is the Bessel period `∫_{[R₀]} 𝒲_φ (r) conj (y (r g)) dr`. -/
theorem inner_poincareAt (φ : D.SourceForm) (y : D.PrincipalForm (D.spaceY 0)) :
    inner ℂ y (D.poincareAt g t φ) =
      ∫ r : (D.gradingY 0).besselGroup,
        (D.gradingY 0).sourceFn t φ.1 r * conj (y.1 (r.1 * (g, 1)))
        ∂(D.gradingY 0).besselMeasure := by
  rw [poincareAt, inner_rieszMap, besselPeriod_apply]

/-- Let `z` be a form on `G₀`, right invariant under `J`, whose archimedean type is conjugate to
that of the values of `𝒫 = D.poincareAt g t`. Then `[J_M : J ∩ J_M] ∫_{[G₀]} z · 𝒫 φ` is the sum
over representatives `γ` of `J_M / (J ∩ J_M)` of `∫_{[R₀]} 𝒲_φ (r) z (r g γ) dr`. -/
theorem integral_mul_poincareAt (g : GInf D.E (D.signsY 0))
    (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) (φ : D.SourceForm)
    {J : Subgroup (Gf D.E (D.Y 0))}
    [Fintype (D.chosenLevel ⧸ J.subgroupOf D.chosenLevel)]
    (z : (D.spaceY 0).Form (star (typeKernel (D.paramY 0) (D.signsY 0))))
    (hz_level : HasLevel z J) :
    J.relIndex D.chosenLevel *
        ∫ x : New.G D.E (D.signsY 0), z x * (D.poincareAt g t φ).1 x ∂(D.spaceY 0).quotMeasure =
      ∑ q : D.chosenLevel ⧸ J.subgroupOf D.chosenLevel,
        ∫ r : (D.gradingY 0).besselGroup,
          (D.gradingY 0).sourceFn t φ.1 r * z (r.1 * (g, q.out.1))
          ∂(D.gradingY 0).besselMeasure := by
  -- The conjugate `y` of the sum of the translates of `z` lies in `𝒜(Y₀)`.
  have h_trace : HasLevel (z.levelTrace J D.chosenLevel) D.chosenLevel :=
    Space.Form.hasLevel_levelTrace D.chosenLevel hz_level
  let y : D.PrincipalForm (D.spaceY 0) :=
    ⟨conjForm (star_star _).symm (z.levelTrace J D.chosenLevel),
      Space.mem_levelSpace_formRep_iff.2 fun k hk x ↦ congrArg star (h_trace k hk x)⟩
  have hy (x : New.G D.E (D.signsY 0)) : conj (y.1 x) = z.levelTrace J D.chosenLevel x :=
    Complex.conj_conj _
  have h_level : HasLevel (D.poincareAt g t φ).1 D.chosenLevel :=
    Space.mem_levelSpace_formRep_iff.1 (D.poincareAt g t φ).2
  calc J.relIndex D.chosenLevel * ∫ x, z x * (D.poincareAt g t φ).1 x ∂(D.spaceY 0).quotMeasure
    _ = ∫ x, z.levelTrace J D.chosenLevel x * (D.poincareAt g t φ).1 x ∂(D.spaceY 0).quotMeasure :=
        (z.integral_levelTrace_mul D.chosenLevel h_level).symm
    _ = ∫ x, conj (y.1 x) * (D.poincareAt g t φ).1 x ∂(D.spaceY 0).quotMeasure := by
        simp only [hy]
    -- The inner product on `𝒜(Y₀)` is `⟨y, y'⟩ = ∫ conj y · y'` by definition.
    _ = inner ℂ y (D.poincareAt g t φ) := rfl
    _ = ∫ r, ∑ q : D.chosenLevel ⧸ J.subgroupOf D.chosenLevel,
          (D.gradingY 0).sourceFn t φ.1 r * z (r.1 * (g, q.out.1))
          ∂(D.gradingY 0).besselMeasure := by
        simp only [inner_poincareAt, hy, Space.Form.levelTrace_apply, Finset.mul_sum, mul_assoc,
          Prod.mk_mul_mk, mul_one, one_mul]
    _ = ∑ q : D.chosenLevel ⧸ J.subgroupOf D.chosenLevel,
          ∫ r, (D.gradingY 0).sourceFn t φ.1 r * z (r.1 * (g, q.out.1))
            ∂(D.gradingY 0).besselMeasure :=
        integral_finsetSum _ fun q _ ↦
          (D.isEquivariant_sourceFn t φ).integrable_mul z.2.toIsAutomorphic (g, q.out.1)

end Data

end New

end
