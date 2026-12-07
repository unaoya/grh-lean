module

public import AutomorphicTheory.ThetaLift.Divisibility.PrimeKindPartition
public import MainProof.Data.PrimeLosses.PrimeKinds
public import MainProof.Data.PrimeLosses
public import MainProof.Data.PrimeLosses.PrimeLossEstimates
import MainProof.Data.ChosenPlaces
public import AutomorphicTheory.AutomorphicForm.SourceForms.MarkedLocalCompact
public import AutomorphicTheory.AutomorphicForm.SourceForms.MarkedHeckeSourceModule
public import MainProof.Data.LevelsAndForms
public import AutomorphicTheory.AutomorphicForm.General.LocalSourceModule
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.AutomorphicForm.General.CyclicAverages
public import AutomorphicTheory.AutomorphicForm.General.LocalScalingUnits
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import MainProof.Data.Sizes.LevelPrimes
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import MainProof.Data.Sizes.Scales
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamificationProjection
public import NumberTheory.ProductFormula.ProductFormula
public import AutomorphicTheory.AutomorphicForm.SourceForms.Integrality
public import AutomorphicTheory.AutomorphicForm.SourceForms.ScalingPrimitives
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.LevelPrimeCharacters
public import AutomorphicTheory.AutomorphicForm.General.UpOperator
public import AutomorphicTheory.AutomorphicForm.SourceForms.LevelPrimeSourceForms
public import AutomorphicTheory.AutomorphicForm.General.SphericalHeckeAtSplitPlace
public import MainProof.Data.ChosenPlaces
public import AutomorphicTheory.AutomorphicForm.SourceForms.MarkedHeckeOperators
public import Representations.SchurModule.YoungDiagram.Weights.WeightColumns
public import MainProof.Data.Defs
public import MainProof.Data.HermitianSpaces
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks

/-!
## Relation to the literature

Source: undetermined.

# Local source modules for the projected Poincaré bounds

At the split level prime, the source module is the preimage of the integral
source forms under a power of the Up operator. Away from the level prime, the
module uses the integral source and the Hecke operators at marked places.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

local instance {P : Parameters} (D : AdmissibleData P) [PadicPlace D.N] :
    IsSplitLevel (P.conjugateInducedPlaces D.towerExp D.N) D.N :=
  P.isSplitLevel_conjugateInducedPlaces D.towerExp D.N (D.N_modEq_one_conductor)

section PlacesAtLevel

open Matrix Finset Valued WithZero IsSplitLevel Gf

/-! ## Standard data -/

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P) [PadicPlace D.N]

/-- Forms on `X_j` as a representation of `GL` at `Σ_N`, in a basis of `L_j`. -/
abbrev formRepAtN (j : ℕ) : Rep ℂ (GL (D.X j) (LocProd (P.conjugateInducedPlaces D.towerExp D.N))) :=
  Rep.of (X := D.FormX j)
    ((algFormRep D.liftColumnCounts
      (D.lastEntry j)).comp (D.conjEmbedGL j))

/-- The split-level representation is the action on algebraic forms pulled back along
the conjugated level embedding. -/
lemma formRepAtN_def (j : ℕ) :
    D.formRepAtN j = Rep.of (X := D.FormX j)
      ((algFormRep D.liftColumnCounts (D.lastEntry j)).comp
        (conjugatedLevelEmbedding (P.conjugateInducedPlaces D.towerExp D.N) (D.diagPointN j))) := rfl

/-- The action at the split level evaluates the algebraic representation on the
conjugated adelic matrix. -/
lemma formRepAtN_ρ_apply (j : ℕ)
    (a : GL (D.X j) (LocProd (P.conjugateInducedPlaces D.towerExp D.N))) :
    (D.formRepAtN j).ρ a = algFormRep D.liftColumnCounts (D.lastEntry j)
      (conjugatedLevelEmbedding (P.conjugateInducedPlaces D.towerExp D.N) (D.diagPointN j) a) :=
  rfl

/-- Let `Σ_N = (P.conjugateInducedPlaces D.towerExp D.N)` be the conjugates of the places of `E` above `N = D.N` induced by
the embedding `ιₚ` of `[PadicPlace D.N]`, and let `δ_j = D.diagPointN j` be the point supported
above `N` that is `diag (1, …, 1, N)` at the places of `Σ_N` dividing `π = D.piN` (where `π π̄ = N`)
and `1` at the other places of `Σ_N`. Let `k` lie in `D.levelX j`, the group of finite adelic points
of the unitary group of the hermitian space `X_j` (basis `D.X j`) that lie in the integral subgroup
`D.chosenLevel` and have last row that of `1` modulo `π`. Then the components of `δ_j⁻¹ k δ_j` at
`Σ_N` lie in `mirabolic`, the group of integral invertible matrices whose last column is that of
`1` modulo `N`. -/
lemma atPlaces_conj_mem_mirabolic {j : ℕ} (k : D.levelX j) :
    atPlaces (P.conjugateInducedPlaces D.towerExp D.N) ((D.diagPointN j)⁻¹ * k.val * D.diagPointN j) ∈ mirabolic := by
  have h_mod := D.N_modEq_one_conductor
  exact atPlaces_conj_levelDiagonalPoint_mem_mirabolic
    (I := D.InitIndex j) (N := D.N) (places := P.conjugateInducedPlaces D.towerExp D.N)
    (chosen := D.piNPlaces) (a := D.piN) (J := D.chosenLevel)
    (isSplitLevel_placesDividingLevelGenerator h_mod D.piN_mul_star)
    levelOf_le_stdLevel (fun _ ↦ mem_placesDividingLevelGenerator)
    (fun w hw ↦ Parameters.intValuation_eq_exp_neg_one_of_mul_star_eq_natCast h_mod D.piN_mul_star
      (mem_placesDividingLevelGenerator.1 hw)) k

/-- The module `𝒜'` of the forms `φ` on `X_0` such that `Up ^ (ϱ + 1) φ` is a source form with
values integral for `L_0`, over the ring `embValRing` of complex numbers that `ιₚ` sends to `N`-adic
integers. Here `Up` is the operator `upOperator` at `Σ_N`, and
`ϱ = D.ϱ` with `ϱ + 1 = m / 2`. The module does not depend on the twist. -/
abbrev UpIntegralForm : Submodule embValRing (D.FormX 0) :=
  integralFormPreimageOfPow (IntegralFormAt D.SourceForm (D.diagPointN 0))
    (upOperator (D.formRepAtN 0)) (D.ϱ + 1)

end AdmissibleData

end PlacesAtLevel

end

namespace AdmissibleData

open scoped Classical in
/-- The integral source enlarged using the Hecke product at the full mark of a
small exceptional prime. -/
noncomputable def exceptionalSourceModule {P : Parameters} (D : AdmissibleData P) (p : ℕ)
    [Fact p.Prime] [PadicPlace p] (hm : p ∈ D.smallNonsplitPrimes) (he : D.IsExceptional p) :
    Submodule embValRing D.SourceForm :=
  let marks := D.fullMark (p := p)
  letI := D.cyclotomicPlaceOrder
  have h_cover : NumberFields.IsConjugateCoveringImage marks D.aPlaces (inducedPlace (p := p)) :=
    IsExceptional.isConjugateCoveringImage_fullMark (D := D) (p := p) he
  have hp_lt := (mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 hm).1
  have hp_level := (NumberFields.prime_not_dvd_level_product_of_lt_cutoff
    D.levelPrime_prime D.N_prime hp_lt (fun _ ↦ D.le_of_hasLogBound) D.le_of_hasLogBound).2.2
  have h_local (l : FinPlace D.E) (hl : l ∈ marks) :
      l.IsSplit ∧ maxCompactAt (D.X 0) l ≤ D.levelX 0 :=
    h_cover.toIsConjugateDisjointImage.isSplit_and_maxCompactAt_le
      (J := D.levelX 0) (u := FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
      (fun τ _ ↦ p_mem_inducedPlace (p := p) τ)
      D.piM_mul_star D.piN_mul_star (fun ⟨_, _, hw, _⟩ ↦ hw) hp_level le_rfl hl
  markedHeckeSourceModule p (algFormRep D.liftColumnCounts (D.lastEntry 0))
    (D.levelX 0) IsLevel.le D.IntegralSourceForm marks
    (fun l hl ↦ (h_local l hl).2) (fun l hl ↦ (h_local l hl).1)
    (p.clog D.m) D.m (D.collisionExponent p) (D.heckeScalingExponent (p := p))

/-- The local source module assembled from the four prime cases. At a small nonsplit
exceptional prime use `D.exceptionalSourceModule p`. At `p = D.N` outside
`D.smallNonsplitPrimes`, use the pullback of `D.UpIntegralForm` along the source inclusion.
Both other cases use `D.IntegralSourceForm`. -/
noncomputable def localSourceModule {P : Parameters} (D : AdmissibleData P) (p : ℕ) [hp : Fact p.Prime]
    [pl : PadicPlace p] : Submodule embValRing D.SourceForm :=
  localSourceModuleAt p D.N D.smallNonsplitPrimes D.IsExceptional D.IntegralSourceForm
    (D.exceptionalSourceModule p) fun hn ↦
      match p, hn, hp, pl with
      | _, rfl, _, _ => D.UpIntegralForm.comap (D.SourceForm.subtype.restrictScalars embValRing)

/-- At a small exceptional prime the selector gives the marked Hecke source module. -/
lemma localSourceModule_eq_atExceptional {P : Parameters} (D : AdmissibleData P) {p : ℕ}
    [Fact p.Prime] [PadicPlace p] (h : IsExceptionalSmallPrime D.smallNonsplitPrimes D.IsExceptional p) :
    D.localSourceModule p = D.exceptionalSourceModule p h.1 h.2 :=
  localSourceModuleAt_eq_exceptional _ _ _ h

/-- At the level prime the selector gives the pullback of the Up-integral forms. -/
lemma localSourceModule_eq_atLevel {P : Parameters} (D : AdmissibleData P) [PadicPlace D.N]
    (hN : IsLevelPrime D.smallNonsplitPrimes D.N D.N) :
    D.localSourceModule D.N = D.UpIntegralForm.comap (D.SourceForm.subtype.restrictScalars embValRing) :=
  localSourceModuleAt_eq_level _ _ _ hN

/-- At an ordinary prime the selector gives the integral source. -/
lemma localSourceModule_eq_integral {P : Parameters} (D : AdmissibleData P) {p : ℕ}
    [Fact p.Prime] [PadicPlace p] (hN : p ≠ D.N)
    (h : ¬ IsExceptionalSmallPrime D.smallNonsplitPrimes D.IsExceptional p) :
    D.localSourceModule p = D.IntegralSourceForm :=
  localSourceModuleAt_eq_integral _ _ _ hN h

end AdmissibleData
