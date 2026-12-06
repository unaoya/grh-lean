module

public import MainProof.Data.IntegralSourceForms
public import AutomorphicTheory.AutomorphicForm.General.LocalSourceModule
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import New.NumberTheory.Sizes.LevelPrimes
public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.AutomorphicForm.General.CyclicAverages
public import AutomorphicTheory.AutomorphicForm.General.LocalScalingUnits
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import MainProof.Data.Size
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import New.Setting.Sizes.ScaleAndTowerBounds
public import MainProof.Data.SourceFormSpace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamificationProjection
public import NumberTheory.ProductFormula.ProductFormula
public import AutomorphicTheory.AutomorphicForm.SourceForms.Integrality
public import AutomorphicTheory.AutomorphicForm.SourceForms.ScalingPrimitives
public import New.NumberTheory.Twists.LevelPrimeCharacters
public import AutomorphicTheory.AutomorphicForm.General.UpOperator
public import AutomorphicTheory.AutomorphicForm.SourceForms.LevelPrimeSourceForms
public import AutomorphicTheory.AutomorphicForm.General.SphericalHeckeAtSplitPlace
public import New.NumberTheory.Marked.MarkedPlaces
public import New.Setting.Data.CyclotomicPlaceOrder
public import AutomorphicTheory.AutomorphicForm.SourceForms.MarkedHeckeOperators
public import MainProof.Data.PrimeLossBounds
public import Representations.SchurModule.YoungDiagram.Weights.WeightColumns

/-!
## Relation to the literature

Source: undetermined.

# Local source modules for the projected Poincaré bounds

At the split level prime, the source module is the preimage of the integral
source forms under a power of the Up operator. Away from the level prime, the
module uses the integral source and the Hecke operators at marked places.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

local instance {P : Parameters} (D : Data P) [PadicPlace D.N] :
    IsSplitLevel (P.conjugateInducedPlaces D.towerExp D.N) D.N :=
  P.isSplitLevel_conjugateInducedPlaces D.towerExp D.N (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq)

section PlacesAtLevel

open Matrix Finset Valued WithZero New IsSplitLevel Gf

/-! ## Standard data -/

namespace New.Data

variable {P : Parameters} (D : Data P) [PadicPlace D.N]

/-- Forms on `X_j` as a representation of `GL` at `Σ_N`, in a basis of `L_j`. -/
abbrev formRepAtN (j : ℕ) : Rep ℂ (GL (D.X j) (LocProd (P.conjugateInducedPlaces D.towerExp D.N))) :=
  Rep.of (X := D.FormX j)
    ((algFormRep (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a))
      (D.lastEntry j)).comp (D.conjEmbedGL j))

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
  have h_mod := Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq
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

end New.Data

end PlacesAtLevel

end

namespace New.Data

open scoped Classical Pointwise in
/-- At an exceptional prime below `x₁`, the local source module is `Y ^ m M + p ^ j_p M`. Here `M`
is the integral source and `Y` is the scaled Hecke product for the full mark. The exponent
`j_p` is `collisionExponent p`. At the level prime the module is the pullback of
`UpIntegralForm`, and at the remaining primes it is the integral source. -/
noncomputable def localSourceModule {P : Parameters} (D : Data P) (p : ℕ) [hp : Fact p.Prime]
    [pl : PadicPlace p] : Submodule embValRing D.SourceForm :=
  localSourceModuleAt p D.N D.smallNonsplitPrimes (D.IsExceptional p) D.IntegralSourceForm
    (fun hm he ↦
      let marks := D.fullMark (p := p)
      letI := D.cyclotomicPlaceOrder
      have h_cover : NumberFields.IsConjugateCoveringImage marks D.aPlaces (inducedPlace (p := p)) :=
        Parameters.isConjugateCoveringImage_firstConjugateImage_of_class_one
          (P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp))) D.aPlaces
          (fun _ ↦ by simp [aPlaces]) he.chiK_eq_neg_one he.odd_o₀
          (D.m_even.two_dvd.trans he.m_dvd_orderOf)
      have hp_lt := (mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 hm).1
      have hp_level := (NumberFields.prime_not_dvd_level_product_of_lt_cutoff
        D.levelPrime_prime D.N_prime hp_lt (fun _ ↦ D.le_of_hasLogBound) D.le_of_hasLogBound).2.2
      scaledSplitHeckeAtLevelProduct (p := p)
        (algFormRep
          (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a))
          (D.lastEntry 0))
        (D.levelX 0) IsLevel.le marks.attach.toList (fun l : marks ↦ l.val)
        (fun l ↦ maxCompactAt_le_of_prime_not_dvd_congruenceNorms
          (J := D.levelX 0) (u := FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
          D.piM_mul_star D.piN_mul_star (fun ⟨_, _, hw, _⟩ ↦ hw)
          hp_level (Parameters.natCast_mem_asIdeal_of_mem_image_inducedPlace
            (h_cover.subset_image l.2)) le_rfl)
        (fun l ↦ FinPlace.isSplit_of_mem_of_star_notMem l.2 (h_cover.star_notMem l.val l.2))
        (p.clog D.m)
        (fun l ↦ D.heckeScalingExponent l.val))
    D.m (D.collisionExponent p) fun hn ↦
      match p, hn, hp, pl with
      | _, rfl, _, _ => D.UpIntegralForm.comap (D.SourceForm.subtype.restrictScalars embValRing)

end New.Data
