module

public import MainProof.Data.CompositeLift
public import MainProof.Data.PrimeLosses
public import MainProof.Data.TranslationIntegrality
public import MainProof.Data.IntegralSourceForms
import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaces
public import AutomorphicTheory.AutomorphicForm.General.GaugeBounds
public import AutomorphicTheory.ThetaLift.Chains.ChainGauge
public import AutomorphicTheory.AutomorphicForm.General.GaugeLatticeSum
public import AutomorphicTheory.ThetaLift.Chains.EndomorphismTransport
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.InducedLevelPrimePlaces
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import NumberTheory.NumberFields.General.NumberTheory.LevelGeneratorPlaces
public import AutomorphicTheory.ThetaLift.UpperRow.TranslationSupport
public import MainProof.Data.MarkedPlaces
public import AutomorphicTheory.ThetaLift.Kernels.KernelGauge
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.RestrictionGauge
public import AutomorphicTheory.ThetaLift.UpperRow.ChainValuation
public import MainProof.Data.ColumnLiftData
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.AutomorphicForm.General.CyclicAverages
public import AutomorphicTheory.AutomorphicForm.General.LocalScalingUnits
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import MainProof.Data.Size
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import MainProof.Data.Sizes.ScaleAndTowerBounds
public import MainProof.Data.SourceFormSpace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamificationProjection
public import NumberTheory.ProductFormula.ProductFormula
public import AutomorphicTheory.AutomorphicForm.SourceForms.Integrality
public import AutomorphicTheory.ThetaLift.Weil.Unramified.HeckeTransfer
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.PadicGeneratorNorm
public import AutomorphicTheory.AutomorphicForm.General.SphericalHeckeAtSplitPlace
public import MainProof.Data.CyclotomicPlaceOrder
public import AutomorphicTheory.AutomorphicForm.SourceForms.MarkedHeckeOperators
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.ThetaFunction.CM.FormalGroup.PrimeGains
public import AutomorphicTheory.ThetaFunction.JetEstimates.Divisibility.DiagramComparison
public import Representations.SchurModule.YoungDiagram.General.TruncatedDiagramCounts
public import MainProof.Data.PrimeLossBounds
public import AutomorphicTheory.ThetaLift.Divisibility.GainComparison
public import AutomorphicTheory.ThetaLift.Kernels.SchurJetGauge
public import AutomorphicTheory.ThetaLift.Divisibility.RestrictedChainValuation
public import AutomorphicTheory.ThetaLift.Kernels.SplitHecke
public import AutomorphicTheory.ThetaLift.UpperRow.HeckeTransfer
public import Representations.SchurModule.YoungDiagram.General.SourceBoxCounts
public import AutomorphicTheory.ThetaLift.Divisibility.NeighborLiftValuation
public import AutomorphicTheory.ThetaLift.Divisibility.ExceptionalPrimes.ValuationAtNonSplitPrimes
public import Representations.SchurModule.YoungDiagram.Sizes.MarkedDiagramCounts
public import AutomorphicTheory.ThetaLift.Chains.GluingCoefficients
public import AutomorphicTheory.ThetaLift.UpperRow.ChainDatumExpansion
public import AutomorphicTheory.ThetaLift.Divisibility.ExceptionalPrimes.ExceptionalSourceValuation
public import AutomorphicTheory.ThetaLift.Divisibility.PrimeLossTotals
public import Foundations.Analysis.General.Analysis.HarmonicSums
public import MainProof.Data.TargetParameter
public import AutomorphicTheory.ThetaLift.Divisibility.OrdinaryPrimeChainGauge

/-! # Gauge bounds for expanded lifts at ordinary primes -/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Module Finset Submodule Real Matrix GeneralLinearGroup

namespace New.Data

/-- The standard chain diagrams satisfy the weight comparison at each nonterminal stage. -/
lemma diagramWeightBounds_for_chainGauge {P : Parameters} (D : Data P) (j : ℕ) (hj : j < D.m) :
    DiagramWeightBounds D.liftColumnCounts D.weight D.aPlaces (D.n (j + 1)) D.k D.a D.x₁
      (D.x ^ 60) := by
  have := D.hasLogUpper_of_le (D.n_mono hj)
  have h_weight (τ : D.Φ) : D.liftWeight 1 τ = D.weight τ + 3 * D.halfGap := by
    rw [D.liftWeight_eq, Data.gap]
    omega
  exact diagramWeightBounds_columnCountsAt D.k D.t D.halfGap D.a j D.aPlaces
    D.weight (D.liftWeight 1) D.x D.x₁
    (one_lt_rank_of_liftBounds D.ten_thousand_le_m D.hundred_mul_m_le_k)
    D.k_add_t_add_one_le_halfGap (fun τ ↦ ⟨(D.weight_mem_Icc τ).1, D.le_of_hasLogBound⟩)
    h_weight (fun τ ↦ D.liftWeight_le_weight_add D.nat_le_of_hasLogBound τ)
    D.le_of_hasLogBound D.le_of_hasLogBound

/-- For a small nonsplit prime, an expanded lift of an integral source vector has
the loss from collisions and diagram comparison, minus the gain. -/
theorem gaugeLe_expandedChain_of_smallNonsplit {P : Parameters} {D : Data P} {p : ℕ}
    [Fact p.Prime] [PadicPlace p]
    {ϑ : ClassField.TameChar D.E (D.M * D.N)} {Ψ : D.Translations →₀ ℂ}
    (hQ : p.Coprime ϑ.normQ)
    (h_small : D.IsSmallNonsplit p)
    (h_support : ∀ x ∈ Ψ.support, x ∈ Seesaw.weightedChainTranslations D.X (ϑ.normQ * D.N)
      (star (D.piM : 𝔸f D.E)))
    (h_chain : IsIntegralWeightedChain (p := p) (D.liftKernel ϑ) D.m Ψ D.translateDatum)
    {φ : D.SourceForm} (hφ : φ ∈ D.IntegralSourceForm) :
    let collisionLoss : ℝ := D.m * ThetaFunction.collisionSum P.d p D.a D.aPlaces ∅
      (fun e ↦ D.placeOfInt (-p ^ e))
    let comparison := diagramComparisonLossSum P.d p D.m (fun j ↦ D.n (j + 1))
      D.liftColumnCounts (fun i ↦ Equiv.mulLeft (D.placeOfInt (-p ^ i))) ∅ D.x₁ (D.x ^ 60)
    GaugeLe 1 (p ^ (collisionLoss + comparison - D.gain p))
      (ThetaLift.weightedChainSum (D.liftKernel ϑ) Ψ D.translateDatum D.m φ.val) := by
  classical
  let weight (j : ℕ) := D.hasWeight_liftChar (ϑ := ϑ.pow j.succ) (j := j.succ)
  let h_a (j : ℕ) := ((weight j).hasWeight_rankTwist (n := D.X j)).of_weight_eq
    (by grind [lastEntry, lastWeightEntryAt, card_X] :
      (fun τ : D.Φ ↦ (Fintype.card (D.X j) / 2 : ℕ) - D.liftWeight (j + 1) τ : D.Φ → ℤ) =
        D.lastEntry (j + 1))
  let h_b (j : ℕ) := (weight j).hasWeight_rankTwist (n := D.X (j + 1))
  obtain ⟨hp_M, hp_N, -⟩ := h_small.not_dvd_M_mul_N
  have h_standard (x : D.Translations) (hx : x ∈ Ψ.support) (j : ℕ) :
      (D.translateDatum x j).val ∈ Parameters.standardData (D.homX j) 1 :=
    translateDatum_mem_standardData hQ hp_N (h_support x hx) j (.inr hp_M)
  simpa only [ordinaryPrimeLoss, card_X] using!
    ThetaLift.gaugeLe_weightedChainSum_of_standardData_of_nonsplit
      (P := P) (s := D.towerExp) (p := p) (m := D.m) (k := D.k) (a := D.a)
      (K := D.levelX) D.isLiftWeight_columnCount h_a h_b D.weight D.aPlaces
      (HasLogBound.pos D).ne' h_small (by positivity)
      (fun j hj ↦ by simpa only [card_X] using D.diagramWeightBounds_for_chainGauge j hj)
      (norm_padic_star_le_one_of_isIntegral D.piMBar.prop.algebraMap)
      h_chain (fun x hx j _ ↦ h_standard x hx j) φ.prop hφ.2

/-- Away from the level prime and the small nonsplit primes, the expanded lift
preserves the gauge bound one. -/
theorem gaugeLe_expandedChain_of_notMem_smallNonsplit {P : Parameters} {D : Data P} {p : ℕ}
    [Fact p.Prime] [PadicPlace p]
    {ϑ : ClassField.TameChar D.E (D.M * D.N)} {Ψ : D.Translations →₀ ℂ}
    (hQ : p.Coprime ϑ.normQ)
    (hN : p ≠ D.N) (h_mem : p ∉ D.smallNonsplitPrimes)
    (h_support : ∀ x ∈ Ψ.support, x ∈ Seesaw.weightedChainTranslations D.X (ϑ.normQ * D.N)
      (star (D.piM : 𝔸f D.E)))
    (h_chain : IsIntegralWeightedChain (p := p) (D.liftKernel ϑ) D.m Ψ D.translateDatum)
    {φ : D.SourceForm} (hφ : φ ∈ D.IntegralSourceForm) :
    GaugeLe 1 1 (ThetaLift.weightedChainSum (D.liftKernel ϑ) Ψ D.translateDatum D.m φ.val) := by
  classical
  let weight (j : ℕ) := D.hasWeight_liftChar (ϑ := ϑ.pow j.succ) (j := j.succ)
  let h_a (j : ℕ) := ((weight j).hasWeight_rankTwist (n := D.X j)).of_weight_eq
    (by grind [lastEntry, lastWeightEntryAt, card_X] :
      (fun τ : D.Φ ↦ (Fintype.card (D.X j) / 2 : ℕ) - D.liftWeight (j + 1) τ : D.Φ → ℤ) =
        D.lastEntry (j + 1))
  let h_b (j : ℕ) := (weight j).hasWeight_rankTwist (n := D.X (j + 1))
  have hd : p ≠ P.d := by
    rintro rfl
    exact h_mem (mem_smallNonsplitPrimes_iff_isSmallNonsplit.2
      ⟨D.lt_of_hasLogBound, by simp [chiK, ZMod.natCast_self]⟩)
  have h_generator : D.piMBar ≠ 0 :=
    NumberFields.ne_zero_of_mul_star_eq_natCast (N := D.M)
      (by simpa only [Data.M, Nat.cast_mul] using D.piMBar_mul_star)
  exact ThetaLift.gaugeLe_weightedChainSum_of_standardData_of_prime_ne
    (P := P) (s := D.towerExp) (p := p) (K := D.levelX)
    D.isLiftWeight_columnCount h_a h_b h_generator hd h_chain
    (fun x hx j _ ↦ translateDatum_mem_standardData hQ hN (h_support x hx) j (.inl rfl)) φ.prop hφ.2

end New.Data
