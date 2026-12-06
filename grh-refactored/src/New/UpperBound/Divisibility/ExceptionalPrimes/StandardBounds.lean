module

public import MainProof.Data.CompositeLift
import MainProof.Data.PrimeLosses
public import MainProof.Data.TranslationIntegrality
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
public import New.NumberTheory.Marked.MarkedPlaces
public import AutomorphicTheory.ThetaLift.Kernels.KernelGauge
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.RestrictionGauge
public import AutomorphicTheory.ThetaLift.UpperRow.ChainValuation
public import MainProof.Data.ColumnLiftData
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
public import AutomorphicTheory.ThetaLift.Weil.Unramified.HeckeTransfer
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.PadicGeneratorNorm
public import AutomorphicTheory.AutomorphicForm.General.SphericalHeckeAtSplitPlace
public import New.Setting.Data.CyclotomicPlaceOrder
public import AutomorphicTheory.AutomorphicForm.SourceForms.MarkedHeckeOperators
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.ThetaFunction.CM.FormalGroup.PrimeGains
public import AutomorphicTheory.ThetaFunction.JetEstimates.Divisibility.DiagramComparison
public import Representations.SchurModule.YoungDiagram.General.TruncatedDiagramCounts
public import New.LowerBound.NormalizedChainVolume.NearPairs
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
public import AutomorphicTheory.ThetaLift.Divisibility.ExceptionalPrimes.MarkedChainGauge
public import New.UpperBound.Divisibility.OrdinaryPrimeStandardBounds
public import AutomorphicTheory.AutomorphicForm.General.LocalSourceModule
public import AutomorphicTheory.AutomorphicForm.SourceForms.ScalingPrimitives
public import New.NumberTheory.Twists.LevelPrimeCharacters
public import AutomorphicTheory.AutomorphicForm.General.UpOperator
public import AutomorphicTheory.AutomorphicForm.SourceForms.LevelPrimeSourceForms
public import Representations.SchurModule.YoungDiagram.Weights.WeightColumns
public import New.UpperBound.Divisibility.LocalSourceModule
public import New.UpperBound.Divisibility.ExceptionalPrimes.HeckeTransferAtPlace

/-! # Gauge bounds for expanded lifts at marked exceptional primes -/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Module Finset Submodule Real Matrix GeneralLinearGroup

namespace New.Data

open scoped Classical in
/-- At a marked place and its conjugate, the sums of the last weight entries agree. -/
private lemma sum_lastEntry_eq_sum_star_of_mem_mark {P : Parameters} {D : Data P} {p : ℕ}
    [Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)}
    (h_geometry : NumberFields.IsConjugateDisjointImage Λ D.aPlaces (inducedPlace (p := p)))
    (h_exc : D.IsExceptional p) (j : ℕ) {l : FinPlace D.E} (hl : l ∈ Λ) :
    (∑ τ ∈ univ.filter (fun τ : D.Φ ↦ inducedPlace (p := p) τ = l), D.lastEntry (j + 1) τ) =
    (∑ τ ∈ univ.filter (fun τ : D.Φ ↦ inducedPlace (p := p) τ = star l), D.lastEntry (j + 1) τ) := by
  have h :
      (∑ τ ∈ univ.filter (fun τ : D.Φ ↦ inducedPlace (p := p) τ = l), (D.lastEntry (j + 1) τ : ℝ)) =
      (∑ τ ∈ univ.filter (fun τ : D.Φ ↦ inducedPlace (p := p) τ = star l), (D.lastEntry (j + 1) τ : ℝ)) := by
    have h_sum := Parameters.sum_weighted_inducedPlace_eq_sum_star_of_inert_of_subset_image
      (P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp)))
      h_exc.chiK_eq_neg_one h_exc.odd_o₀ D.aPlaces
      (fun τ hτ ↦ by simpa [aPlaces] using hτ)
      ((singleton_subset_iff.2 hl).trans h_geometry.subset_image)
      (D.liftWeight (j + 1)) (D.offWeight + (j + 1) * D.gap + D.halfGap) D.bPlaces
      (fun τ hτ ↦ D.placeClass_of_mem_bPlaces τ hτ)
      (fun τ hτ ↦ by rw [D.liftWeight_eq, D.weight_eq_ite, ite_eq_right hτ])
      (fun w _ ↦ ((D.n j / 2 - w : ℤ) : ℝ))
    simpa [lastEntry, lastWeightEntryAt, star_eq_iff_star_eq (r := inducedPlace _),
      eq_comm (a := star l)] using h_sum
  exact_mod_cast h


/-- At a small exceptional prime, a vector in the local source module has
expanded-lift loss bounded by the full marked-prime loss minus the gain. -/
theorem gaugeLe_expandedChain_of_exceptional {P : Parameters} {D : Data P} {p : ℕ}
    [hp : Fact p.Prime] [PadicPlace p]
    {ϑ : ClassField.TameChar D.E (D.M * D.N)} {Ψ : D.Translations →₀ ℂ}
    (hQ : p.Coprime ϑ.normQ)
    (h_mem : p ∈ D.smallNonsplitPrimes) (h_exc : D.IsExceptional p)
    (h_support : ∀ x ∈ Ψ.support, x ∈ Seesaw.weightedChainTranslations D.X (ϑ.normQ * D.N)
      (star (D.piM : 𝔸f D.E)))
    (h_chain : IsIntegralWeightedChain (p := p) (D.liftKernel ϑ) D.m Ψ D.translateDatum)
    {φ : D.SourceForm} (hφ : φ ∈ D.localSourceModule p) :
    GaugeLe 1 (p ^ (D.exceptionalPrimeLoss p - D.gain p))
      (ThetaLift.weightedChainSum (D.liftKernel ϑ) Ψ D.translateDatum D.m φ.val) := by
  classical
  let columns := D.liftColumnCounts
  let kernel := D.liftKernel ϑ
  let expanded := Ψ
  let translatedDatum := D.translateDatum
  let columnHom := D.homX
  have h_small : D.IsSmallNonsplit p := mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 h_mem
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
  let := D.cyclotomicPlaceOrder
  let Λ := D.fullMark (p := p)
  have h_cover : NumberFields.IsConjugateCoveringImage Λ D.aPlaces (inducedPlace (p := p)) :=
    Parameters.isConjugateCoveringImage_firstConjugateImage_of_class_one
      (P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp))) D.aPlaces
      (fun _ ↦ by simp [aPlaces]) h_exc.chiK_eq_neg_one h_exc.odd_o₀
      (D.m_even.two_dvd.trans h_exc.m_dvd_orderOf)
  let h_geometry := h_cover.toIsConjugateDisjointImage
  simp only [localSourceModule, localSourceModuleAt, h_mem, h_exc, dite_true] at hφ
  have hp_level := (NumberFields.prime_not_dvd_level_product_of_lt_cutoff
    D.levelPrime_prime D.N_prime h_small.1 (fun _ ↦ D.le_of_hasLogBound) D.le_of_hasLogBound).2.2
  have h_above (l : Λ) : (p : NumberField.RingOfIntegers D.E) ∈ l.val.asIdeal :=
    Parameters.natCast_mem_asIdeal_of_mem_image_inducedPlace (h_geometry.subset_image l.2)
  have h_split (l : Λ) : l.val.IsSplit :=
    FinPlace.isSplit_of_mem_of_star_notMem l.2 (h_geometry.star_notMem l.val l.2)
  have h_sph (l : Λ) : maxCompactAt (D.X 0) l.val ≤ D.levelX 0 :=
    maxCompactAt_le_of_prime_not_dvd_congruenceNorms
      (J := D.levelX 0) (u := FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
      D.piM_mul_star D.piN_mul_star (fun ⟨_, _, hw, _⟩ ↦ hw)
      hp_level (h_above l) le_rfl
  let Y : Module.End embValRing D.SourceForm :=
    scaledSplitHeckeAtLevelProduct (p := p) (algFormRep columns (D.lastEntry 0))
      (D.levelX 0) IsLevel.le Λ.attach.toList (fun l : Λ ↦ l.val) h_sph
      h_split (p.clog D.m)
      (fun l ↦ D.heckeScalingExponent l.val)
  let chainMap := (ThetaLift.weightedChainSum kernel expanded translatedDatum D.m).comp
    D.SourceForm.subtype
  let transferCost (j : ℕ) : ℝ := (#Λ : ℝ) * D.transferExponent p +
    neighborLiftGaugeExponent (E := D.E) P.d p (placesInducing Λ) columns (P.partner D.towerExp p)
      (D.n (j + 1)) (p.clog D.m)
  have hsupport : IsConjugateNeighborSupport (p := p) Λ :=
    IsConjugateNeighborSupport.of_inert h_exc.1 h_geometry.star_notMem
      (fun _ hl ↦ Parameters.valuation_natCast_eq_exp_neg_one_of_inert_of_mem_image
        (h_geometry.subset_image hl) h_exc.1)
  have h_set : placesInducingAt (p := p) Λ = placesInducing Λ :=
    Finset.filter_congr fun _ _ ↦ Iff.rfl
  have h_scaling (j : ℕ) :
      (∑ τ ∈ placesInducingAt (p := p) Λ,
        (heightOneColumns columns (Fintype.card (D.X (j + 1))) τ : ℝ)) =
        ∑ l ∈ Λ.attach, (D.heckeScalingExponent l.val : ℝ) := by
    rw [h_set, card_X, Λ.sum_attach (fun l ↦ (D.heckeScalingExponent l : ℝ))]
    have h_rank : 1 < D.n (j + 1) := by
      rw [n_apply]
      exact (one_lt_rank_of_liftBounds D.ten_thousand_le_m D.hundred_mul_m_le_k).trans_le
        (le_columnStageRank D.k D.t (j + 1))
    calc
      _ = (D.a : ℝ) * #(D.aPlaces ∩ placesInducing Λ) :=
        sum_heightOneColumns_columnCountsAt D.k D.t D.gap D.a D.aPlaces (D.liftWeight 1)
          h_rank (placesInducing Λ)
      _ = _ := by
        rw [← Nat.cast_sum]
        have h_fibers := D.aPlaces.sum_scaledFiberCard (inducedPlace (p := p)) D.a Λ
        rw [show D.aPlaces ∩ placesInducing Λ =
          D.aPlaces.filter (fun τ ↦ inducedPlace (p := p) τ ∈ Λ) by
            simp only [placesInducing, Finset.inter_filter, Finset.inter_univ]]
        exact_mod_cast h_fibers.symm
  have h_moved_gauge (v : D.SourceForm) (hv : v ∈ D.IntegralSourceForm) :
      GaugeLe 1 (p ^ ∑ j ∈ range D.m, transferCost j) (chainMap ((Y ^ D.m) v)) := by
    have h := ThetaLift.gaugeLe_weightedChainSum_markedHeckeProduct_pow_of_neighbors
      (P := P) (s := D.towerExp) (p := p) (m := D.m) (order := p.clog D.m) (K := D.levelX)
      (c := star (D.piMBar : ℂ)) D.isLiftWeight_columnCount h_a h_b
      (norm_padic_star_le_one_of_isIntegral D.piMBar.prop.algebraMap) h_exc.1 Λ hsupport
      h_split h_sph (fun l ↦ D.heckeScalingExponent l.val)
      (transfer := D.transferExponent p)
      (fun j l ↦ heckeTransferCoeffAt h_geometry h_exc l.2 ϑ j)
      h_standard (fun j _ hl ↦ sum_lastEntry_eq_sum_star_of_mem_mark h_geometry h_exc j hl)
      h_scaling h_chain
      (fun x hx j l _ hb ↦ (D.liftKernel ϑ j).omega_eq_self_of_vacuum_of_mem_maxCompactAt
        (liftKernel_ω ..) (h_split l)
        (charUnramifiedAt_rankTwist_of_inducedPlace hQ h_small.1 (h_split l)
          (h_geometry.subset_image l.2) (j + 1) j)
        (D.translateDatum x j)
        (projOn_translateDatum_eq_self_of_inducedPlace hQ h_small.1 (h_split l)
          (h_geometry.subset_image l.2) (h_support x hx) j) hb)
      (fun x hx j l ↦
        (heckeTransferCoeffAt_spec hQ h_small.1 h_geometry h_exc l.val l.2 j h_support).2 x hx)
      (fun j hj l i _ ↦
        (heckeTransferCoeffAt_spec hQ h_small.1 h_geometry h_exc l.val l.2 j h_support).1 hj i)
      v hv.2
    simpa only [h_set, card_X, transferCost] using! h
  have h_ne : p ≠ P.d := ne_of_chiK_ne_zero (by simp [h_exc.1])
  have h_sum : ThetaFunction.collisionSum P.d p D.a D.aPlaces ∅
      (fun e ↦ D.placeOfInt (-p ^ e)) ≤ 2 * D.f * D.a / p := by
    simpa only [pow_one] using ThetaFunction.collisionSum_le_of_exponent_ge P.d p
      (Nat.cast_nonneg D.a) D.aPlaces ∅ (fun e ↦ D.placeOfInt (-p ^ e)) (o := 1)
      (fun h ↦ (mem_positivePartnerExponents.1 h.1).1)
  have h_collision_bound :
      D.m * ThetaFunction.collisionSum P.d p D.a D.aPlaces ∅
        (fun e ↦ D.placeOfInt (-p ^ e)) ≤ D.collisionExponent p :=
    (mul_le_mul_of_nonneg_left h_sum (Nat.cast_nonneg D.m)).trans (Nat.le_ceil _)
  refine (ThetaLift.gaugeLe_of_mem_markedSource
    (P := P) (s := D.towerExp) (p := p) (m := D.m) (k := D.k) (a := D.a)
    chainMap (M := D.IntegralSourceForm) (T := Y ^ D.m) (cut := D.collisionExponent p)
    Λ (placesInducing Λ) D.aPlaces (fun j ↦ D.n (j + 1)) (p.clog D.m)
    (D.transferExponent p) D.weight D.x₁ (D.x ^ 60)
    (HasLogBound.pos D).ne' h_small (by positivity) h_ne
    (Parameters.collisionSum_eq_zero_of_inert_and_conjugate_cover
      D.a D.aPlaces Λ h_exc.1 h_cover.mem_or_star_mem) D.diagramWeightBounds_for_chainGauge h_moved_gauge
      (fun v hv ↦ gaugeLe_expandedChain_of_smallNonsplit hQ h_small h_support h_chain hv)
    h_collision_bound φ hφ).rpow_mono ?_
  rw [D.exceptionalPrimeLoss_eq_of_inert h_exc.1 (inferInstance : PadicPlace p)]
  apply sub_le_sub_right
  apply add_le_add le_rfl
  unfold fullMarkLoss markedLiftLoss
  exact le_add_of_nonneg_right (by unfold Finset.markedColengthLoss; positivity)

end New.Data
