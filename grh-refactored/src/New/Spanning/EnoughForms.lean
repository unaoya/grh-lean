module

public import New.PoincareMap.NearIsometry.ReductionNearIsometry
public import New.ThetaLift.SecondMoment.ParamWOrdering
public import New.Spanning.SecondMoment.SpanningTheorem
public import New.PoincareMap.NearIsometry.SecondMomentNearIsometry
public import New.YoungDiagram.RegularParameters.AuxiliaryFormsRegularParameters
public import New.PoincareMap.SecondMoment.BadTypes
public import New.AutomorphicForm.GoodFormMultiplicities
public import Lib.Adelic.TraceFormula.CuspidalComparison
public import Lib.Adelic.TraceFormula.CuspidalType
public import New.ThetaLift.GoodLifts.LiftHeckePolynomials
public import New.Spanning.SecondMoment.MomentBounds.SpanningMomentEstimates
public import New.PoincareMap.SecondMoment.Moments
public import New.PoincareMap.Abstract.HilbertSchmidt
public import New.Spanning.Abstract.FewTranslates
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
public import New.Spanning.Abstract.PositiveType
public import New.PoincareMap.RemainingTerms.Schur.Size.SecondMomentSize
public import New.Spanning.SecondMoment.MomentBounds.MomentBoundsSpanning
public import New.Spanning.MainTerm.EnergyEstimate
public import New.PoincareMap.RemainingTerms.SquareExpansion
public import New.PoincareMap.PoincareSeries.SeriesPeriod
public import New.NumberTheory.Fields.FieldSizes.FoundationFieldSizes
public import New.NumberTheory.Size.PrimeSumData
public import New.AutomorphicForm.ShortForms
public import New.AutomorphicForm.Levels.SizeLevels
public import New.AutomorphicForm.RamifiedSourceForms.SizeRamifiedSourceForms
public import Lib.CM.FormalGroup.PrimeNotation
public import Lib.GLn.Dual
public import New.YoungDiagram.RegularParameters.KernelsRegularParameters
public import New.JetEstimates.Kernels.JetConjugateBounds
public import Lib.ClassField.HeckeCharacter.SplitTameCharacters
public import Lib.Weil.CompactLift.ThetaKernelDefs
public import Lib.Weil.DualPair.GaloisLaw
public import New.ThetaFunction.Vacuum.ShortVectors
public import New.NumberTheory.Fields.SplitLevel.UpperBoundSplitLevel
public import New.Lattice.GradedLattices
public import New.ThetaLift.AdmissibleTranslateCombinations
public import Lib.Weil.Periods.Grading
public import Lib.Adelic.AutomorphicForms.PAdicGauge
public import Lib.Adelic.Unitary.NegativeSignCounts
public import Lib.ClassField.HeckeCharacter.AlgebraicValues
public import Lib.General.LinearAlgebra.TensorChains
public import Lib.Weil.DualPair.WeilAction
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
public import New.Setting.Fields.SizesCore
public import New.NumberTheory.Fields.LevelAndTwists
public import New.NumberTheory.Fields.ChosenPlaces.FoundationChosenPlaces
public import Lib.LocalGL.Shintani.LabelCharacters
public import New.NumberTheory.Fields.SplitLevel.FoundationSplitLevel
public import New.YoungDiagram.Weights

/-!
# Theorem B for the translates of the ramified source

A bounded number of translates of the image of the ramified source span almost all of the target.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Submodule Module Real Finset LevelPlaces.LevelForm Parameters

variable {P : Parameters} (D : Data P)

/-- The factor `(5/2) (1 + log (1 / (16 ε)))` in the number of translates is at most
`5 log (1 + 2 b²)` for `ε = b⁻² / 8`. -/
lemma five_halves_mul_one_add_log_le :
    5 / 2 * (1 + log (16 * (8 * D.b ^ 2)⁻¹)⁻¹) ≤ 5 * log (1 + 2 * D.b ^ 2) := by
  have hb : 2 ≤ D.b ^ 2 := D.le_of_hasLogBound
  have h_one : 1 ≤ log (1 + 2 * D.b ^ 2) :=
    (le_log_iff_exp_le (by positivity)).2 (by linarith [exp_one_lt_three])
  have h_le : (16 * (8 * D.b ^ 2)⁻¹)⁻¹ ≤ 1 + 2 * D.b ^ 2 := by
    rw [mul_inv, inv_inv]
    linarith
  linarith [log_le_log (by positivity) h_le]

open scoped Classical in
/-- Among the affordable subsets in the supplied order, take one with largest span. -/
noncomputable def bestGoodTranslateSubset (D : Data P) (budget : ℝ)
    (order : List (Finset D.chosenGL)) : Finset D.chosenGL :=
  ((order.filter fun t ↦ decide (#t * finrank ℂ D.SourceForm ≤ budget)).argmax
    fun t ↦ finrank ℂ ↥(⨆ s ∈ t, (D.goodPoincare s).range)).getD ∅

/-- The selected subset fits the budget and dominates each affordable candidate. -/
lemma bestGoodTranslateSubset_spec (D : Data P) {budget : ℝ} (order : List (Finset D.chosenGL))
    {t : Finset D.chosenGL} (ht : t ∈ order) (h_cost : #t * finrank ℂ D.SourceForm ≤ budget) :
    #(D.bestGoodTranslateSubset budget order) * finrank ℂ D.SourceForm ≤ budget ∧
      finrank ℂ ↥(⨆ s ∈ t, (D.goodPoincare s).range) ≤
        finrank ℂ ↥(⨆ s ∈ D.bestGoodTranslateSubset budget order, (D.goodPoincare s).range) := by
  classical
  let candidates := order.filter fun t ↦ decide (#t * finrank ℂ D.SourceForm ≤ budget)
  let score (s : Finset D.chosenGL) := finrank ℂ ↥(⨆ g ∈ s, (D.goodPoincare g).range)
  have h_mem : t ∈ candidates := List.mem_filter.mpr ⟨ht, decide_eq_true h_cost⟩
  cases h_arg : candidates.argmax score with
  | none =>
    have h_empty := List.argmax_eq_none.mp h_arg
    rw [h_empty] at h_mem
    exact False.elim (List.not_mem_nil h_mem)
  | some s =>
    have h_s : s ∈ candidates.argmax score := by simp [h_arg]
    have hs_cost := of_decide_eq_true (List.mem_filter.mp (List.argmax_mem h_s)).2
    have h_selected : D.bestGoodTranslateSubset budget order = s := by
      change (candidates.argmax score).getD ∅ = s
      rw [h_arg]
      rfl
    rw [h_selected]
    refine ⟨hs_cost, ?_⟩
    change score t ≤ score s
    exact List.le_of_mem_argmax h_mem h_s

/-- **Theorem B.** There is a finite set `t` of elements of `D.chosenGL` with
`#t · dim src ≤ 5 d_T log (1 + 2 b²)` such that the images of the ramified source `src` under
`D.goodPoincare s`, for `s ∈ t`, together span at least `(1 - 4 / b²) d_T` dimensions.
Here `d_T = D.targetDim` is the target dimension and `b = D.b` is the weight at the `b`-places. -/
theorem exists_le_finrank_iSup_map_goodPoincare :
    ∃ t : Finset D.chosenGL,
      #t * finrank ℂ D.RamifiedSourceForm ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2) ∧
      (1 - 4 / D.b ^ 2) * D.targetDim ≤
        finrank ℂ ↥(⨆ s ∈ t, D.RamifiedSourceForm.map (D.goodPoincare s)) := by
  have : Nontrivial D.SourceForm := D.sourceFormCoords.nontrivial
  -- For `ε = (8 b²)⁻¹ < 1 / 16`, few translates of the image of all source forms span all but the
  -- share `16 ε = 2 / b²` of the target.
  let budget : ℝ := 5 / 2 * (1 + log (16 * (8 * D.b ^ 2)⁻¹)⁻¹) * D.targetDim
  obtain ⟨candidate, h_candidate_cost, h_candidate_span⟩ : ∃ t : Finset D.chosenGL,
      #t * finrank ℂ D.SourceForm ≤ budget ∧
      (1 - 16 * (8 * D.b ^ 2)⁻¹ : ℝ) * D.targetDim ≤
        finrank ℂ ↥(⨆ s ∈ t, (D.goodPoincare s).range) :=
    D.isSpread_goodPoincare.exists_few_le_finrank_iSup_range D.targetDim_pos (HasLogBound.pos D)
      D.lt_of_hasLogBound
  classical
  let : Fintype D.chosenGL := Fintype.ofFinite _
  obtain ⟨order, -, h_order⟩ := Finset.exists_list_nodup_eq (univ : Finset D.chosenGL).powerset
  have h_cover : candidate ∈ order := List.mem_toFinset.1
    (h_order.symm ▸ Finset.mem_powerset.2 (Finset.subset_univ candidate))
  let t := D.bestGoodTranslateSubset budget order
  obtain ⟨h_count, h_rank⟩ := D.bestGoodTranslateSubset_spec order h_cover h_candidate_cost
  have h_span : (1 - 16 * (8 * D.b ^ 2)⁻¹ : ℝ) * D.targetDim ≤
      finrank ℂ ↥(⨆ s ∈ t, (D.goodPoincare s).range) := h_candidate_span.trans (by exact_mod_cast h_rank)
  have h_few : #t * finrank ℂ D.SourceForm ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2) := by
    refine h_count.trans ?_
    dsimp only [budget]
    grw [D.five_halves_mul_one_add_log_le, mul_right_comm]
  refine ⟨t, by grw [D.RamifiedSourceForm.finrank_le, h_few], ?_⟩
  -- Passing to the ramified forms loses at most their codimension for each translate.
  have h_codim : (finrank ℂ D.SourceForm - finrank ℂ D.RamifiedSourceForm : ℝ) ≤
      D.f / (D.N - 1) * finrank ℂ D.SourceForm := by linarith [D.le_finrank_ramifiedSourceForm]
  have h_small : (D.b ^ 8)⁻¹ * (5 * log (1 + 2 * D.b ^ 2)) ≤ 2 / D.b ^ 2 := D.le_of_hasLogBound
  have h_loss : #t * (finrank ℂ D.SourceForm - finrank ℂ D.RamifiedSourceForm : ℝ) ≤
      2 / D.b ^ 2 * D.targetDim :=
    calc #t * (finrank ℂ D.SourceForm - finrank ℂ D.RamifiedSourceForm : ℝ)
        ≤ #t * ((D.b ^ 8)⁻¹ * finrank ℂ D.SourceForm) := by grw [h_codim, D.f_div_N_sub_one_le]
      _ ≤ (D.b ^ 8)⁻¹ * (5 * D.targetDim * log (1 + 2 * D.b ^ 2)) := by grw [mul_left_comm, h_few]
      _ = (D.b ^ 8)⁻¹ * (5 * log (1 + 2 * D.b ^ 2)) * D.targetDim := by ring
      _ ≤ 2 / D.b ^ 2 * D.targetDim := by grw [h_small]
  calc (1 - 4 / D.b ^ 2) * D.targetDim
      = (1 - 16 * (8 * D.b ^ 2)⁻¹) * D.targetDim - 2 / D.b ^ 2 * D.targetDim := by ring
    _ ≤ (finrank ℂ ↥(⨆ s ∈ t, D.RamifiedSourceForm.map (D.goodPoincare s)) : ℝ) := by
        linarith [finrank_biSup_range_le D.goodPoincare t D.RamifiedSourceForm, h_span, h_loss]

end New.Data

end
