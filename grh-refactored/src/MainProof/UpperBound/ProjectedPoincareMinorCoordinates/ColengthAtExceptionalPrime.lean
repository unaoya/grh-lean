module

public import AutomorphicTheory.ThetaLift.Divisibility.PrimeKindPartition
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.SourceCoordinates
public import MainProof.Data.PrimeLosses.PrimeKinds
public import MainProof.Data.PrimeLosses
public import MainProof.Data.PrimeLosses.PrimeLossEstimates
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.PrimeLosses
import AutomorphicTheory.AutomorphicForm.SourceForms.MarkedLocalCompact
import AutomorphicTheory.AutomorphicForm.General.AdaptedGaugeCoordinates
import Foundations.Analysis.General.Analysis.PrimePowerBounds
import KeyTheorems.HeckeColength.MarkOperator
public import KeyTheorems.HeckeColength.Setting.LargeDegreeBounds
public import KeyTheorems.HeckeColength.SourceForms.HeckeEdgeCoordinates
public import AutomorphicTheory.AutomorphicForm.General.PrimeLevelCoordinates
public import NumberTheory.ProductFormula.MinorCoordinates.ExceptionalMinorCoordinates
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.Defs
public import MainProof.Data.LevelsAndForms
public import MainProof.Data.HermitianSpaces
public import MainProof.Data.Sizes.Field
public import MainProof.Data.Sizes.LevelPrimes
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Scales
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.LocalSourceModule
public import MainProof.UpperBound.ProjectedPoincareMinorCoordinates.Sizes

/-!
# Source colength at an exceptional prime

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil HeckeColength ProductFormula

@[expose] public section

noncomputable section

open scoped NNReal ENNReal Pointwise

namespace AdmissibleData

open Finset Real

/-- At a small nonsplit exceptional prime, the coordinates lie in
`D.exceptionalSourceLatticeAt ι hm`. The colength norm relative to
`D.ramifiedIntegralLatticeAt ι` is at most the prime raised to
`D.exceptionalPrimeLoss ι.prime * Module.finrank ℂ D.SourceForm`. -/
theorem exists_ramifiedSourceCoordinates_at_exceptionalPrime
    {P : Parameters} (D : AdmissibleData P) (ι : PrimePadicIso)
    (hm : IsExceptionalSmallPrime D.smallNonsplitPrimes D.IsExceptional ι.prime) :
    ∃ cs : D.RamifiedSourceForm →ₗ[ℂ] (D.ramifiedSourceCoordinateIndex → ℂ),
      coordinateLattice ι cs ≤ D.exceptionalSourceLatticeAt ι hm ∧
      colengthNorm ι cs (D.ramifiedIntegralLatticeAt ι) ≤
        ENNReal.ofReal (((ι.prime : ℕ) : ℝ) ^
        (D.exceptionalPrimeLoss ι.prime * Module.finrank ℂ D.SourceForm)) := by
  classical
  let : PadicPlace ι.prime := ι.place
  let p : ℕ := ι.prime
  let marks := D.fullMark (p := p)
  let := D.cyclotomicPlaceOrder
  have h_small := mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 hm.1
  have h_cover : NumberFields.IsConjugateCoveringImage marks D.aPlaces (inducedPlace (p := p)) :=
    IsExceptional.isConjugateCoveringImage_fullMark (D := D) (p := p) hm.2
  let h_geometry := h_cover.toIsConjugateDisjointImage
  have hp_level := (NumberFields.prime_not_dvd_level_product_of_lt_cutoff
    D.levelPrime_prime D.N_prime h_small.1 (fun _ ↦ D.le_of_hasLogBound) D.le_of_hasLogBound).2.2
  have h_local (l : marks) : l.val.IsSplit ∧ maxCompactAt (D.X 0) l.val ≤ D.levelX 0 :=
    h_geometry.isSplit_and_maxCompactAt_le
      (J := D.levelX 0) (u := FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
      (fun τ _ ↦ p_mem_inducedPlace (p := p) τ)
      D.piM_mul_star D.piN_mul_star (fun ⟨_, _, hw, _⟩ ↦ hw)
      hp_level le_rfl l.2
  have h_sph (l : marks) := (h_local l).2
  let operators (l : marks) : Module.End ι.integers D.SourceForm :=
    scaledSplitHeckeAtLevel (p := p) (algFormRep D.liftColumnCounts (D.lastEntry 0))
      (D.levelX 0) IsLevel.le (h_sph l)
      (h_local l).1
      (p.clog D.m) (D.heckeScalingExponent l.val)
  obtain ⟨ev, F, h_ev, h_range⟩ := AutomorphicForm.exists_classCoordinates_integralFormAt_one
    (κ := D.liftColumnCounts)
    (e := D.lastEntry 0) (K := D.levelX 0) ι D.classAut_levelX_zero_eq_bot
  let cost (l : FinPlace D.E) : ℝ :=
    12 * D.heckeScalingExponent l / (D.m * p) + 1 / (D.m ^ 2 * D.f) * D.collisionExponent p
  have h_marked_colength (u : marks) :
      IsOntoUpToColength (p : embValRing) D.IntegralSourceForm (D.collisionExponent p)
        (operators u) (cost u * Module.finrank ℂ D.SourceForm) :=
    open HeckeColength Columns Parameters RingHom Module Real IsLocalization AtPrime NumberField in by
      let l : FinPlace D.E := u.val
      have hl : l ∈ marks := u.prop
      have h_exc : D.IsExceptional p := hm.2
      have hp_lt : (p : ℝ) < D.x₁ := h_small.1
      have h_level : maxCompactAt (D.X 0) l ≤ D.levelX 0 := h_sph u
      let number : D.X 0 ≃ Fin D.k := Fintype.equivFinOfCardEq (by simp [D.card_X 0])
      have h_rank : 1 < Fintype.card (D.X 0) := by
        rw [card_X, AdmissibleData.TowerRanks.n_apply_zero]
        exact one_lt_rank_of_liftBounds D.ten_thousand_le_m D.hundred_mul_m_le_k
      have h_row (τ : D.Φ) (hτ : τ ∈ D.aPlaces) (h : ℕ) (_ : 0 < h) (hh : h < Fintype.card (D.X 0)) :
          D.liftColumnCounts τ h = if h = 1 then D.a else 0 := by
        simpa only [liftColumnCounts, columnCountsAt, firstRowExcessAt, ite_eq_left hτ] using
          SchurModule.columnCountAt_eq_oneRow_at_initialColumnStage (gap := D.gap)
            (firstWeight := D.liftWeight 1 τ) (long := firstRowExcessAt D.aPlaces D.a τ) D.k_pos hh
      have h_empty (τ : D.Φ) (hτ : τ ∉ D.aPlaces) (h : ℕ) (_ : 0 < h)
          (hh : h < Fintype.card (D.X 0)) : D.liftColumnCounts τ h = 0 := by
        simpa only [liftColumnCounts, columnCountsAt, firstRowExcessAt, ite_eq_right hτ, ite_self] using
          SchurModule.columnCountAt_eq_oneRow_at_initialColumnStage (gap := D.gap)
            (firstWeight := D.liftWeight 1 τ) (long := firstRowExcessAt D.aPlaces D.a τ) D.k_pos hh
      have h_size {N : ℕ} [NeZero N] (T : FrobeniusCycle N (valuationRingAt l) embValRing)
          (hT_p : T.p = p) (h_pos : 0 < T.frobExp) (h_order : T.frobExp ≤ T.p.clog D.m)
          (hN : N ≤ Fintype.card D.Φ) (h_mN : D.m ≤ T.frobExp * N) :
          T.IsLargeDegree D.k D.a (p.clog D.m) (1 / (D.m ^ 2 * D.f)) := by
        have h_five : 5 ≤ p := P.five_le_of_chiK_ne_one Fact.out (by simp [h_exc.chiK_eq_neg_one])
        rw [← hT_p] at h_five hp_lt
        let : Fact T.p.Prime := ⟨T.prime⟩
        have h_upper : D.HasLogUpper T.frobExp (log D.logX₁) :=
          D.hasLogUpper_of_le (A := D.ceilLogLifts T.p) h_order
        have hN_upper : D.HasLogUpper N (11 * D.logX + (log D.logB / 5 + P.constantBound)) :=
          D.hasLogUpper_of_le hN
        have h_clog : D.ceilLogLifts T.p ≤ l₀ D.towerExp :=
          Nat.clog_le_of_le_two_pow T.prime.two_le
            ((Nat.le_self_pow (by norm_num) _).trans D.m_pow_le_two_pow_l₀)
        have h_large : T.IsLargeDegree D.k D.a (T.p.clog D.m) (1 / (D.m ^ 2 * D.f)) :=
          { block_pos := h_pos.trans_le h_order
            two_mul_block_le := (D.nat_le_of_hasLogBound : 2 * D.ceilLogLifts T.p ≤ D.k)
            proportion_pos := one_div_pos.2 (HasLogBound.pos D)
            proportion_le_one := D.le_of_hasLogBound
            degree_pow_le := Analysis.degree_pow_four_le_pow_pow
              D.le_of_hasLogBound (D.le_of_hasLogBound : D.logB * 5 ≤ D.m) (by omega) h_mN
            le_degree := Analysis.mul_log_pow_five_mul_pow_le_degree
              (HasLogBound.pos D) hp_lt h_order h_clog D.x₁_pow_le_sqrt_b D.le_of_hasLogBound }
        simpa only [hT_p] using h_large
      have h_order_bound : D.o₀ p ≤ D.ceilLogLifts p := h_exc.2.2.2
      obtain ⟨h_stable, i, hi, h_index⟩ :=
        Columns.markedOperatorColength_of_conjugateDisjointImage (m := D.m) (a := D.a) number h_rank
          D.liftColumnCounts D.aPlaces h_geometry
          (P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp))) (fun τ ↦ by simp [AdmissibleData.TowerRanks.aPlaces])
          h_exc.chiK_eq_neg_one h_exc.odd_o₀ h_order_bound h_exc.m_dvd_orderOf
          D.m_even (HasLogBound.pos D) (HasLogBound.pos D)
          (D.le_of_hasLogBound : ((D.ceilLogLifts p : ℝ) ^ 2 * D.m) ≤ D.k)
          h_row h_empty D.classAut_levelX_zero_eq_bot hl h_level h_size (D.collisionExponent p)
      have h_scale : D.aPlaces.scaledFiberCard (inducedPlace (p := p)) D.a l = D.heckeScalingExponent l := by
        simp only [Finset.scaledFiberCard_apply, heckeScalingExponent]
      rw [h_scale] at h_stable hi h_index
      exact ⟨h_stable, i, hi, h_index⟩
  have h_estimate : (D.m : ℝ) *
      (∑ l ∈ marks.attach, cost l * Module.finrank ℂ D.SourceForm) ≤
        D.exceptionalPrimeLoss p * Module.finrank ℂ D.SourceForm := by
    rw [marks.sum_attach (fun l ↦ cost l * Module.finrank ℂ D.SourceForm),
      ← sum_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    have h_exceptional : D.IsExceptional p := hm.2
    rw [D.exceptionalPrimeLoss_eq_diagram_neighbor_add_colength_of_inert
      h_exceptional.chiK_eq_neg_one (inferInstance : PadicPlace p)]
    have h_diagram := diagramComparisonLossSum_nonneg P.d p D.m
      (fun j ↦ D.n (j + 1)) D.liftColumnCounts
      (fun e ↦ Equiv.mulLeft (D.placeOfInt (-p ^ e))) ∅ (x₁ := D.x₁) (ε := D.x ^ 60)
      (pow_nonneg (HasLogBound.pos D : 0 < D.x).le _)
    exact le_add_of_nonneg_left (add_nonneg h_diagram (le_max_left 0 _))
  obtain ⟨cs, h_coords, h_colength⟩ := ProductFormula.exists_coordinateLattice_markedProduct_pow
    ι marks D.IntegralSourceForm ev.toLinearMap F ev.injective h_ev h_range D.RamifiedSourceForm.subtype
    operators (fun l ↦ cost l * Module.finrank ℂ D.SourceForm) D.m (D.collisionExponent p)
    h_marked_colength h_estimate
  refine ⟨cs, ?_, h_colength⟩
  simpa only [exceptionalSourceLatticeAt, exceptionalSourceModule, markedHeckeSourceModule_eq_listProduct] using! h_coords

end AdmissibleData

end
