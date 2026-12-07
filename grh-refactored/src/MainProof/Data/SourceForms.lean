module

public import MainProof.Data.PrimeLosses
public import MainProof.Data.ChosenPlaces
public import MainProof.Data.IntegralSourceForms
public import MainProof.Data.RamificationProjection
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import AutomorphicTheory.AutomorphicForm.General.CentralTranslation
public import AutomorphicTheory.AutomorphicForm.General.CyclicAverages
public import AutomorphicTheory.AutomorphicForm.General.LocalScalingUnits
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import MainProof.Data.Sizes.LevelPrimes
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import MainProof.Data.Sizes.Field
public import MainProof.Data.Sizes.Scales
public import MainProof.Data.SourceFormSpace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamificationProjection
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamificationDimensions
public import Representations.SchurModule.YoungDiagram.Weights.SourceDiagramBoxes
public import AutomorphicTheory.AutomorphicForm.General.CentralDifferenceSpanning
public import AutomorphicTheory.AutomorphicForm.SourceForms.RamifiedShortSpanning
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import NumberTheory.ProductFormula.ProductFormula
public import AutomorphicTheory.AutomorphicForm.SourceForms.Integrality
public import MainProof.Data.ChosenLevel
public import MainProof.Data.Defs
public import MainProof.Data.LiftRanks
public import MainProof.Data.Sizes.LiftIndices
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.SourceLevel
public import MainProof.Data.WeightParameters

/-!
# Standard bounds for ramified source forms

This module supplies the bounds on the dimension, the short spanning threshold,
and the integrality condition used by the main proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Finset MatrixAlgebra Module
  NumberField NumberFields ProductFormula SchurModule Subgroup UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

open IsTopologicalGroup

/-- The product over `w ∈ s` of the operators `1 - z_w` on source forms, where
`z_w = D.scalingGenerator w` acts through `D.centralRep`. -/
def ramifyingOp {P : Parameters} (D : AdmissibleData P) (s : Finset D.piNPlaces) :
    Module.End ℂ D.SourceForm :=
  D.centralRep.asAlgebraHom (∏ w ∈ s, (1 - .of ℂ _ (D.scalingGenerator w)))

/-- For admissible data `D`, let `π = D.piN` be the integer of `E` with `π π̄ = N`, the prime `D.N`.
For each prime `w` dividing `π` the chosen scaling `z_w = D.scalingGenerator w` acts on source forms
by right translation by its scalar matrix. The ramified source forms, those whose translates by
`z_w ^ i`, `0 ≤ i < N - 1`, have sum `0` for each `w`, are the image of `D.ramifyingOp univ`, the
product of the operators `1 - z_w` over all `w` dividing `π`. -/
lemma ramifiedSourceForm_eq_range {P : Parameters} (D : AdmissibleData P) :
    D.RamifiedSourceForm = (D.ramifyingOp univ).range := by
  have h_mod := D.N_modEq_one_conductor
  exact AutomorphicForm.range_cyclicAverageComplementProduct_algFormCentralRep_divStar_locIdele_eq_range
    (I := D.InitIndex 0) (J := D.chosenLevel)
    (κ := D.liftColumnCounts)
    (e := D.lastEntry 0)
    (isSplitLevel_placesDividingLevelGenerator h_mod D.piN_mul_star)
    (fun _ hu ↦ Parameters.intValuation_eq_exp_neg_one_of_mul_star_eq_natCast h_mod D.piN_mul_star hu)
    D.N_prime.one_lt levelOf_le_stdLevel
    (fun w ↦ localUnitOfNatResidueNeZero w.val (D.scalingResidue w) (D.scalingResidue_spec w).2.1)
    (fun w ↦ D.scalarFin_scalingGenerator_mem_chosenLevel w)

/-- If a level `K` contains the scalar matrix of the chosen scaling `z_w = D.scalingGenerator w`,
then the index in `K` of its intersection with the level `D.levelX 0` is at least `N - 1`. -/
private lemma N_sub_one_le_relIndex_levelX {P : Parameters} (D : AdmissibleData P) (w : D.piNPlaces)
    {K : Subgroup (Gf D.E (D.X 0))} [hK : IsLevel K]
    (h_mem : scalarFin (D.X 0) (D.scalingGenerator w) ∈ K) :
    D.N - 1 ≤ (D.levelX 0).relIndex K := by
  have h_mod := D.N_modEq_one_conductor
  have h_split := isSplitLevel_placesDividingLevelGenerator h_mod D.piN_mul_star
  have h_order := (D.scalingResidue_spec w).2.2
  rw [Nat.card_units, card_ResField, h_split.q_eq w w.property] at h_order
  have h := AutomorphicForm.orderOf_residueUnit_le_relIndex_lastRowCongruenceLevel
    (I := D.InitIndex 0) (J := D.chosenLevel) (K := K) h_split
    (fun _ hu ↦ Parameters.intValuation_eq_exp_neg_one_of_mul_star_eq_natCast h_mod D.piN_mul_star hu)
    w levelOf_le_stdLevel
    (localUnitOfNatResidueNeZero w.val (D.scalingResidue w) (D.scalingResidue_spec w).2.1)
    (D.scalarFin_scalingGenerator_mem_chosenLevel w) h_mem
    (hK.isCompact.relIndex_ne_zero D.isLevel_levelX.isOpen)
  rw [orderOf_localUnitOfNatResidueNeZero, h_order] at h
  exact h

/-- The level generated by the source level and the scalar at the selected place. -/
def scalingLevel {P : Parameters} (D : AdmissibleData P) (w : D.piNPlaces) : Subgroup (Gf D.E (D.X 0)) :=
  D.levelX 0 ⊔ zpowers (scalarFin (D.X 0) (D.scalingGenerator w))

/-- Both the source level and the selected scalar are contained in the chosen level. -/
private lemma scalingLevel_le_chosenLevel {P : Parameters} (D : AdmissibleData P) (w : D.piNPlaces) :
    D.scalingLevel w ≤ D.chosenLevel :=
  sup_le inf_le_left (zpowers_le.2 (D.scalarFin_scalingGenerator_mem_chosenLevel w))

instance isLevel_scalingLevel {P : Parameters} (D : AdmissibleData P) (w : D.piNPlaces) :
    IsLevel (D.scalingLevel w) :=
  ⟨(D.scalingLevel_le_chosenLevel w).trans levelOf_le_stdLevel,
    isOpen_mono le_sup_left D.isLevel_levelX.isOpen⟩

/-- The relative index of the original source level in the level enlarged by the selected scalar. -/
def scalingRelIndex {P : Parameters} (D : AdmissibleData P) (w : D.piNPlaces) : ℕ :=
  (D.levelX 0).relIndex (D.scalingLevel w)

/-- The relative index is at least the order of the selected scalar modulo the source level. -/
private lemma N_sub_one_le_scalingRelIndex {P : Parameters} (D : AdmissibleData P) (w : D.piNPlaces) :
    D.N - 1 ≤ D.scalingRelIndex w :=
  D.N_sub_one_le_relIndex_levelX w (K := D.scalingLevel w) (zpowers_le.1 le_sup_right)

/-- Replacing the relative index by `N - 1` increases its reciprocal. -/
private lemma inv_scalingRelIndex_le_inv_N_sub_one {P : Parameters} (D : AdmissibleData P) (w : D.piNPlaces) :
    (D.scalingRelIndex w : ℝ)⁻¹ ≤ (D.N - 1 : ℝ)⁻¹ := by
  have hN : (0 : ℝ) < D.N - 1 := sub_pos.2 (Nat.one_lt_cast.2 D.N_prime.one_lt)
  have h_index : (D.N - 1 : ℝ) ≤ D.scalingRelIndex w :=
    (Nat.cast_pred D.N_prime.pos).symm.trans_le (Nat.cast_le.2 (D.N_sub_one_le_scalingRelIndex w))
  exact (inv_le_inv₀ (hN.trans_le h_index) hN).2 h_index

/-- The ramified source forms have dimension at least `1 - f / (N - 1)` times the dimension of all
source forms, where `f` is the number of infinite places of `E`. -/
lemma le_finrank_ramifiedSourceForm {P : Parameters} (D : AdmissibleData P) :
    (1 - D.f / (D.N - 1 : ℝ)) * finrank ℂ D.SourceForm ≤ finrank ℂ D.RamifiedSourceForm := by
  have h_card : D.piNPlaces.card = D.f :=
    card_placesDividingLevelGenerator D.N_modEq_one_conductor D.piN_mul_star
  have h_rank : Fintype.card (D.X 0) ≤ 2 * D.n D.m := by
    rw [card_X]
    exact (D.n_mono D.m.zero_le).trans (Nat.le_mul_of_pos_left _ two_pos)
  have h_index : (∑ w : D.piNPlaces, (D.scalingRelIndex w : ℝ)⁻¹) ≤ D.f / (D.N - 1 : ℝ) := by
    calc
      _ ≤ ∑ _w : D.piNPlaces, (D.N - 1 : ℝ)⁻¹ :=
        Finset.sum_le_sum fun w _ ↦ D.inv_scalingRelIndex_le_inv_N_sub_one w
      _ = _ := by simp [h_card, nsmul_eq_mul, div_eq_mul_inv]
  have h_dim : (1 - ∑ w : D.piNPlaces, (D.scalingRelIndex w : ℝ)⁻¹) * finrank ℂ D.SourceForm ≤
      finrank ℂ (D.ramifyingOp univ).range := by
    simpa only [SourceForm, ramifyingOp, centralRep, scalingRelIndex, scalingLevel] using!
      AutomorphicForm.mul_finrank_levelSpace_le_finrank_range_prod_centralDifferences
        (n := D.X 0) (ι := D.piNPlaces) (K := D.levelX 0) (κ := D.liftColumnCounts)
        (e := D.lastEntry 0) univ D.scalingGenerator D.classAut_levelX_zero_eq_bot
        (fun w _ ↦ D.isLevel_scalingLevel w)
        (fun w _ ↦ D.classAut_eq_bot_of_le_chosenLevel (D.scalingLevel_le_chosenLevel w) h_rank)
  rw [ramifiedSourceForm_eq_range]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left h_index 1) (Nat.cast_nonneg _)).trans h_dim

/-- The proportion `f / (N - 1)` is at most `b⁻⁸`, because `f ≤ b` and `b⁹ + 1 ≤ N`. -/
lemma f_div_N_sub_one_le {P : Parameters} (D : AdmissibleData P) : D.f / (D.N - 1 : ℝ) ≤ (D.b ^ 8)⁻¹ := by
  have hb : 0 < D.b := HasLogBound.pos D
  have hf : D.f ≤ D.b := D.le_of_hasLogBound
  have hN : D.b ^ 9 ≤ D.N - 1 := le_sub_iff_add_le.2 D.le_of_hasLogBound
  calc D.f / (D.N - 1 : ℝ) ≤ D.b / D.b ^ 9 := by gcongr
    _ = (D.b ^ 8)⁻¹ := by field

/-- The threshold for a short spanning family of ramified source forms. The factor `4 ^ D.f`
pays for the difference operators of the ramifying projection. -/
abbrev shortSpanningThreshold {P : Parameters} (D : AdmissibleData P) : ℝ :=
  ramifiedShortSpanningBound D.E (D.X 0) (D.q₁ * P.d) D.f (D.k * D.f + D.f * D.a)

lemma shortSpanningThreshold_pos {P : Parameters} (D : AdmissibleData P) :
    0 < D.shortSpanningThreshold := by
  exact AutomorphicForm.ramifiedShortSpanningBound_pos (E := D.E) (n := D.X 0)
    (Nat.mul_pos (NeZero.pos D.q₁) P.d_prime.pos)
    (by simpa only [D.card_X, D.n_apply_zero] using D.k_pos) D.f (D.k * D.f + D.f * D.a)

/-- The short-basis threshold is at most `exp D.errorUnit`. -/
lemma shortSpanningThreshold_le_exp_errorUnit {P : Parameters} (D : AdmissibleData P) :
    D.shortSpanningThreshold ≤ D.errorUnit.exp := by
  have h_bound : 4 ^ D.f * (6 * (D.q₁ * P.d) * (D.f * D.k) ^ 2 : ℝ) ^
      (6 * (D.k * D.f + D.f * D.a)) ≤ D.errorUnit.exp :=
    Real.le_exp_of_log_le D.le_of_hasLogBound
  simpa [shortSpanningThreshold, ramifiedShortSpanningBound] using h_bound

section

variable {P : Parameters} (D : AdmissibleData P)

/-- The ramified source forms that are integral at every `ι`, where `ι` runs over the pairs of a
prime `p` and a `p`-adic place of `ℂ` (`PrimePadicIso`). -/
abbrev integralRamified : Set D.RamifiedSourceForm :=
  AutomorphicForm.integralFormsAtEveryPlace D.SourceForm D.RamifiedSourceForm

end

section

variable {P : Parameters} (D : AdmissibleData P)

/-- Integrality at every place implies integrality at `ι`. -/
lemma integralRamified_subset_integralRamifiedAt (ι : PrimePadicIso) :
    letI := ι.place
    D.integralRamified ⊆ (D.IntegralSourceForm.comap (D.RamifiedSourceForm.subtype.restrictScalars ι.integers) : Set D.RamifiedSourceForm) :=
  AutomorphicForm.integralFormsAtEveryPlace_subset_at D.SourceForm D.RamifiedSourceForm ι

end

end AdmissibleData

end
