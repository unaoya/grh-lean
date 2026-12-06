module

public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import AutomorphicTheory.AutomorphicForm.GLn.Dual
public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.ClassKernels
public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.GluedLattices
public import AutomorphicTheory.ThetaLift.SingleLifts.DescentPairOfData
public import AutomorphicTheory.Weil.YoungDiagram.Grids.GridCentres
public import KeyTheorems.ChainVolume.ComparisonGeometry.ComparisonData
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.WeylValueSpace
public import Representations.SchurModule.YoungDiagram.General.DeterminantProducts.StackedDeterminant

/-! # The divided splitting for carrier factors

The splitting keeps the original rows in the first factor and puts the carrier
in its definite block. The column bounds and the level stabilizer estimate
supply the data for gluing at the two factors.
-/

open AutomorphicForm ClassField ComplexConjugate DiscreteSeries MatrixAlgebra NumberFields SchurModule
open ThetaLift UnitaryGroups Weil

@[expose] public section

open ChainVolume

open ThetaLift

open Exchange

open Exchange

open ThetaLift.Rows Rows ThetaLift.Rows

open _root_.Exchange (CarrierIndex FirstFactorIndex carrierSplittingEquiv carrierIndexToFlatFirstFactor)

noncomputable section

namespace ThetaLift
namespace Rows
namespace DividedSplitting
open ThetaLift.Rows.DividedSplitting
end DividedSplitting
end Rows
end ThetaLift

namespace AutomorphicForm

open Fintype NumberField Subgroup

/-- `IsCommonResidueCardSubfamily w f q` means that `w ∘ f` selects
`Core.numInfPlaces E` distinct places from `w`, each of residue cardinality `q`. -/
structure IsCommonResidueCardSubfamily
    {E I J : Type} [Field E] [CMType E] [Fintype I]
    (w : J → FinPlace E) (f : I → J) (q : ℕ) : Prop where
  /-- The places in the subfamily are distinct. -/
  injective : (w ∘ f).Injective
  /-- The subfamily has as many places as there are infinite places of `E`. -/
  card_eq : card I = Core.numInfPlaces E
  /-- All residue fields in the subfamily have cardinality `q`. -/
  residueCard_eq : ∀ i, (w (f i)).q = q

/-- `classAut stdRatPoints K g = ⊥` when `K` reduces to the identity at the
places in a common-residue-cardinality subfamily and `(2 * card n) ^ 2 < q`. -/
lemma classAut_eq_bot_of_sq_lt_residueCard_on_subfamily
    {E n I J : Type} [Field E] [CMType E] [Nontrivial (NumberField.InfinitePlace E)]
    [Fintype n] [DecidableEq n] [Fintype I]
    {w : J → FinPlace E} {f : I → J} {q : ℕ}
    (h_family : IsCommonResidueCardSubfamily w f q) (h_size : (2 * card n) ^ 2 < q)
    {K : Subgroup (Gf E n)} (hK : K ≤ levelOf w ⊥) (g : Gf E n) :
    classAut stdRatPoints K g = ⊥ := by
  refine classAut_eq_bot_of_sq_lt_common_residueCard
    h_family.injective h_family.card_eq h_family.residueCard_eq h_size ?_ g
  intro k hk
  obtain ⟨hk_int, hk_red⟩ := mem_levelOf.1 (hK hk)
  exact mem_levelOf.2 ⟨hk_int, mem_bot.2 (funext fun i ↦ congrFun (mem_bot.1 hk_red) (f i))⟩

end AutomorphicForm

namespace Exchange

/-- If `9 * m + 1 ≤ card R`, the first factor has rank at most `2 * card R`. -/
lemma card_firstFactorIndex_le_twice_rowRank {R : Type} [Fintype R] {j m : ℕ}
    (hj : j ≤ m) (h_extra : 9 * m + 1 ≤ Fintype.card R) :
    Fintype.card (FirstFactorIndex R m j) ≤ 2 * Fintype.card R := by
  rw [card_firstFactorIndex (R := R) hj]
  omega

/-- The rank of the sum of the row index and `Fin t` is at most the terminal rank
if `t` is five times the number of rows and the terminal rank is at least six times it. -/
lemma card_rowIndex_sum_fin_le {R : Type} [Fintype R] {t n : ℕ}
    (h_t : t = 5 * Fintype.card R) (h_terminal : 6 * Fintype.card R ≤ n) :
    Fintype.card (R ⊕ Fin t) ≤ n := by
  rw [Fintype.card_sum, Fintype.card_fin, h_t]
  omega

end Exchange

namespace ThetaLift
namespace Rows
open ThetaLift.Rows
open ThetaLift.Rows Rows

open AutomorphicForm.Rows ThetaLift.Rows Rows SchurModule.Rows UnitaryGroups.Rows Weil.Rows
open DescentPair Submodule LinearMap

/-- Conjugating the theta kernel of the polynomial of the conjugated
coordinates gives the Weyl inner product with the kernel vector at the point. -/
lemma star_modKernelStdSpace_letterPoly_eq_inner_kernelVector
    {E r n m : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m]
    (O : DescentPair E r n) (b : AutChar E) (𝔪 : Modulus E)
    (Ψ : Matrix m r 𝔪.ResidueRing → ℂ) (g : G E O.signs) (x : Gf E m)
    (ζ : WeylValueSpace m O.colsMinus) :
    star (modKernelStdSpace O.W O.charW b 𝔪 Ψ
      (letterPoly O.signs O.numbering (-1) O.colsMinus (star ζ)) g x) =
      @inner ℂ (WeylValueSpace m O.colsMinus) _
        (star ∘ kernelVector O b 𝔪 Ψ O.colsMinus g x : WeylValueSpace m O.colsMinus) ζ := by
  simp [inner, letterPoly, toPoly, Fintype.linearCombination_apply, ← modKernelBilin_apply,
    Matrix.mulVec, dotProduct]
  rfl

end Rows
end ThetaLift

namespace ThetaLift
namespace Rows
open ThetaLift.Rows
open ThetaLift.Rows Rows
open AutomorphicForm.Rows MatrixAlgebra.Rows SchurModule.Rows ThetaLift.Rows UnitaryGroups.Rows Weil.Rows

open Finset Real ComplexConjugate WeilData Submodule Function.Embedding MeasureTheory

open LinearMap Fintype LevelPlaces DescentPair

open ThetaLift.Rows.DividedSplitting in
/-- Build `N ⊕ M ≃ R ⊕ Fin t` for the carrier factors, keeping the original rows in the
first factor and placing the carrier in its definite block. The column bounds specify the
diagrams on the two factors. -/
def _root_.ThetaLift.Rows.DividedSplitting.ofCarrierIndices {E R : Type} [Field E] [CMType E]
    [Fintype R] [DecidableEq R] {r m j t : ℕ} (O : DescentPair E R (R ⊕ Fin t))
    (rowNumber : R ≃ Fin r) (h_incl : ∀ i, O.incl i = Sum.inl i)
    (hj : j ≤ m) (h_size : r + 9 * m + 1 ≤ t)
    (h_columns : HasColumnsBelow (R ⊕ Fin t) (FirstFactorIndex R m j) O.colsPlus ∧
      HasColumnsBelow (R ⊕ Fin t) (Exchange.SecondFactorIndex R m t r) O.colsMinus) :
    DividedSplitting (FirstFactorIndex R m j) (Exchange.SecondFactorIndex R m t r) (CarrierIndex m)
      O Function.Embedding.inl where
  ε := carrierSplittingEquiv rowNumber m j (t - 9 * m - 1 - r) t (by omega)
  fixedEmb := inl.trans Function.Embedding.inl
  equiv_inl_fixedEmb i := (h_incl i).symm
  dividedEmb := carrierIndexToFlatFirstFactor R m j
  hasColumnsBelow := h_columns

/-- If `card N ≤ card n` and the diagram `κ` has no column of height at least `card N`, then
`HasColumnsBelow n N κ` holds. -/
lemma hasColumnsBelow_of_eq_zero {Φ n N : Type} [Fintype n] [Fintype N] {κ : Φ → ℕ → ℕ}
    (h_card : card N ≤ card n) (h_zero : ∀ (τ : Φ) (h : ℕ), card N ≤ h → κ τ h = 0) :
    HasColumnsBelow n N κ := by
  refine ⟨fun τ ↦ ⟨h_card, fun h h_mem ↦ h_zero τ h (mem_Ioo.1 h_mem).1.le⟩, funext fun τ ↦ ?_⟩
  simp [schurDetExp, h_zero τ (card N) le_rfl]

/-- The target parameter has no positive columns at or above the rank of
the first factor if that rank exceeds `positiveRankAt k j`. -/
lemma hasColumnsBelow_targetPositiveColumns
    {Φ n N : Type} [Fintype n] [Fintype N]
    (weight : Φ → ℕ) {k halfGap j t : ℕ} (h_k : 0 < k)
    (h_rank : positiveRankAt k j < card N) (h_card : card N ≤ card n) :
    HasColumnsBelow n N (fun τ ↦
      positiveColumnCounts (targetParameterAt k (weight τ) halfGap)
        ((t : ℤ) / 2 - liftWeightAt (weight τ) halfGap j)) := by
  refine hasColumnsBelow_of_eq_zero h_card fun τ h hh ↦ ?_
  have h_entry := targetParameterAt_add_liftWeightAt_le_neg_halfGap
    (weight := weight τ) (halfGap := halfGap) h_k
    (p := h - 1) (j := j) (by omega : positiveRankAt k j ≤ h - 1)
  apply positiveColumnCounts_eq_zero_of_pred_le_cut
  omega

/-- At heights at least `r`, the target entries for the two ends of a
negative column coincide. A factor of rank at least `r` contains all the
negative columns and has zero determinant exponent in the branching. -/
lemma hasColumnsBelow_targetNegativeColumns
    {Φ n N : Type} [Fintype n] [Fintype N]
    (target : Φ → ℕ → ℤ) (cut : Φ → ℤ) {r : ℕ}
    (h_rank : r ≤ card N) (h_card : card N ≤ card n) :
    HasColumnsBelow n N (fun τ ↦ negativeColumnCounts (target τ) (cut τ) r) := by
  refine hasColumnsBelow_of_eq_zero h_card fun τ h hh ↦ ?_
  have h_index : r - h - 1 = r - h := by omega
  rw [negativeColumnCounts_apply, h_index, Int.toNat_eq_zero]
  have h_cut : target τ (r - h) ⊓ cut τ ≤ target τ (r - h) := inf_le_left
  omega

end Rows
end ThetaLift

end
