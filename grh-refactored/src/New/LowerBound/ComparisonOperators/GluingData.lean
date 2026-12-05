module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.WeylValueIntegrality
public import New.ThetaLift.SingleLifts.ChainGoodLifts
public import New.AutomorphicForm.FormSpaces.GoodFormMultiplicities
public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.GluedLatticeConstruction
public import New.LowerBound.ComparisonOperators.ProductsSpan
public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts.PeriodVanishing
public import New.AutomorphicForm.FormSpaces.GoodLevelDimension

/-!
# Form tuples and the divided splitting

The form tuples on the second factor, the split index space, and the lattices used by the gluing map.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open _root_.Exchange (CarrierIndex FlatIndex PadIndex FirstFactorIndex carrierSplittingEquiv carrierSplittingSecondRowsFirst
  carrierIndexToFlatFirstFactor)

noncomputable section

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

namespace SchurModule

/-- When the target entry before the cut is at most the centre weight,
it contributes no positive columns. -/
lemma positiveColumnCount_eq_zero_of_le_weight {previous next weight halfLength : ℤ}
    (h_entry : previous ≤ weight) (h_length : 0 ≤ halfLength) :
    (previous - (next ⊔ (halfLength + weight)) - 1).toNat = 0 := by
  rw [Int.toNat_eq_zero]
  have h_cut : halfLength + weight ≤ next ⊔ (halfLength + weight) := le_sup_right
  omega

end SchurModule

namespace Exchange

/-- The padding and definite indices of the first factor contribute at most
the original number of rows under the rank and chain-length inequalities. -/
lemma card_firstFactorIndex_le_twice_rowRank {R : Type} [Fintype R] {j m k : ℕ}
    (hj : j ≤ m) (h_rank : Fintype.card R + 1 = k + m) (h_length : 100 * m + 9 < k) :
    Fintype.card (FirstFactorIndex R m j) ≤ 2 * Fintype.card R := by
  rw [card_firstFactorIndex (R := R) hj]
  omega

/-- The first-factor rank is at most twice the terminal rank under the rank
and chain-length inequalities. -/
lemma card_firstFactorIndex_le {R : Type} [Fintype R] {j m k n : ℕ}
    (hj : j ≤ m) (h_rank : Fintype.card R + 1 = k + m)
    (h_length : 100 * m + 9 < k) (h_terminal : 6 * Fintype.card R ≤ n) :
    Fintype.card (FirstFactorIndex R m j) ≤ 2 * n :=
  (card_firstFactorIndex_le_twice_rowRank hj h_rank h_length).trans
    (Nat.mul_le_mul_left 2 (by omega))

/-- The rank of the sum of the row index and `Fin t` is at most the terminal rank
if `t` is five times the number of rows and the terminal rank is at least six times it. -/
lemma card_rowIndex_sum_fin_le {R : Type} [Fintype R] {t n : ℕ}
    (h_t : t = 5 * Fintype.card R) (h_terminal : 6 * Fintype.card R ≤ n) :
    Fintype.card (R ⊕ Fin t) ≤ n := by
  rw [Fintype.card_sum, Fintype.card_fin, h_t]
  omega

end Exchange

namespace ThetaLift.Rows

open AutomorphicForm.Rows New.Rows SchurModule.Rows UnitaryGroups.Rows Weil.Rows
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

end ThetaLift.Rows

namespace New.Rows
open AutomorphicForm.Rows MatrixAlgebra.Rows SchurModule.Rows ThetaLift.Rows UnitaryGroups.Rows Weil.Rows

open Finset Real ComplexConjugate Data WeilData Submodule Function.Embedding MeasureTheory

open LinearMap Fintype LevelPlaces DescentPair

variable {P : Parameters} {D : Data P} (j : D.LiftIndex)

/-! ### Tuples of forms on `V°`, the splitting and the lattices -/

/-- The hook number `hk` of the diagram `μ⁻`, which gives the weight of the forms on `V°`. -/
abbrev hookNumberMinus : ℤ :=
  hookNumber (untwistedDescentPair j).colsMinus (rankAt fun _ ↦ (Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r))

/-- `𝒜^⊕`: one copy of the forms on `V°` for each choice. The level `J (ϖ²)` is sufficiently small
(all stabilisers of classes are trivial), so a form is the table of its values at representatives
of the classes, and an inner product is a plain sum over the classes. -/
abbrev _root_.New.Data.FormTuple : Type := PiLp 2 fun _ : (Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2)) × (Exchange.SecondFactorClasses D.RowIndex D.m D.t D.r D.piM) ↦
  WeylValueSpace (Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r) (untwistedDescentPair j).colsMinus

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
    HasColumnsBelow n N (fun τ h ↦
      (targetParameterAt k (weight τ) halfGap (h - 1) -
        (targetParameterAt k (weight τ) halfGap h ⊔
          ((t : ℤ) / 2 - liftWeightAt (weight τ) halfGap j)) - 1).toNat) := by
  refine hasColumnsBelow_of_eq_zero h_card fun τ h hh ↦ ?_
  have h_entry := targetParameterAt_add_liftWeightAt_le_neg_halfGap
    (weight := weight τ) (halfGap := halfGap) h_k
    (p := h - 1) (j := j) (by omega : positiveRankAt k j ≤ h - 1)
  exact positiveColumnCount_eq_zero_of_le_weight (by omega) (by positivity)

/-- At heights at least `r`, the target entries for the two ends of a
negative column coincide. A factor of rank at least `r` contains all the
negative columns and has zero determinant exponent in the branching. -/
lemma hasColumnsBelow_targetNegativeColumns
    {Φ n N : Type} [Fintype n] [Fintype N]
    (target : Φ → ℕ → ℤ) (cut : Φ → ℤ) {r : ℕ}
    (h_rank : r ≤ card N) (h_card : card N ≤ card n) :
    HasColumnsBelow n N (fun τ h ↦
      (target τ (r - h - 1) ⊓ cut τ - target τ (r - h) - 1).toNat) := by
  refine hasColumnsBelow_of_eq_zero h_card fun τ h hh ↦ ?_
  have h_index : r - h - 1 = r - h := by omega
  rw [h_index, Int.toNat_eq_zero]
  have h_cut : target τ (r - h) ⊓ cut τ ≤ target τ (r - h) := inf_le_left
  omega

variable (ϑ : (ClassField.Twist D.E (D.M * D.N)))

/-- The splitting `V_j = V″ ⊕ V°` of the basis, for the pair `descentPair ϑ j`. The indices of `W_j`
come first in `V″`. The divided directions lie in the definite summand, via an embedding of `(CarrierIndex D.m)`
in `(FirstFactorIndex D.RowIndex D.m j)`. The splitting and both embeddings in `(FirstFactorIndex D.RowIndex D.m j)` do not depend on
the twist. -/
def splittingV : DividedSplitting (FirstFactorIndex D.RowIndex D.m j) (Exchange.SecondFactorIndex D.RowIndex D.m D.t D.r) (CarrierIndex D.m)
  (D.descentPair ϑ j)
    Function.Embedding.inl where
  ε := carrierSplittingEquiv D.basisNumber D.m j (D.t - 9 * D.m - 1 - D.r) D.t (by
    simpa only [Fintype.card_sum, Fintype.card_fin, D.card_rowIndex] using
      (Exchange.card_padIndex_sum_flatIndex_sum_secondFactorIndex_eq (R := D.RowIndex)
        j.property.2 (by
          have h_k := (D.nat_lt_of_hasLogBound : 100 * D.m + 9 < D.k)
          have h_r := D.r_add_one
          rw [D.card_rowIndex, D.t_eq_five_mul_r]
          omega)))
  fixedEmb := inl.trans Function.Embedding.inl
  equiv_inl_fixedEmb _ := rfl
  dividedEmb := carrierIndexToFlatFirstFactor D.RowIndex D.m j
  hasColumnsBelow := by
    have h_first : card (FirstFactorIndex D.RowIndex D.m j) ≤ 2 * card D.RowIndex :=
      Exchange.card_firstFactorIndex_le_twice_rowRank (R := D.RowIndex) j.property.2
        (by simpa only [D.card_rowIndex] using D.r_add_one)
        (D.nat_lt_of_hasLogBound : 100 * D.m + 9 < D.k)
    have h_rank : positiveRankAt D.k j < card (FirstFactorIndex D.RowIndex D.m j) := by
      have h_stage := j.property.2
      rw [Exchange.card_firstFactorIndex h_stage, D.card_rowIndex, positiveRankAt]
      have h_row := D.r_add_one
      omega
    refine ⟨hasColumnsBelow_targetPositiveColumns D.weight D.k_pos h_rank
      (t := D.t) (halfGap := D.halfGap) (h_first.trans ?_), ?_⟩
    · rw [Fintype.card_sum (α := D.RowIndex), Fintype.card_fin, D.card_rowIndex, D.t_eq_five_mul_r]
      omega
    · refine hasColumnsBelow_targetNegativeColumns
        (fun τ ↦ targetParameterAt D.k (D.weight τ) D.halfGap)
        (fun τ ↦ -(D.liftWeight j τ : ℤ) - D.t / 2) (r := D.r) ?_ ?_
      · rw [Fintype.card_sum, D.card_rowIndex]
        exact Nat.le_add_right ..
      · simp only [Fintype.card_sum, Fintype.card_fin]
        omega

/-- The level `J_Λ` on `V″` of a matrix `Λ` modulo `ϖ²`. It is `rowFixingLevel` for the rows of `Λ`
and of `ϖ • 1`: its elements are `1` modulo `ϖ` and fix `Λ` modulo `ϖ²`, and modulo `ϖ² Q`, for `Q`
the product of the twist places, their columns off the indices of `W_j` are those of the identity
matrix. -/
abbrev gluingLevel
    (Λ : Matrix (CarrierIndex D.m) (FirstFactorIndex D.RowIndex D.m j)
      (D.descentPair ϑ j).chosenModulusSq.ResidueRing) :
    Subgroup (Gf D.E (FirstFactorIndex D.RowIndex D.m j)) :=
  rowFixingLevel (D.descentPair ϑ j).toLevelPlaces ((splittingV j ϑ).stackOverGenScalar Λ)
    (splittingV j ϑ).fixedEmb

/-- For each residue matrix used in gluing, the lattice at the chosen places for the trivial
twist. Its point is used at every twist. -/
abbrev GluingLattices :=
  Matrix (CarrierIndex D.m) (FirstFactorIndex D.RowIndex D.m j)
      (D.descentPair (1 : (ClassField.Twist D.E (D.M * D.N))) j).chosenModulusSq.ResidueRing →
    DividedLattice (D.descentPair (1 : (ClassField.Twist D.E (D.M * D.N))) j)

/-- Every residue matrix can be assigned an admissible gluing lattice. -/
lemma exists_gluingLattices :
    ∃ L : GluingLattices j, ∀ s, (splittingV j 1).IsGlued s (L s) := by
  classical
  let A := Matrix (CarrierIndex D.m) (FirstFactorIndex D.RowIndex D.m j)
    (D.descentPair (1 : (ClassField.Twist D.E (D.M * D.N))) j).chosenModulusSq.ResidueRing
  let ε' := carrierSplittingSecondRowsFirst D.basisNumber D.m j (D.t - 9 * D.m - 1 - D.r) D.t (by
    simpa only [Fintype.card_sum, Fintype.card_fin, D.card_rowIndex] using
      (Exchange.card_padIndex_sum_flatIndex_sum_secondFactorIndex_eq (R := D.RowIndex)
        j.property.2 (by
          have h_k := (D.nat_lt_of_hasLogBound : 100 * D.m + 9 < D.k)
          have h_r := D.r_add_one
          rw [D.card_rowIndex, D.t_eq_five_mul_r]
          omega)))
  have hε' (i : D.RowIndex) : ε' (.inr (.inl i)) = (D.descentPair (1 : (ClassField.Twist D.E (D.M * D.N))) j).incl i := rfl
  have h_glued (s : A) : ∃ L, (splittingV j 1).IsGlued s L :=
    (splittingV j 1).exists_isGlued_of_basisOrder s ε' hε'
  exact Classical.skolem.1 h_glued

-- Keeps definitional checks from unfolding the finite sums.
/-- The lattice at the twist `ϑ` with the same point as the supplied lattice for the residue
matrix `i.1` at the trivial twist. -/
def glueLattice (L : GluingLattices j) (i : (Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2))) :
    DividedLattice (D.descentPair ϑ j) :=
  { L i.1 with }

end New.Rows

end
