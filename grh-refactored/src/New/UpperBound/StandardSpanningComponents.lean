module

public import New.UpperBound.SpanningSignatures
public import New.UpperBound.Seesaw.SeesawIdentity
public import New.UpperBound.Size.CompositeLiftSize
public import New.AutomorphicForm.SourceForms.RamifiedShortSpanning

/-!
# Specializations at the standard theta tower

The seesaw normalization, conjugate bounds, row count, and short spanning statement
specialize to the existing upper-bound theorems for the admissible data.

## Relation to the literature

Source: undetermined.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.UpperBound

open Finset Matrix NumberField Real

/-- The usual tower supplies the two composites and the condition on the coefficient datum. -/
theorem seesawScale_standard_iff {P : Parameters} {D : Data P}
    (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (g : GInf D.E (D.signsY 0)) (scale : ℂˣ) :
    SeesawScale ((D.poincareAt g t).comp D.RamifiedSourceForm.subtype)
      (fun ϑ : D.TameChar ↦ Data.lowerChain ϑ)
      (fun ϑ Ψ φ ↦ Data.chainOfTensor ϑ (φ.val.val) (Data.gluedTensor Ψ))
      (Data.restrictToYOfEq (D := D) D.m_eq_two_mul_varrho_add_two)
      (fun ϑ Ψ ↦ Data.IsChainDatum ϑ Ψ D.seesawChainCoeffBound) scale ↔
      Data.IsSeesawScale t g scale := Iff.rfl

/-- A single scale exists for the standard tower with every tame character. -/
theorem exists_seesawScale_standard {P : Parameters} {D : Data P}
    (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (g : GInf D.E (D.signsY 0)) :
    ∃ scale : ℂˣ,
      SeesawScale ((D.poincareAt g t).comp D.RamifiedSourceForm.subtype)
        (fun ϑ : D.TameChar ↦ Data.lowerChain ϑ)
        (fun ϑ Ψ φ ↦ Data.chainOfTensor ϑ (φ.val.val) (Data.gluedTensor Ψ))
        (Data.restrictToYOfEq (D := D) D.m_eq_two_mul_varrho_add_two)
        (fun ϑ Ψ ↦ Data.IsChainDatum ϑ Ψ D.seesawChainCoeffBound) scale :=
  Data.seesaw_identity t g

/-- Specializing the levels and kernels to the standard tower recovers the chain estimate. -/
theorem chainConjugateNormBound_standard {P : Parameters} {D : Data P}
    {ϑ : D.TameChar} {Ψ : D.Translations →₀ ℂ}
    {Φ : D.Translations → ∀ j : ℕ, (D.homX j).finitePart}
    (hInv : IsJointlyInvariant (D.liftKernel ϑ) D.m Ψ.support
      (fun x : D.Translations ↦ Ψ x • LinearMap.id) Φ)
    {σ : ℂ ≃+* ℂ} {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j)
    (hGrowth : ∀ t ∈ Ψ.support, ∀ j < D.m, Φ t j ∈ (D.liftKernel ϑ j).conjGrowth σ (c j))
    {φ : D.SourceForm} {B : ℝ}
    (hB : ∀ g : Gf D.E (D.X 0), √(weylNormSq (σ ∘ (φ : D.FormX 0).val g)) ≤ B)
    (g : Gf D.E (D.X D.m)) :
    ChainConjugateNormBound σ (Fintype.card (∀ j : Fin D.m, StdClasses (D.levelX j)))
      D.m Ψ c B ((Data.chainCombination ϑ Ψ Φ D.m φ).val g) :=
  Data.sqrt_weylNormSq_chainCombination_le hInv hc hGrowth hB g

/-- The branching matrix bound is multiplied by the contribution of the level generator. -/
theorem branchingRestrictionBound_of_mul_star {E : Type} [Field E] [CMType E]
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {κ κ' : InfinitePlace E → ℕ → ℕ} (σ : ℂ →+* ℂ)
    (z : E) (N : ℕ) [NeZero N] (hz : z * star z = N)
    (β : InfinitePlace E → ℤ) (br : Matrix (WeylIndex n' κ') (WeylIndex n κ) ℤ)
    (L : ℝ) (hbr : ∀ ξ, weylNormSq (br.map (↑) *ᵥ ξ) ≤ exp L * weylNormSq ξ)
    (ξ : WeylIndex n κ → ℂ) :
    BranchingRestrictionBound σ N β L ξ
      ((∏ τ : InfinitePlace E, Φ τ (star z) ^ (-β τ)) • (br.map (↑) *ᵥ ξ)) :=
  weylNormSq_smul_mulVec_le_of_mul_star σ z N hz β br L hbr ξ

/-- The standard restriction uses the terminal finite-point embedding and branch exponent. -/
theorem branchingRestrictionBound_standard {P : Parameters} (D : Data P)
    (σ : ℂ →+* ℂ) (φ : D.FormX D.m) (h : Gf D.E (D.Y D.m)) :
    BranchingRestrictionBound σ D.N D.branchExponent D.branchingLogNormSqBound
      (φ.val (D.borderU h)) ((D.restrictToY φ).val h) :=
  D.weylNormSq_restrictToY_le σ φ h

/-- The abstract row count is the row of the lift diagram at the standard ranks and columns. -/
theorem diagramRowLength_standard {P : Parameters} (D : Data P) (j : ℕ) (τ : D.Φ) (i : ℕ) :
    (diagramRowLength (D.columnCount τ) (D.n (j + 1)) i : ℤ) = D.liftDiagram j τ i :=
  (D.liftDiagram_eq_sum_columnCount j τ i).symm

/-- The standard estimate supplies the main contribution and a separate allowance for extra boxes. -/
theorem rowJetSizeBound_standard {P : Parameters} (D : Data P) :
    RowJetSizeBound (D.M / P.bigOmega D.towerExp) D.columnCount D.n
      D.longRowMainLength D.shortRowMainLength D.k D.m D.rowSizeSlack := by
  have h_long : ∑ τ : D.Φ, D.jetSize (D.longRowMainLength τ) = #D.aPlaces * D.jetSize D.a := by
    simp [Data.longRowMainLength, Data.columnCount, apply_ite D.jetSize, D.jetSize_zero]
  change rowJetSizeSum _ _ _ _ ≤ D.m * ((∑ τ : D.Φ, D.jetSize (D.longRowMainLength τ)) +
    D.k * ∑ τ : D.Φ, D.jetSize (D.weight τ)) + D.rowSizeSlack
  rw [h_long]
  simpa only [rowJetSizeSum, jetRowSize, Data.rowSizeSum, Data.jetSize, diagramWeight_apply,
    rankAt, Data.card_X, diagramRowLength, Data.chainSize] using D.sum_rowSizeSum_le

/-- The standard ramified subspace is spanned for each bound covering the short-basis and
ramification costs. Its identification with the image of the ramifying product is
`Data.ramifiedSourceForm_eq_range`. -/
theorem shortFormsSpan_standard {P : Parameters} (D : Data P) (B : ℝ)
    (hB : D.shortSpanningThreshold ≤ B) :
    ShortFormsSpan (D.ramifyingOp univ).range B := by
  rw [← D.ramifiedSourceForm_eq_range]
  exact D.span_isShort_ramifiedSourceForm_eq_top B hB

end New.UpperBound
