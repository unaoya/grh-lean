module

public import New.ThetaLift.SingleLifts.DescentPairOfData
public import New.LowerBound.ComparisonOperators.GluingData

/-!
# First-factor forms and their theta periods

The first-factor forms, their integrality and size, and the scalar relating their periods to the third exchange.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open _root_.Exchange (FirstFactorIndex)

open _root_.Exchange (firstFactorChar)

noncomputable section

namespace New.Rows
open AutomorphicForm.Rows MatrixAlgebra.Rows SchurModule.Rows ThetaLift.Rows UnitaryGroups.Rows Weil.Rows

open Finset Real ComplexConjugate Data WeilData Submodule Function.Embedding MeasureTheory

open LinearMap Fintype LevelPlaces DescentPair

/-- If `F` is rapidly decreasing and automorphic, so is its product with the
class sum of the first-factor theta kernels. -/
lemma mul_kernelClassSum_mem_rapidAutomorphicForm
    {E r n N a : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [Fintype N] [DecidableEq N]
    (O : DescentPair E r n) (b : AutChar E) {e : NumberField.InfinitePlace E → ℤ}
    (hb : b.HasWeight e O.tamePart) (M : Matrix a N O.chosenModulusSq.ResidueRing)
    (z : r ↪ N) (φ : Gf E N → WeylIndex N O.colsPlus → ℂ)
    {F : G E O.signs → ℂ} (hF : F ∈ O.W.RapidAutomorphicForm) :
    F * kernelClassSum O b M z φ ∈ O.W.RapidAutomorphicForm := by
  have h_tame (w : FinPlace E) (hw : w ∉ (O.levelModulus 2).places) :
      O.tamePart w = 1 := O.tame_eq_one w (places_levelModulus.ge.mt hw)
  simp only [kernelClassSum, classSum, finsum_eq_sum_of_fintype, Pi.mul_def,
    Finset.mul_sum, mul_smul_comm, ← Finset.sum_fn]
  refine O.W.RapidAutomorphicForm.toSubmodule.sum_mem fun h _ ↦ ?_
  rw [← Pi.smul_def]
  exact Submodule.smul_of_tower_mem _ _
    (mul_modKernel_mem_rapidAutomorphicForm hb h_tame hF _ _ (1, h.out))

variable {P : Parameters} {D : Data P} (j : D.LiftIndex)

variable (ϑ : (ClassField.Twist D.E (D.M * D.N)))


/-! ### The first factors -/

/-- The first factor `φ″_{ϑ,i}`, the complex conjugate of `c″ Υ_{ϑ,i}`, where `Υ_{ϑ,i}`
(`leftSideSeries`) is a function on the finite points of `U(V″)` and `c″ = leftSideSeriesScale j`. -/
def firstFactor (bases : (Exchange.ShortRowBases D.m D.piM)) (i : (Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2))) (h : Gf D.E (FirstFactorIndex D.RowIndex D.m j)) :
    WeylIndex (FirstFactorIndex D.RowIndex D.m j) (untwistedDescentPair j).colsPlus → ℂ :=
  star (leftSideSeriesScale j • (Exchange.leftSideSeries (n := D.RowIndex) D.m j
       (D.twistModulus ϑ 2) (D.untwistedModulus 2)
       (New.Rows.reduceToChosenModulusSq (S := D.levelPlaces ϑ))
       (Exchange.firstFactorChar (D.liftChar ϑ j) D.t D.k j)
       (ClassField.AutChar.twistedPower D.chiM j ϑ.toTameChar) (Exchange.ChoiceIndex.matrix i)
       (Exchange.RowChoice.classRep (Exchange.ChoiceIndex.rowChoice i))
       (Exchange.stackedDetProdCoords (untwistedDescentPair j).colsPlus
         (Exchange.positiveColumnEquiv D.basisNumber D.m j (D.posRank j)
           (Exchange.rowRank_add_stage_eq_posRank_add_chainLength D.r D.k D.m j D.r_add_one D.k_pos))
         (Exchange.constantRows D.m j (D.posRank j) (untwistedDescentPair j).colsPlus
           (Exchange.RowChoice.rows (Exchange.ChoiceIndex.rowChoice i)) (UnitaryGroups.Space.classBasisRows bases (Prod.fst (Exchange.ChoiceIndex.rowChoice i)))))) h)

/-- The theta series `Ξ_{ϑ,i} (g) = ⟨φ″_{ϑ,i}, θ″_{ϑ,Λ} (g, ·)⟩` on `U(W_j)`. It is the sum
(`kernelClassSum`) over the classes `h` of level `J_Λ` of the theta kernel `θ″_{ϑ,Λ}` of
`(W_j, V″)` at `(g, h)`, with datum given by the rows of `Λ` stacked over those of `ϖ • 1`
(`stackOverGenScalar`) and polynomial given by `φ″_{ϑ,i} (h)`. -/
def firstFactorPairing (bases : (Exchange.ShortRowBases D.m D.piM)) (i : (Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2))) (g : G D.E (D.signsW j)) : ℂ :=
  kernelClassSum (D.descentPair ϑ j) (firstFactorChar (D.liftChar ϑ j) D.t D.k j) ((splittingV j ϑ).stackOverGenScalar i.1)
    (splittingV j ϑ).fixedEmb (fun h ↦ star (firstFactor (bases := bases) j ϑ i h)) g

/-- The series `Ξ_{ϑ,i}` is `c″` times the left side `thirdExchangeLeftSide` of the third exchange,
the class sum over `U(V″)` whose multiple by a number is the twist-free function `traceDatumCarrierPeriod`. -/
lemma firstFactorPairing_eq_mul_thirdExchangeLeftSide (bases : (Exchange.ShortRowBases D.m D.piM)) (i : (Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2))) (g : G D.E (D.signsW j)) :
    firstFactorPairing (bases := bases) j ϑ i g = leftSideSeriesScale j * thirdExchangeLeftSide (bases := bases) ϑ j i g := by
  have h_rows : Matrix.fromCols 1 0 * (splittingV j ϑ).stackOverGenScalar i.1 = i.1 := by
    -- `erw`, since `stackOverGenScalar` is a `fromRows` only up to unfolding
    erw [Matrix.fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, add_zero]
  have h_star : (fun h : Gf D.E (FirstFactorIndex D.RowIndex D.m j) ↦ star (firstFactor (bases := bases) j ϑ i h)) =
      fun h ↦ leftSideSeriesScale j • (Exchange.leftSideSeries (n := D.RowIndex) D.m j
           (D.twistModulus ϑ 2) (D.untwistedModulus 2)
           (New.Rows.reduceToChosenModulusSq (S := D.levelPlaces ϑ))
           (Exchange.firstFactorChar (D.liftChar ϑ j) D.t D.k j)
           (ClassField.AutChar.twistedPower D.chiM j ϑ.toTameChar) (Exchange.ChoiceIndex.matrix i)
           (Exchange.RowChoice.classRep (Exchange.ChoiceIndex.rowChoice i))
           (Exchange.stackedDetProdCoords (untwistedDescentPair j).colsPlus
             (Exchange.positiveColumnEquiv D.basisNumber D.m j (D.posRank j)
               (Exchange.rowRank_add_stage_eq_posRank_add_chainLength D.r D.k D.m j D.r_add_one D.k_pos))
             (Exchange.constantRows D.m j (D.posRank j) (untwistedDescentPair j).colsPlus
               (Exchange.RowChoice.rows (Exchange.ChoiceIndex.rowChoice i)) (UnitaryGroups.Space.classBasisRows bases (Prod.fst (Exchange.ChoiceIndex.rowChoice i)))))) h := funext fun h ↦ star_star _
  rw [thirdExchangeLeftSide_eq_kernelClassSum (bases := bases) ϑ j h_rows, firstFactorPairing]
  -- rewrite by `h_star` with `congrArg`, as the motive of `rw` is not type correct
  exact (congrArg (kernelClassSum (D.descentPair ϑ j) (firstFactorChar (D.liftChar ϑ j) D.t D.k j) _ _ · g) h_star).trans
    (kernelClassSum_smul (O := D.descentPair ϑ j) ..)

/-- Arithmetic of the first factors: the value of `φ″_{ϑ,i}` at `h` is integral (`weylGauge` at
most `1`) at a place above a prime `p` that does not divide the norm of the level of `ϑ`. -/
lemma weylGauge_firstFactor_le_one (bases : (Exchange.ShortRowBases D.m D.piM))
    (h_bases : UnitaryGroups.Space.IsShortBasisFamily (P.q₁ D.towerExp * P.d) bases) (i : (Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2))) (h : Gf D.E (FirstFactorIndex D.RowIndex D.m j)) (p : ℕ)
    [Fact p.Prime] [PadicPlace p] (hp : p.Coprime ϑ.1.normQ) :
    weylGauge (untwistedDescentPair j).colsPlus 0 h (firstFactor (bases := bases) j ϑ i h) ≤ 1 :=
  ((leftSideSeriesScale_spec (bases := bases) (h_bases := h_bases) j).2 i ϑ h).1 p hp

/-- Arithmetic of the first factors: for the trivial twist, every conjugate
`σ ∘ firstFactor j 1 i h` of the values of `φ″_{1,i}` has squared norm (`weylNormSq`) at most
`exp (D.f * D.m * D.b * D.logB ^ 2)`. -/
lemma weylNormSq_firstFactor_le (bases : (Exchange.ShortRowBases D.m D.piM))
    (h_bases : UnitaryGroups.Space.IsShortBasisFamily (P.q₁ D.towerExp * P.d) bases) (i : (Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2))) (h : Gf D.E (FirstFactorIndex D.RowIndex D.m j))
    (σ : ℂ ≃+* ℂ) :
    weylNormSq (σ ∘ firstFactor (bases := bases) j 1 i h) ≤ exp (D.f * D.m * D.b * D.logB ^ 2) :=
  ((leftSideSeriesScale_spec (bases := bases) (h_bases := h_bases) j).2
    i (1 : ClassField.Twist D.E (D.M * D.N)) h).2 rfl σ

end New.Rows

end
