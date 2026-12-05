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

/-- The unscaled vector `Υ_{ϑ,i}(h)` in the first-factor class series, obtained from the
determinant coordinates of the selected rows by `Exchange.leftSideSeries`. -/
def firstFactorSeries (bases : Exchange.ShortRowBases D.m D.piM)
    (i : Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2)) :
    Gf D.E (FirstFactorIndex D.RowIndex D.m j) →
      WeylIndex (FirstFactorIndex D.RowIndex D.m j) (untwistedDescentPair j).colsPlus → ℂ :=
  let cols := (untwistedDescentPair j).colsPlus
  let order := Exchange.positiveColumnEquiv D.basisNumber D.m j (D.posRank j)
    (Exchange.rowRank_add_stage_eq_posRank_add_chainLength D.r D.k D.m j D.r_add_one D.k_pos)
  let rows := Exchange.constantRows D.m j (D.posRank j) cols i.rowChoice.rows
    (UnitaryGroups.Space.classBasisRows bases i.rowChoice.1)
  Exchange.leftSideSeries (n := D.RowIndex) D.m j
    (D.twistModulus ϑ 2) (D.untwistedModulus 2)
    (New.Rows.reduceToChosenModulusSq (S := D.levelPlaces ϑ))
    (Exchange.firstFactorChar (D.liftChar ϑ j) D.t D.k j)
    (ClassField.AutChar.twistedPower D.chiM j ϑ.toTameChar) i.matrix i.rowChoice.classRep
    (Exchange.stackedDetProdCoords cols order rows)

/-- The first factor `φ″_{ϑ,i}`, the complex conjugate of `c″ Υ_{ϑ,i}`, where `Υ_{ϑ,i}`
(`leftSideSeries`) is a function on the finite points of `U(V″)` and `c″ = leftSideSeriesScale j`. -/
def firstFactor (bases : (Exchange.ShortRowBases D.m D.piM)) (i : (Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2))) (h : Gf D.E (FirstFactorIndex D.RowIndex D.m j)) :
    WeylIndex (FirstFactorIndex D.RowIndex D.m j) (untwistedDescentPair j).colsPlus → ℂ :=
  star (leftSideSeriesScale j • firstFactorSeries (bases := bases) j ϑ i h)

/-- The theta series `Ξ_{ϑ,i} (g) = ⟨φ″_{ϑ,i}, θ″_{ϑ,Λ} (g, ·)⟩` on `U(W_j)`. It is the sum
(`kernelClassSum`) over the classes `h` of level `J_Λ` of the theta kernel `θ″_{ϑ,Λ}` of
`(W_j, V″)` at `(g, h)`, with datum given by the rows of `Λ` stacked over those of `ϖ • 1`
(`stackOverGenScalar`) and polynomial given by `φ″_{ϑ,i} (h)`. -/
def firstFactorPairing (bases : (Exchange.ShortRowBases D.m D.piM)) (i : (Exchange.ChoiceIndex D.RowIndex D.m j D.reducedHalfGap D.piM (D.untwistedModulus 2))) (g : G D.E (D.signsW j)) : ℂ :=
  kernelClassSum (D.descentPair ϑ j) (firstFactorChar (D.liftChar ϑ j) D.t D.k j) ((splittingV j ϑ).stackOverGenScalar i.1)
    (splittingV j ϑ).fixedEmb (fun h ↦ star (firstFactor (bases := bases) j ϑ i h)) g

end New.Rows

end
