module

public import New.LowerBound.ComparisonOperators.GluingData

/-!
# First-factor forms and their theta periods

The first-factor forms, their integrality and size, and the scalar relating their periods to the third exchange.
-/

@[expose] public section

noncomputable section

namespace New.Rows

open Finset Real ComplexConjugate Data WeilData Submodule Function.Embedding MeasureTheory

open LinearMap Fintype LevelPlaces DescentPair

variable {P : Parameters} {D : Data P} (j : D.LiftIndex)

variable (ϑ : D.Twist)

/-! ### The first factors -/

/-- The constant `c″ ≠ 0` that makes the vectors `c″ Υ_{ϑ,i} (h)` integral away from `Q`, and small
for `ϑ = 1`. Here `Υ_{ϑ,i}` is `leftSideSeries`, a theta kernel times a class sum of theta kernels
formed from the choice `i`. The constant depends neither on the twist nor on the choice. -/
def firstFactorScale : ℂ := leftSideSeriesScale j

lemma firstFactorScale_ne_zero : firstFactorScale j ≠ 0 :=
  leftSideSeriesScale_ne_zero j

/-- The first factor `φ″_{ϑ,i}`, the complex conjugate of `c″ Υ_{ϑ,i}`, where `Υ_{ϑ,i}`
(`leftSideSeries`) is a function on the finite points of `U(V″)` and `c″ = firstFactorScale j`. -/
def firstFactor (bases : D.ShortRowBases) (i : ChoiceIndex j) (h : Gf D.E (FirstFactorIndex j)) :
    WeylIndex (FirstFactorIndex j) (untwistedDescentPair j).colsPlus → ℂ :=
  star (firstFactorScale j • leftSideSeries (bases := bases) ϑ j i h)

/-- The theta series `Ξ_{ϑ,i} (g) = ⟨φ″_{ϑ,i}, θ″_{ϑ,Λ} (g, ·)⟩` on `U(W_j)`. It is the sum
(`kernelClassSum`) over the classes `h` of level `J_Λ` of the theta kernel `θ″_{ϑ,Λ}` of
`(W_j, V″)` at `(g, h)`, with datum given by the rows of `Λ` stacked over those of `ϖ • 1`
(`stackOverGenScalar`) and polynomial given by `φ″_{ϑ,i} (h)`. -/
def firstFactorPairing (bases : D.ShortRowBases) (i : ChoiceIndex j) (g : G D.E (D.signsW j)) : ℂ :=
  kernelClassSum (D.descentPair ϑ j) (firstFactorChar ϑ j) ((splittingV j ϑ).stackOverGenScalar i.1)
    (splittingV j ϑ).fixedEmb (fun h ↦ star (firstFactor (bases := bases) j ϑ i h)) g

/-- The series `Ξ_{ϑ,i}` is `c″` times the left side `thirdExchangeLeftSide` of the third exchange,
the class sum over `U(V″)` whose multiple by a number is the twist-free function `choiceFn`. -/
lemma firstFactorPairing_eq_mul_thirdExchangeLeftSide (bases : D.ShortRowBases) (i : ChoiceIndex j) (g : G D.E (D.signsW j)) :
    firstFactorPairing (bases := bases) j ϑ i g = firstFactorScale j * thirdExchangeLeftSide (bases := bases) ϑ j i g := by
  have h_rows : Matrix.fromCols 1 0 * (splittingV j ϑ).stackOverGenScalar i.1 = i.1 := by
    -- `erw`, since `stackOverGenScalar` is a `fromRows` only up to unfolding
    erw [Matrix.fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, add_zero]
  have h_star : (fun h : Gf D.E (FirstFactorIndex j) ↦ star (firstFactor (bases := bases) j ϑ i h)) =
      fun h ↦ firstFactorScale j • leftSideSeries (bases := bases) ϑ j i h := funext fun h ↦ star_star _
  rw [thirdExchangeLeftSide_eq_kernelClassSum (bases := bases) ϑ j h_rows, firstFactorPairing]
  -- rewrite by `h_star` with `congrArg`, as the motive of `rw` is not type correct
  exact (congrArg (kernelClassSum (D.descentPair ϑ j) (firstFactorChar ϑ j) _ _ · g) h_star).trans
    (kernelClassSum_smul (O := D.descentPair ϑ j) ..)

/-- Let `y` be a good form on the hermitian space `W_j = D.spaceW j`. The theta series
`firstFactorPairing j ϑ i` on `U(W_j)` of a twist `ϑ` and a choice `i` is a finite combination of
theta kernels, so its product with `y` is a rapidly decreasing automorphic function. -/
lemma mul_firstFactorPairing_mem_rapidAutomorphicForm (bases : D.ShortRowBases) (y : D.GoodForm (D.spaceW j)) (i : ChoiceIndex j) :
    (y : G D.E (D.signsW j) → ℂ) * firstFactorPairing (bases := bases) j ϑ i ∈ (D.spaceW j).RapidAutomorphicForm := by
  obtain ⟨hy, -⟩ := goodForm_mem_rapidOfLevel y dvd_rfl
  have h_tame (w : FinPlace D.E) (hw : w ∉ ((D.descentPair ϑ j).levelModulus 2).places) :
      (D.descentPair ϑ j).tamePart w = 1 :=
        (D.descentPair ϑ j).tame_eq_one w (places_levelModulus.ge.mt hw)
  -- the class sum is a finite sum of multiples of the products of `y` with a theta kernel
  simp only [firstFactorPairing, kernelClassSum, classSum, finsum_eq_sum_of_fintype, Pi.mul_def,
    Finset.mul_sum, mul_smul_comm, ← Finset.sum_fn]
  refine (D.spaceW j).RapidAutomorphicForm.toSubmodule.sum_mem fun h _ ↦ ?_
  rw [← Pi.smul_def]
  exact Submodule.smul_of_tower_mem _ _
    (mul_modKernel_mem_rapidAutomorphicForm inferInstance h_tame hy _ _ (1, h.out))

/-- The values of the first factor `φ″_{ϑ,i}` are integral away from the level of `ϑ`, and, if `Q`
is empty, their conjugates have squared norm at most `exp (f m b log² b)` (`IsIntegralAndSmall`). -/
lemma isIntegralAndSmall_firstFactor (bases : D.ShortRowBases)
    (h_bases : bases.IsShort) (i : ChoiceIndex j) (h : Gf D.E (FirstFactorIndex j)) :
    IsIntegralAndSmall ϑ j h (firstFactor (bases := bases) j ϑ i h) :=
  (leftSideSeriesScale_spec (bases := bases) (h_bases := h_bases) j).2 i ϑ h

/-- Arithmetic of the first factors: the value of `φ″_{ϑ,i}` at `h` is integral (`weylGauge` at
most `1`) at a place above a prime `p` that does not divide the norm of the level of `ϑ`. -/
lemma weylGauge_firstFactor_le_one (bases : D.ShortRowBases)
    (h_bases : bases.IsShort) (i : ChoiceIndex j) (h : Gf D.E (FirstFactorIndex j)) (p : ℕ)
    [Fact p.Prime] [PadicPlace p] (hp : p.Coprime ϑ.1.normQ) :
    weylGauge (untwistedDescentPair j).colsPlus 0 h (firstFactor (bases := bases) j ϑ i h) ≤ 1 :=
  (isIntegralAndSmall_firstFactor (bases := bases) (h_bases := h_bases) j ϑ i h).weylGauge_le_one p hp

/-- Arithmetic of the first factors: for the trivial twist, every conjugate
`σ ∘ firstFactor j 1 i h` of the values of `φ″_{1,i}` has squared norm (`weylNormSq`) at most
`exp (D.f * D.m * D.b * D.logB ^ 2)`. -/
lemma weylNormSq_firstFactor_le (bases : D.ShortRowBases)
    (h_bases : bases.IsShort) (i : ChoiceIndex j) (h : Gf D.E (FirstFactorIndex j))
    (σ : ℂ ≃+* ℂ) :
    weylNormSq (σ ∘ firstFactor (bases := bases) j 1 i h) ≤ exp (D.f * D.m * D.b * D.logB ^ 2) :=
  (isIntegralAndSmall_firstFactor (bases := bases) (h_bases := h_bases) j 1 i h).weylNormSq_le rfl σ

end New.Rows

end
