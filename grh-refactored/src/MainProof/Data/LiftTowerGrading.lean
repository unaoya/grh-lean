module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Idele
public import MainProof.Data.GradedLiftSpaces
public import AutomorphicTheory.AutomorphicForm.Spaces.StandardLines
public import AutomorphicTheory.AutomorphicForm.Spaces.LiftTowerGrading
public import MainProof.Data.Sizes.LevelPrimes
public import MainProof.Data.Sizes.Ranks

/-!
# Grading of the spaces in the lift tower

The space `Y_k` has definite part `X_k` and a string indexed by the remaining basis vectors.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

open WeilData NeZero
variable {P : Parameters} {D : AdmissibleData P}

/-- The grading of `Y_k` as `X_k` plus a string of length `2 ϱ + 1 - k`, indexed by
`D.indexEquivY k`. As `D.m = 2 ϱ + 2`, the hypothesis says `k < D.m` and the length is
`D.m - 1 - k`. The constant of the generic character, `-(j * (D.M * P.deltaE D.towerExp))⁻¹` with
`j` the purely imaginary element of `Weil.WeilData`, does not depend on `k`. -/
def gradingY (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1 := by omega) :
    Grading (D.spaceY k) D.N (D.X k) (2 * D.ϱ + 1 - k) :=
  Grading.mk (D.indexEquivY k (by grind)) (D.spaceY_gram_eq k (by grind)) (by simp [ne])
    ⟨-(j * (D.M * P.deltaE D.towerExp) : D.E)⁻¹, by
      simp [ne, ne_zero_of_differentIdeal_eq_span P.differentIdeal_eq_span_deltaE,
        ← coe_star_ringOfIntegers, P.star_deltaE, j_ne_zero]⟩

end AdmissibleData

@[expose] public section

noncomputable section

namespace AdmissibleData

open Seesaw WeilData NeZero

variable {P : Parameters} {D : AdmissibleData P}

open Fintype

variable (D) in
/-- The numbering of the final basis. List the initial block in the order `D.basisNumber`,
followed by the `D.m` blocks of size `D.t`, each in its `Fin D.t` order. -/
abbrev lastIndexEquiv : D.Y D.m ≃ D.InitIndex D.m :=
  (BlockIndex.equivFin (t := D.t) D.basisNumber D.m).trans (finCongr (by
    have h_card : card (D.Y D.m) = card (D.InitIndex D.m) := by
      simp only [BlockIndex.card, card_sum, Fintype.card_fin, card_unique]
      grind [DiscreteSeries.rowHyperbolicRank, n_apply]
    simpa only [BlockIndex.card, D.card_rowIndex, Fintype.card_fin] using h_card))

variable (D) in
/-- The basis of the final space `D.spaceY D.m` has `D.n D.m - 1` elements. -/
lemma card_Y_m : card (D.Y D.m) = D.n D.m - 1 :=
  (card_congr D.lastIndexEquiv).trans (Fintype.card_fin _)

/-- For `M = D.m`, the grading of `Y_M` (whose Gram matrix is `1`) as `D.InitIndex M`, a set of
`n_M - 1` indices in grade 0, plus a string of length 0. -/
abbrev lastGrading {M : ℕ} (e : D.m = M) : Grading (D.spaceY M) D.N (D.InitIndex M) 0 :=
  e ▸ Grading.ofIsStd D.isStd_spaceY_last D.lastIndexEquiv.symm (by simp [ne])

end AdmissibleData

end
