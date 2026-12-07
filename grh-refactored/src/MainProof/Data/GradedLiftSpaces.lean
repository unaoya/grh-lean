module

public import MainProof.Data.ChosenPlaces
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Idele
public import MainProof.Data.Parameters
public import MainProof.Data.LiftRanks
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenIdeles
public import NumberTheory.NumberFields.Adelic.Adeles.Modulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import MainProof.Data.Sizes.LevelPrimes
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedSpaces
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLiftSpaces
public import MainProof.Data.Defs
public import MainProof.Data.GridInterlacing
public import MainProof.Data.GridNodes
public import MainProof.Data.RowIndices
public import MainProof.Data.Sizes.LiftIndices
public import MainProof.Data.Sizes.Ranks

/-!
# Hermitian spaces for the lift and its target

The graded construction gives `spaceY j` and its finite change of basis. The signed spaces `spaceW j` use the target indices.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift

@[expose] public section

open Selmer

open Exchange

open Exchange

noncomputable section


/-! ## Standard data -/

namespace AdmissibleData

open Ideal Seesaw

variable {P : Parameters} (D : AdmissibleData P) (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (j : ℕ) {s : D.RowIndex → ℤˣ}
  (V : Space D.E D.RowIndex s) {w : FinPlace D.E}

/-- For index j, the finite idele (a/ā) raised to ⌈(m−j)/2⌉, exponent zero for j ≥ m, where a is
the idele `NumberFields.divideByStarGeneratorIdele`. -/
def latticeScale : unitary (𝔸f D.E) := divStar (NumberFields.divideByStarGeneratorIdele D.piM D.piM_ne_zero (fun _ h ↦ AdmissibleData.IsChosen.not_star (D := D) h) WeilData.α) ^ ((D.m - j + 1) / 2)

/-- For j < m, a bijection from the indices of X_j plus 2ϱ + 1 − j string indices to those of Y_j:
`MatrixAlgebra.Shape.besselIndexEquiv` for j = 0, an arbitrary one (the two sides have the same number of
elements) otherwise. -/
abbrev indexEquivY : ∀ j < D.m, D.X j ⊕ Fin (2 * D.ϱ + 1 - j) ≃ D.Y j :=
  stageIndexEquiv D.shape.besselIndexEquiv (fun j hj ↦ by
    simp
    grind [n_apply])

/-- The hermitian space `Y_j` is standard at and above `D.m`. Below `D.m` it has the
prescribed graded Gram matrix and a lattice basis adapted to the chosen places. -/
abbrev spaceY : Space D.E (D.Y j) (D.signsY j) :=
  spaceAtGradingCutoff (D.indexEquivY j) (finCongr (Fintype.card_fin (D.n j - 1)).symm)
    D.N_prime.pos (by intro hj; exact D.gridSigns_eq_one hj)
    (by
      intro hj
      exact (D.negCount_gridSigns false 0 j).trans (by grind))
    (NumberFields.divideByStarGeneratorIdele D.piM D.piM_ne_zero
      (fun _ h ↦ AdmissibleData.IsChosen.not_star (D := D) h) WeilData.α)
    (Seesaw.principalIdeleOfNormEq D.piN_mul_star) (D.latticeScale j)
    (Seesaw.isSplitSquarefree_principalIdeleOfNormEq
      D.N_modEq_one_conductor
      D.piN_mul_star).algebraMap_eq_mul_star
    (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)

private lemma exists_spaceY_latticeBasis_mul_integralChange (hj : j < D.m) :
    ∃ k : intGL (D.Y j) (Ô D.E),
        (∀ x : Σ i : Fin 2, D.ChosenPlace i,
          intGL.map (reduceAt (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime x)) k = 1) ∧
        (D.spaceY j).xFin.val = gradedLatticeBasis (D.indexEquivY j hj)
          (NumberFields.divideByStarGeneratorIdele D.piM D.piM_ne_zero
            (fun _ h ↦ AdmissibleData.IsChosen.not_star (D := D) h) WeilData.α)
          (Seesaw.principalIdeleOfNormEq D.piN_mul_star) (D.latticeScale j) *
            (k : GL (D.Y j) (𝔸f D.E)).val := by
  exact (spaceAtGradingCutoff_gram_and_lattice_basis (D.indexEquivY j) (finCongr (Fintype.card_fin (D.n j - 1)).symm)
    D.N_prime.pos (by intro hj; exact D.gridSigns_eq_one hj)
    (by
      intro hj
      exact (D.negCount_gridSigns false 0 j).trans (by grind))
    (NumberFields.divideByStarGeneratorIdele D.piM D.piM_ne_zero
      (fun _ h ↦ AdmissibleData.IsChosen.not_star (D := D) h) WeilData.α)
    (Seesaw.principalIdeleOfNormEq D.piN_mul_star) (D.latticeScale j)
    (Seesaw.isSplitSquarefree_principalIdeleOfNormEq
      D.N_modEq_one_conductor
      D.piN_mul_star).algebraMap_eq_mul_star
    (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) hj).2

/-- For `D.m ≤ j` the space `Y_j` is standard: all its signs are `1` and its point is `1`. -/
private lemma isStd_spaceY_of_le (hj : D.m ≤ j) : (D.spaceY j).IsStd := by
  simp only [spaceY, spaceAtGradingCutoff, ite_eq_left hj]
  exact isStd_signedSpace (D.gridSigns_eq_one hj)

/-- For `j < D.m` the Gram matrix of `Y_j` is `gradedGram`: the identity on `X_j` and antidiagonal
on a string of `2 ϱ + 1 - j` further vectors, with entries `1` except for `-N` at the middle vector
if there is one. -/
lemma spaceY_gram_eq (hj : j < D.m) :
    (D.spaceY j).J = gradedGram (D.indexEquivY j hj) (D.N : D.E) := by
  exact (spaceAtGradingCutoff_gram_and_lattice_basis (D.indexEquivY j) (finCongr (Fintype.card_fin (D.n j - 1)).symm)
    D.N_prime.pos (by intro hj; exact D.gridSigns_eq_one hj)
    (by
      intro hj
      exact (D.negCount_gridSigns false 0 j).trans (by grind))
    (NumberFields.divideByStarGeneratorIdele D.piM D.piM_ne_zero
      (fun _ h ↦ AdmissibleData.IsChosen.not_star (D := D) h) WeilData.α)
    (Seesaw.principalIdeleOfNormEq D.piN_mul_star) (D.latticeScale j)
    (Seesaw.isSplitSquarefree_principalIdeleOfNormEq
      D.N_modEq_one_conductor
      D.piN_mul_star).algebraMap_eq_mul_star
    (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) hj).1

/-- The explicit graded lattice basis is invertible. -/
private lemma isUnit_gradedLatticeBasis (hj : j < D.m) :
    IsUnit (gradedLatticeBasis (D.indexEquivY j hj) (NumberFields.divideByStarGeneratorIdele D.piM D.piM_ne_zero (fun _ h ↦ AdmissibleData.IsChosen.not_star (D := D) h) WeilData.α) (Seesaw.principalIdeleOfNormEq D.piN_mul_star) (D.latticeScale j)) := by
  obtain ⟨k, -, hk⟩ := D.exists_spaceY_latticeBasis_mul_integralChange j hj
  apply isUnit_of_mul_isUnit_left (y := k.val.val)
  rw [← hk]
  exact Units.isUnit _

/-- The graded lattice basis at a stage `j < D.m`, as an invertible finite adelic matrix. -/
noncomputable def gradedLatticeBasisGL (hj : j < D.m) : GL (D.Y j) (𝔸f D.E) :=
  Matrix.GeneralLinearGroup.mk''
    (gradedLatticeBasis (D.indexEquivY j hj) (NumberFields.divideByStarGeneratorIdele D.piM D.piM_ne_zero (fun _ h ↦ AdmissibleData.IsChosen.not_star (D := D) h) WeilData.α) (Seesaw.principalIdeleOfNormEq D.piN_mul_star) (D.latticeScale j))
    (by exact (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gradedLatticeBasis D j hj))

/-- The change of finite basis is `L⁻¹ * (D.spaceY j).xFin`, where `L` is the graded lattice basis
at stage `j < D.m`. -/
noncomputable def spaceYFiniteChange (hj : j < D.m) : GL (D.Y j) (𝔸f D.E) :=
  (D.gradedLatticeBasisGL j hj)⁻¹ * (D.spaceY j).xFin

/-- The finite basis `(D.spaceY j).xFin` is the graded lattice basis times the computed change. -/
lemma spaceY_xFin_eq (hj : j < D.m) :
    (D.spaceY j).xFin.val =
      gradedLatticeBasis (D.indexEquivY j hj) (NumberFields.divideByStarGeneratorIdele D.piM D.piM_ne_zero (fun _ h ↦ AdmissibleData.IsChosen.not_star (D := D) h) WeilData.α) (Seesaw.principalIdeleOfNormEq D.piN_mul_star) (D.latticeScale j) *
        (D.spaceYFiniteChange j hj).val := by
  exact congrArg Units.val
    (mul_inv_cancel_left (D.gradedLatticeBasisGL j hj) (D.spaceY j).xFin).symm

/-- The change `L⁻¹ * (D.spaceY j).xFin` is integral. -/
lemma spaceYFiniteChange_mem (hj : j < D.m) :
    D.spaceYFiniteChange j hj ∈ intGL (D.Y j) (Ô D.E) := by
  obtain ⟨k, h_red, h_basis⟩ := D.exists_spaceY_latticeBasis_mul_integralChange j hj
  exact (inv_mul_mem_intGL_and_reduce_eq_one_of_eq_mul
    (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
    (L := D.gradedLatticeBasisGL j hj) (x := (D.spaceY j).xFin) k h_red h_basis).1

/-- At each chosen place `x`, reduction of the integral change of basis gives `1`. -/
lemma spaceYFiniteChange_reduce_eq_one (hj : j < D.m) (x : Σ i : Fin 2, D.ChosenPlace i) :
    intGL.map (reduceAt ((FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) x)) ⟨_, D.spaceYFiniteChange_mem j hj⟩ = 1 := by
  obtain ⟨k, h_red, h_basis⟩ := D.exists_spaceY_latticeBasis_mul_integralChange j hj
  exact (inv_mul_mem_intGL_and_reduce_eq_one_of_eq_mul
    (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
    (L := D.gradedLatticeBasisGL j hj) (x := (D.spaceY j).xFin) k h_red h_basis).2 (D.spaceYFiniteChange_mem j hj) x

/-- At each chosen place `x`, reduction of the integral change of basis gives `1`. -/
lemma spaceYFiniteChange_spec (hj : j < D.m) (x : Σ i : Fin 2, D.ChosenPlace i) :
    intGL.map (reduceAt ((FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) x)) ⟨_, D.spaceYFiniteChange_mem j hj⟩ = 1 :=
  D.spaceYFiniteChange_reduce_eq_one j hj x

/-- The last space Y_m is standard: all its signs are +1 and its point is 1. -/
instance isStd_spaceY_last : (D.spaceY D.m).IsStd := by
  exact isStd_spaceY_of_le D D.m le_rfl

/-- For index j, the diagonal hermitian space W_j of rank r over E whose diagonal entries are the
signs `D.signsW j`. -/
abbrev spaceW : Space D.E D.RowIndex (D.signsW j) := signedSpace D.E (D.signsW j)

end AdmissibleData

end
