module

public import MainProof.Data.ChosenPlaces
public import MainProof.Data.LiftTowerGrading
public import MainProof.Data.Defs
public import MainProof.Data.GradedLiftSpaces
public import MainProof.Data.GridNodes
public import MainProof.Data.RowIndices
public import MainProof.Data.Sizes.LevelPrimes
public import MainProof.Data.Sizes.LiftIndices
public import MainProof.Data.Sizes.Ranks

/-!
## Relation to the literature

Source: undetermined.

# Graded lattices for the seesaw identity

The lattice spanned by each graded basis and the string map between
consecutive stages give the lattice relations used to unfold the Bessel period.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift

@[expose] public section

open Selmer


noncomputable section

namespace AdmissibleData

open Rows Ideal WeilData Valued Parameters Gf stdLevel
open scoped NumberField

variable {P : Parameters} (D : AdmissibleData P)

open scoped Pointwise

/-! ## Standard data -/

/-- Let `D` be admissible data, with field `E = P.E D.towerExp`, level `M = D.M = p₀ p₁` and
`D.m = 2 ϱ + 2` lifts (`ϱ = D.ϱ`), and let `k ≤ 2 ϱ + 1`, that is `k < D.m`. The grading
`D.gradingY k` presents the hermitian space `Y_k = D.spaceY k` over `E` as an orthonormal part plus
a string of `2 ϱ + 1 - k` vectors with antidiagonal Gram matrix, and carries the constant
`genericConst = -(j M δ_E)⁻¹` of `E`. At each finite place `w` of `E`, with `v` the valuation of
the completion at `w`, this constant has the valuation of `a ā`.
Here `j` and `α` are the purely imaginary element and the finite idele of the Weil data of `E`,
`δ_E = P.deltaE D.towerExp` generates the different of `E`, and
`a = NumberFields.divideByStarGeneratorIdele = α / star NumberFields.generatorIdele`. -/
private lemma v_gradingY_genericConst_eq_ideleA_mul_star {k : ℕ} {hk : k ≤ 2 * D.ϱ + 1} (w : FinPlace D.E) :
    v (((D.gradingY k hk).genericConst.val : 𝔸f D.E) w) =
      v (((NumberFields.divideByStarGeneratorIdele D.piM D.piM_ne_zero (fun _ h ↦ AdmissibleData.IsChosen.not_star (D := D) h) WeilData.α).val * star (NumberFields.divideByStarGeneratorIdele D.piM D.piM_ne_zero (fun _ h ↦ AdmissibleData.IsChosen.not_star (D := D) h) WeilData.α).val) w) := by
  have h_apart (u : FinPlace D.E) (hu : D.piM ∈ u.asIdeal) : D.piM ∉ (star u).asIdeal :=
    CyclotomicTower.Parameters.not_mem_star_of_mem (p := D.levelPrime) D.levelPrime_modEq_one
      (NumberFields.mul_star_eq_prime_mul_coprime D.piM_mul_star D.levelPrime_prime
        D.levelPrime_injective) hu
  exact NumberFields.valuation_neg_inv_j_mul_norm_mul_different_eq_divideByStarGeneratorIdele
    D.piM (P.deltaE D.towerExp) D.piM_ne_zero h_apart
    D.piM_mul_star P.differentIdeal_eq_span_deltaE w

/-- Let `k ≤ 2 ϱ + 1`, where `ϱ = D.ϱ`. The grading `D.gradingY k` presents the hermitian space
`Y_k = D.spaceY k` over `E` as an orthonormal part, with last vector `y`, plus a string of
`s = 2 ϱ + 1 - k` vectors. Let `a = NumberFields.divideByStarGeneratorIdele`, let `π = (Seesaw.principalIdeleOfNormEq D.piN_mul_star)` be the principal idele of the
integer `D.piN` of `E` with `π π̄ = D.N`, and let `u = D.latticeScale k = (a / ā) ^ ⌈(2 ϱ + 2 -
k) / 2⌉`. Then the finite adelic basis `xFin` of `Y_k` spans the same lattice over `Ô` as the
following basis `AutomorphicForm.gradedLatticeBasis`. For odd `s`, multiply the string vectors by `u` and
replace `y` by `y / π̄ + u z / (π π̄)`, with `z` the middle vector of the string. For even `s`,
multiply the first half of the string by `u / a` and the second half by `u ā`. All other vectors are
unchanged. -/
lemma spansLattice_gradingY (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1) :
    (D.gradingY k hk).SpansLattice (NumberFields.divideByStarGeneratorIdele D.piM D.piM_ne_zero (fun _ h ↦ AdmissibleData.IsChosen.not_star (D := D) h) WeilData.α) (Seesaw.principalIdeleOfNormEq D.piN_mul_star) (D.latticeScale k) := by
  have hk_lt : k < D.m := by grind
  let g : intGL (D.Y k) (Ô D.E) :=
    ⟨D.spaceYFiniteChange k hk_lt, D.spaceYFiniteChange_mem k hk_lt⟩
  exact (D.gradingY k hk).spansLattice_of_intGL_mul _ _ _ g (D.spaceY_xFin_eq k hk_lt)

variable {D} in
/-- For consecutive gradings `D.gradingY k` and `D.gradingY (k + 1)`, the finite string map
`stringMapFin` between them sends `latticePlus 1` of `Y_k` (the projection `Λ_k⁺` of the standard
lattice to the span of the string) onto `NumberFields.divideByStarGeneratorIdele • latticeMinus 1` of `Y_{k+1}`, that is onto
`𝔞 Λ_{k+1}⁻`, where the idele `NumberFields.divideByStarGeneratorIdele` generates `𝔞`. -/
lemma map_stringMapFin_latticePlus_gradingY (k : ℕ) (hk : k + 1 ≤ 2 * D.ϱ + 1) :
    ((D.gradingY k).latticePlus 1).map
        (((D.gradingY k).stringMapFin (D.gradingY (k + 1) hk)).restrictScalars (Ô D.E)) =
      (NumberFields.divideByStarGeneratorIdele D.piM D.piM_ne_zero (fun _ h ↦ AdmissibleData.IsChosen.not_star (D := D) h) WeilData.α).val • (D.gradingY (k + 1) hk).latticeMinus 1 := by
  let a := NumberFields.divideByStarGeneratorIdele D.piM D.piM_ne_zero
    (fun _ h ↦ AdmissibleData.IsChosen.not_star (D := D) h) WeilData.α
  have h_spans (j : ℕ) (hj : j ≤ 2 * D.ϱ + 1) :
      (D.gradingY j hj).SpansLattice a (Seesaw.principalIdeleOfNormEq D.piN_mul_star)
        (divStar a ^ ((2 * D.ϱ + 1 - j + 2) / 2)) := by
    have h_exp : 2 * D.ϱ + 1 - j + 2 = D.m - j + 1 := by
      have := D.m_eq_two_mul_varrho_add_two
      omega
    rw [h_exp]
    exact D.spansLattice_gradingY j hj
  exact (h_spans k _).map_stringMapFin_latticePlus (h_spans (k + 1) hk)
    (Seesaw.isSplitSquarefree_principalIdeleOfNormEq D.N_modEq_one_conductor D.piN_mul_star) rfl D.v_gradingY_genericConst_eq_ideleA_mul_star

end AdmissibleData

namespace AdmissibleData

open Seesaw WeilData NeZero

variable {P : Parameters} {D : AdmissibleData P}

/-- The image in `U(Y_j)` of a finite point of `U(X_j)` lies in the finite Bessel subgroup. -/
lemma inclXFin_gradingY_mem_besselFin {j : ℕ} (hj : j ≤ 2 * D.ϱ + 1) (b : Gf D.E (D.X j)) :
    (D.gradingY j hj).inclXFin b ∈ (D.gradingY j hj).besselFin :=
  (D.gradingY j hj).snd_mem_besselFin ((D.gradingY j hj).inclX_mem_besselGroup (1, b))

end AdmissibleData

namespace AdmissibleData

open TensorProduct Seesaw Prod Space Ideal Weil Matrix Grading Finset Modulus TensorChain
open scoped NumberField

variable {P : Parameters} (D : AdmissibleData P)

/-- The norm-one adele `D.latticeScale j = (a / ā) ^ ⌈(m - j) / 2⌉`, where `a = NumberFields.divideByStarGeneratorIdele` and
`m = 2 ϱ + 2` is the length of the chain, gains one factor `a / ā` from `j = 2 i + 2` to `j = 2 i`
when `i ≤ ϱ`. -/
lemma latticeScale_two_mul {i : ℕ} (hi : i ≤ D.ϱ) :
    D.latticeScale (2 * i) = divStar (NumberFields.divideByStarGeneratorIdele D.piM D.piM_ne_zero (fun _ h ↦ AdmissibleData.IsChosen.not_star (D := D) h) WeilData.α) * D.latticeScale (2 * i + 2) := by
  have h_m : D.m = 2 * D.ϱ + 2 := D.m_eq_two_mul_varrho_add_two
  have h_exp : (D.m - 2 * i + 1) / 2 = (D.m - (2 * i + 2) + 1) / 2 + 1 := by lia
  rw [latticeScale, latticeScale, h_exp, pow_succ']

end AdmissibleData

end
