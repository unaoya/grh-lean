module

public import New.NumberTheory.Levels.LevelN.Idele
public import New.AutomorphicForm.Spaces.GradedLiftSpaces
public import AutomorphicTheory.AutomorphicForm.Spaces.StandardLines

/-!
# Grading of the spaces in the lift tower

The space `Y_k` has definite part `X_k` and a string indexed by the remaining basis vectors.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

open WeilData NeZero
variable {P : Parameters} {D : Data P}

/-- The grading of `Y_k` as `X_k` plus a string of length `2 ϱ + 1 - k`, indexed by
`D.indexEquivY k`. As `D.m = 2 ϱ + 2`, the hypothesis says `k < D.m` and the length is
`D.m - 1 - k`. The constant of the generic character, `-(j * (D.M * P.deltaE D.towerExp))⁻¹` with
`j` the purely imaginary element of `Weil.WeilData`, does not depend on `k`. -/
def gradingY (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1 := by omega) :
    Grading (D.spaceY k) D.N (D.X k) (2 * D.ϱ + 1 - k) where
  indexEquiv := D.indexEquivY k (by grind)
  gram_eq := D.spaceY_gram_eq k (by grind)
  N_ne_zero_and_star_eq := by simp [ne]
  -- `genericConst` is nonzero as `P.deltaE D.towerExp` generates the different, and fixed by
  -- conjugation as `j` and `P.deltaE D.towerExp` are both purely imaginary
  genericConst := ⟨-(j * (D.M * P.deltaE D.towerExp) : D.E)⁻¹, by
               simp [ne, ne_zero_of_differentIdeal_eq_span P.differentIdeal_eq_span_deltaE,
                 ← coe_star_ringOfIntegers, P.star_deltaE, j_ne_zero]⟩

end New.Data

@[expose] public section

noncomputable section

namespace New.Data

open Rows Ideal WeilData Valued Parameters Gf stdLevel
open scoped NumberField

variable {P : Parameters} (D : Data P)

open scoped Pointwise

/-- Let `D` be admissible data, with field `E = P.E D.towerExp`, level `M = D.M = p₀ p₁` and
`D.m = 2 ϱ + 2` lifts (`ϱ = D.ϱ`), and let `k ≤ 2 ϱ + 1`, that is `k < D.m`. The grading
`D.gradingY k` presents the hermitian space `Y_k = D.spaceY k` over `E` as an orthonormal part plus
a string of `2 ϱ + 1 - k` vectors with antidiagonal Gram matrix, and carries the constant
`genericConst = -(j M δ_E)⁻¹` of `E`. At each finite place `w` of `E`, with `v` the valuation of
the completion at `w`, this constant has the valuation of `a ā`.
Here `j` and `α` are the purely imaginary element and the finite idele of the Weil data of `E`,
`δ_E = P.deltaE D.towerExp` generates the different of `E`, and
`a = D.ideleA = α / star D.chosenIdele`. -/
lemma v_gradingY_genericConst_eq_ideleA_mul_star {k : ℕ} {hk : k ≤ 2 * D.ϱ + 1} (w : FinPlace D.E) :
    v (((D.gradingY k hk).genericConst.val : 𝔸f D.E) w) =
      v ((D.ideleA.val * star D.ideleA.val) w) := by
  let j : D.E := WeilData.j
  let α : (𝔸f D.E)ˣ := WeilData.α
  -- The order of `j α ᾱ` is minus the order of the different, which `δ_E` generates, so
  -- `j α ᾱ δ_E` is a unit at `w`. As `α ᾱ` has the valuation of `a ā M`, so is `j M δ_E a ā`.
  have h_deltaE : w.valuation D.E (P.deltaE D.towerExp) =
      .exp (-multiplicity w.asIdeal (differentIdeal ℤ (𝓞 D.E))) := by
    rw [w.valuation_of_algebraMap, differentIdeal_eq_span_deltaE,
      w.intValuation_eq_exp_neg_multiplicity
        (ne_zero_of_differentIdeal_eq_span differentIdeal_eq_span_deltaE)]
  have h_unit : v ((algebraMap D.E (𝔸f D.E) j * α.val * star α.val : 𝔸f D.E) w) *
      w.valuation D.E (P.deltaE D.towerExp) = 1 := by
    refine (congrArg₂ HMul.hMul (v_weilData_j_mul_alpha_mul_star w) h_deltaE).trans ?_
    rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  have h_genericConst : v (((D.gradingY k hk).genericConst.val : 𝔸f D.E) w) =
      (w.valuation D.E j * (w.valuation D.E (D.M : D.E) * w.valuation D.E
        (P.deltaE D.towerExp)))⁻¹ := by
    change v (algebraMap D.E (LocField w) (-(j * (D.M * P.deltaE D.towerExp) : D.E)⁻¹)) = _
    rw [v_algebraMap_eq_valuation, Valuation.map_neg, map_inv₀, map_mul, map_mul]
  refine h_genericConst.trans (inv_eq_of_mul_eq_one_right ?_)
  calc w.valuation D.E j * (w.valuation D.E (D.M : D.E) * w.valuation D.E (P.deltaE D.towerExp)) *
        v ((D.ideleA.val * star D.ideleA.val) w)
    _ = w.valuation D.E j * v ((α.val * star α.val : 𝔸f D.E) w) *
        w.valuation D.E (P.deltaE D.towerExp) := by
        rw [D.v_alpha_mul_star_eq_ideleA_norm_mul_M]
        ac_rfl
    _ = 1 := by simpa [v_algebraMap_eq_valuation, mul_assoc] using h_unit

/-- Let `k ≤ 2 ϱ + 1`, where `ϱ = D.ϱ`. The grading `D.gradingY k` presents the hermitian space
`Y_k = D.spaceY k` over `E` as an orthonormal part, with last vector `y`, plus a string of
`s = 2 ϱ + 1 - k` vectors. Let `a = D.ideleA`, let `π = D.piNIdele` be the principal idele of the
integer `D.piN` of `E` with `π π̄ = D.N`, and let `u = D.latticeScale k = (a / ā) ^ ⌈(2 ϱ + 2 -
k) / 2⌉`. Then the finite adelic basis `xFin` of `Y_k` spans the same lattice over `Ô` as the
following basis `AutomorphicForm.gradedLatticeBasis`. For odd `s`, multiply the string vectors by `u` and
replace `y` by `y / π̄ + u z / (π π̄)`, with `z` the middle vector of the string. For even `s`,
multiply the first half of the string by `u / a` and the second half by `u ā`. All other vectors are
unchanged. -/
lemma spansLattice_gradingY (k : ℕ) (hk : k ≤ 2 * D.ϱ + 1) :
    (D.gradingY k hk).SpansLattice D.ideleA D.piNIdele (D.latticeScale k) := by
  have hk_lt : k < D.m := by grind
  -- By definition of `SpansLattice` and of the index equivalence of `D.gradingY k`:
  change ∃ g ∈ intGL (D.Y k) (Ô D.E), (D.spaceY k).xFin.val =
    gradedLatticeBasis (D.indexEquivY k hk_lt) D.ideleA D.piNIdele (D.latticeScale k) * g.val
  exact ⟨D.spaceYFiniteChange k hk_lt, D.spaceYFiniteChange_mem k hk_lt, D.spaceY_xFin_eq k hk_lt⟩

variable {D} in
/-- For consecutive gradings `D.gradingY k` and `D.gradingY (k + 1)`, the finite string map
`stringMapFin` between them sends `latticePlus 1` of `Y_k` (the projection `Λ_k⁺` of the standard
lattice to the span of the string) onto `D.ideleA • latticeMinus 1` of `Y_{k+1}`, that is onto
`𝔞 Λ_{k+1}⁻`, where the idele `D.ideleA` generates `𝔞`. -/
lemma map_stringMapFin_latticePlus_gradingY (k : ℕ) (hk : k + 1 ≤ 2 * D.ϱ + 1) :
    ((D.gradingY k).latticePlus 1).map
        (((D.gradingY k).stringMapFin (D.gradingY (k + 1) hk)).restrictScalars (Ô D.E)) =
      D.ideleA.val • (D.gradingY (k + 1) hk).latticeMinus 1 := by
  have h_spans (j : ℕ) (hj : j ≤ 2 * D.ϱ + 1) : (D.gradingY j hj).SpansLattice D.ideleA D.piNIdele
      (divStar D.ideleA ^ ((2 * D.ϱ + 1 - j + 2) / 2)) := by
    rw [show 2 * D.ϱ + 1 - j + 2 = D.m - j + 1 by have := D.m_eq_two_mul_varrho_add_two; omega]
    exact D.spansLattice_gradingY j hj
  exact (h_spans k _).map_stringMapFin_latticePlus (h_spans (k + 1) hk)
    D.isSplitSquarefree_piNIdele rfl D.v_gradingY_genericConst_eq_ideleA_mul_star

end New.Data

end

@[expose] public section

noncomputable section

namespace New.Data

open Seesaw WeilData NeZero

variable {P : Parameters} {D : Data P}

open Fintype

variable (D) in
/-- The numbering of the final basis. List the initial block in the order `D.basisNumber`,
followed by the `D.m` blocks of size `D.t`, each in its `Fin D.t` order. -/
def lastIndexEquiv : D.Y D.m ≃ D.InitIndex D.m :=
  let e : D.Y D.m ≃ Fin (D.r + D.m * D.t) :=
    ((BlockIndex.equivSum D.basisNumber D.m).trans
      ((Equiv.refl (Fin D.r)).sumCongr finProdFinEquiv)).trans finSumFinEquiv
  e.trans (finCongr (by
    have h_card : card (D.Y D.m) = card (D.InitIndex D.m) := by
      simp only [BlockIndex.card, card_sum, Fintype.card_fin, card_unique]
      grind [ϱ, n]
    simpa only [BlockIndex.card, D.card_rowIndex, Fintype.card_fin] using h_card))

variable (D) in
/-- The basis of the final space `D.spaceY D.m` has `D.n D.m - 1` elements. -/
lemma card_Y_m : card (D.Y D.m) = D.n D.m - 1 :=
  (card_congr D.lastIndexEquiv).trans (Fintype.card_fin _)

/-- For `M = D.m`, the grading of `Y_M` (whose Gram matrix is `1`) as `D.InitIndex M`, a set of
`n_M - 1` indices in grade 0, plus a string of length 0. -/
def lastGrading {M : ℕ} (e : D.m = M) : Grading (D.spaceY M) D.N (D.InitIndex M) 0 :=
  e ▸ { indexEquiv := (Equiv.sumEmpty (D.InitIndex D.m) (Fin 0)).trans D.lastIndexEquiv.symm
        gram_eq := D.isStd_spaceY_last.std_induction
          (funext₂ (by simp [gradedGram, Matrix.one_apply]))
        N_ne_zero_and_star_eq := by simp [ne]
        genericConst := ⟨1, by simp⟩ }

/-- The image in `U(Y_j)` of a finite point of `U(X_j)` lies in the finite Bessel subgroup. -/
lemma inclXFin_gradingY_mem_besselFin {j : ℕ} (hj : j ≤ 2 * D.ϱ + 1) (b : Gf D.E (D.X j)) :
    (D.gradingY j hj).inclXFin b ∈ (D.gradingY j hj).besselFin :=
  (D.gradingY j hj).snd_mem_besselFin ((D.gradingY j hj).inclX_mem_besselGroup (1, b))

end New.Data

end
