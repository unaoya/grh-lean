module

public import New.NumberTheory.Levels.LevelN.Idele
public import New.YoungDiagram.Grids.Parameters
public import New.YoungDiagram.Indices.LiftRanks
public import New.NumberTheory.Levels.LevelM.ChosenIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedSpaces

/-!
# Hermitian spaces for the lift and its target

The graded construction gives `spaceY j` and its finite change of basis. The signed spaces `spaceW j` use the target indices.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

noncomputable section

namespace New.Data

open Ideal Seesaw

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar) (j : ℕ) {s : D.RowIndex → ℤˣ}
  (V : Space D.E D.RowIndex s) {w : FinPlace D.E}

/-- For index j, the finite idele (a/ā) raised to ⌈(m−j)/2⌉, exponent zero for j ≥ m, where a is
the idele `New.Data.ideleA`. -/
def latticeScale : unitary (𝔸f D.E) := divStar D.ideleA ^ ((D.m - j + 1) / 2)

/-- For j < m, a bijection from the indices of X_j plus 2ϱ + 1 − j string indices to those of Y_j:
`MatrixAlgebra.Shape.besselIndexEquiv` for j = 0, an arbitrary one (the two sides have the same number of
elements) otherwise. -/
def indexEquivY : ∀ j < D.m, D.X j ⊕ Fin (2 * D.ϱ + 1 - j) ≃ D.Y j
  | 0, _ => D.shape.besselIndexEquiv
  | _ + 1, _ =>
    Fintype.equivOfCardEq <| by
      simp
      grind [n]

/-- There is a hermitian space with the signs of `Y_j` that is standard for `D.m ≤ j` and that, for
`j < D.m`, has the Gram matrix `gradedGram` (identity on `X_j`, antidiagonal on the string) and, up
to an integral change of basis that is trivial at the chosen places, the lattice basis
`gradedLatticeBasis`. The lattice basis of `V` is the finite part `V.xFin` of its point. -/
lemma exists_space_isStd_of_le_and_gram_eq_of_lt :
    ∃ V : Space D.E (D.Y j) (D.signsY j),
      -- (a) for `D.m ≤ j` the space is standard
      (D.m ≤ j → V.IsStd) ∧
      ∀ hj : j < D.m,
        -- (b) for `j < D.m` its Gram matrix is `gradedGram`
        V.J = gradedGram (D.indexEquivY j hj) (D.N : D.E) ∧
        -- (c) and its lattice basis is `gradedLatticeBasis` times an integral `k` that reduces
        -- to `1` at the chosen places
        ∃ k : intGL (D.Y j) (Ô D.E),
          (∀ x : Σ i : Fin 2, D.ChosenPlace i, intGL.map (reduceAt (D.chosenPlace x)) k = 1) ∧
          V.xFin.val =
            gradedLatticeBasis (D.indexEquivY j hj) D.ideleA D.piNIdele (D.latticeScale j) *
              (k : GL (D.Y j) (𝔸f D.E)).val := by
  by_cases! hj : D.m ≤ j
  · -- For `D.m ≤ j` all signs are `1` and the standard space does it.
    exact ⟨signedSpace D.E (D.signsY j), fun _ ↦ isStd_signedSpace (D.gridSigns_eq_one hj),
      fun h_lt ↦ absurd hj h_lt.not_ge⟩
  let orderX := finCongr (Fintype.card_fin (D.n j - 1)).symm
  have h_card : Exchange.negCount (D.signsY j) = (2 * D.ϱ + 1 - j + 1) / 2 :=
    (D.negCount_gridSigns false 0 j).trans (by grind)
  obtain ⟨V, h_gram, h_basis⟩ :=
    AutomorphicForm.exists_space_gradedGram_and_latticeBasis (D.indexEquivY j hj) orderX
      D.N_prime.pos h_card D.ideleA D.piNIdele (D.latticeScale j)
      D.isSplitSquarefree_piNIdele.algebraMap_eq_mul_star D.chosenPlace
  exact ⟨V, fun h_le ↦ absurd h_le hj.not_ge, fun _ ↦ ⟨h_gram, h_basis⟩⟩

/-- The hermitian space `Y_j` with its lattice `𝖬_j`, chosen as in
`exists_space_isStd_of_le_and_gram_eq_of_lt`. Its properties are `isStd_spaceY_of_le`,
`spaceY_gram_eq` and `spaceYFiniteChange_spec`. -/
def spaceY : Space D.E (D.Y j) (D.signsY j) :=
  if D.m ≤ j then signedSpace D.E (D.signsY j)
  else (D.exists_space_isStd_of_le_and_gram_eq_of_lt j).choose

/-- For `D.m ≤ j` the space `Y_j` is standard: all its signs are `1` and its point is `1`. -/
lemma isStd_spaceY_of_le (hj : D.m ≤ j) : (D.spaceY j).IsStd := by
  rw [spaceY, ite_eq_left hj]
  exact isStd_signedSpace (D.gridSigns_eq_one hj)

/-- For `j < D.m` the Gram matrix of `Y_j` is `gradedGram`: the identity on `X_j` and antidiagonal
on a string of `2 ϱ + 1 - j` further vectors, with entries `1` except for `-N` at the middle vector
if there is one. -/
lemma spaceY_gram_eq (hj : j < D.m) :
    (D.spaceY j).J = gradedGram (D.indexEquivY j hj) (D.N : D.E) := by
  rw [spaceY, ite_eq_right hj.not_ge]
  exact ((D.exists_space_isStd_of_le_and_gram_eq_of_lt j).choose_spec.right hj).left

/-- The explicit graded lattice basis is invertible. -/
lemma isUnit_gradedLatticeBasis (hj : j < D.m) :
    IsUnit (gradedLatticeBasis (D.indexEquivY j hj) D.ideleA D.piNIdele (D.latticeScale j)) := by
  have h := ((D.exists_space_isStd_of_le_and_gram_eq_of_lt j).choose_spec.right hj).right
  obtain ⟨k, -, hk⟩ := h
  apply isUnit_of_mul_isUnit_left (y := k.val.val)
  rw [← hk]
  exact Units.isUnit _

/-- The graded lattice basis at a stage `j < D.m`, as an invertible finite adelic matrix. -/
noncomputable def gradedLatticeBasisGL (hj : j < D.m) : GL (D.Y j) (𝔸f D.E) :=
  Matrix.GeneralLinearGroup.mk''
    (gradedLatticeBasis (D.indexEquivY j hj) D.ideleA D.piNIdele (D.latticeScale j))
    ((Matrix.isUnit_iff_isUnit_det _).mp (D.isUnit_gradedLatticeBasis j hj))

/-- The change of finite basis is `L⁻¹ * (D.spaceY j).xFin`, where `L` is the graded lattice basis
at stage `j < D.m`. -/
noncomputable def spaceYFiniteChange (hj : j < D.m) : GL (D.Y j) (𝔸f D.E) :=
  (D.gradedLatticeBasisGL j hj)⁻¹ * (D.spaceY j).xFin

/-- The finite basis `(D.spaceY j).xFin` is the graded lattice basis times the computed change. -/
lemma spaceY_xFin_eq (hj : j < D.m) :
    (D.spaceY j).xFin.val =
      gradedLatticeBasis (D.indexEquivY j hj) D.ideleA D.piNIdele (D.latticeScale j) *
        (D.spaceYFiniteChange j hj).val := by
  exact congrArg Units.val
    (mul_inv_cancel_left (D.gradedLatticeBasisGL j hj) (D.spaceY j).xFin).symm

private lemma spaceYFiniteChange_eq_of_xFin_eq (hj : j < D.m) {k : GL (D.Y j) (𝔸f D.E)}
    (hk : (D.spaceY j).xFin.val =
      gradedLatticeBasis (D.indexEquivY j hj) D.ideleA D.piNIdele (D.latticeScale j) * k.val) :
    D.spaceYFiniteChange j hj = k := by
  have heq : (D.spaceY j).xFin = D.gradedLatticeBasisGL j hj * k := Units.ext hk
  rw [spaceYFiniteChange, heq, inv_mul_cancel_left]

private lemma spaceYFiniteChange_mem_and_reduce_eq_one (hj : j < D.m) :
    (D.spaceYFiniteChange j hj ∈ intGL (D.Y j) (Ô D.E)) ∧
      ∀ (hk : D.spaceYFiniteChange j hj ∈ intGL (D.Y j) (Ô D.E)) (x : Σ i : Fin 2, D.ChosenPlace i),
        intGL.map (reduceAt (D.chosenPlace x)) ⟨_, hk⟩ = 1 := by
  have h : ∃ k : intGL (D.Y j) (Ô D.E),
      (∀ x : Σ i : Fin 2, D.ChosenPlace i, intGL.map (reduceAt (D.chosenPlace x)) k = 1) ∧
      (D.spaceY j).xFin.val =
        gradedLatticeBasis (D.indexEquivY j hj) D.ideleA D.piNIdele (D.latticeScale j) * k.val.val := by
    rw [spaceY, ite_eq_right hj.not_ge]
    exact ((D.exists_space_isStd_of_le_and_gram_eq_of_lt j).choose_spec.right hj).right
  obtain ⟨k, h_red, h_basis⟩ := h
  have heq := D.spaceYFiniteChange_eq_of_xFin_eq j hj h_basis
  refine ⟨heq.symm ▸ k.property, fun hk x ↦ ?_⟩
  exact (congrArg (intGL.map (reduceAt (D.chosenPlace x))) (Subtype.ext heq)).trans (h_red x)

/-- The change `L⁻¹ * (D.spaceY j).xFin` is integral. -/
lemma spaceYFiniteChange_mem (hj : j < D.m) :
    D.spaceYFiniteChange j hj ∈ intGL (D.Y j) (Ô D.E) :=
  (D.spaceYFiniteChange_mem_and_reduce_eq_one j hj).1

/-- At each chosen place `x`, reduction of the integral change of basis gives `1`. -/
lemma spaceYFiniteChange_spec (hj : j < D.m) (x : Σ i : Fin 2, D.ChosenPlace i) :
    intGL.map (reduceAt (D.chosenPlace x)) ⟨_, D.spaceYFiniteChange_mem j hj⟩ = 1 :=
  (D.spaceYFiniteChange_mem_and_reduce_eq_one j hj).2 _ x

/-- The last space Y_m is standard: all its signs are +1 and its point is 1. -/
instance isStd_spaceY_last : (D.spaceY D.m).IsStd := D.isStd_spaceY_of_le D.m le_rfl

/-- For index j, the diagonal hermitian space W_j of rank r over E whose diagonal entries are the
signs `D.signsW j`. -/
abbrev spaceW : Space D.E D.RowIndex (D.signsW j) := signedSpace D.E (D.signsW j)

end New.Data

namespace New.Data

section RowKernel

variable {P : Parameters} (D : Data P) (j : ℕ) (v : D.Φ)

instance : (D.spaceW D.m).IsStd :=
  -- `D.posRank D.m = D.r`, so that every index has the sign `+1`
  isStd_signedSpace (funext fun i ↦ by simp [signsW, ← r_add_one])

variable {s : D.RowIndex → ℤˣ}

end RowKernel

end New.Data

end

@[expose] public section

noncomputable section

namespace New.Data

open TensorProduct Seesaw Prod Space Ideal Weil Matrix Grading Finset Modulus TensorChain
open scoped NumberField

variable {P : Parameters} (D : Data P)

/-- The norm-one adele `D.latticeScale j = (a / ā) ^ ⌈(m - j) / 2⌉`, where `a = D.ideleA` and
`m = 2 ϱ + 2` is the length of the chain, gains one factor `a / ā` from `j = 2 i + 2` to `j = 2 i`
when `i ≤ ϱ`. -/
lemma latticeScale_two_mul {i : ℕ} (hi : i ≤ D.ϱ) :
    D.latticeScale (2 * i) = divStar D.ideleA * D.latticeScale (2 * i + 2) := by
  have h_m : D.m = 2 * D.ϱ + 2 := D.m_eq_two_mul_varrho_add_two
  have h_exp : (D.m - 2 * i + 1) / 2 = (D.m - (2 * i + 2) + 1) / 2 + 1 := by lia
  rw [latticeScale, latticeScale, h_exp, pow_succ']

end New.Data

end
