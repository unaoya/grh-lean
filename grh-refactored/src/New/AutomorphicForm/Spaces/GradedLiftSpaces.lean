module

public import New.NumberTheory.Levels.LevelN.Idele
public import New.YoungDiagram.Grids.Parameters
public import New.YoungDiagram.Indices.LiftRanks
public import New.NumberTheory.Levels.LevelM.ChosenIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices

/-!
# Hermitian spaces for the lift and its target

The graded construction gives `spaceY j` and its finite change of basis. The signed spaces `spaceW j` use the target indices.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Exchange

noncomputable section

/-- The bijection from κ plus a string of length 2ϱ + 1 to the basis indices
`MatrixAlgebra.Shape.BesselIndex`: κ goes to the x_i, and the string index a goes to e_a if a < ϱ, to z if
a = ϱ and to e*_{2ϱ−a} if a > ϱ (e and e* numbered from 0). -/
def MatrixAlgebra.Shape.besselIndexEquiv (𝔰 : Shape) : 𝔰.κ ⊕ Fin (2 * 𝔰.ϱ + 1) ≃ 𝔰.BesselIndex where
  toFun
    | .inl i => .inr (.inl (.inl i))
    | .inr a =>
      if h : a.val < 𝔰.ϱ then .inl ⟨a.val, h⟩
      else if h_eq : a.val = 𝔰.ϱ then .inr (.inl (.inr ()))
      else .inr (.inr ⟨2 * 𝔰.ϱ - a.val, by have := a.isLt; omega⟩)
  invFun
    | .inl i => .inr ⟨i.val, by have := i.isLt; omega⟩
    | .inr (.inl (.inl i)) => .inl i
    | .inr (.inl (.inr _)) => .inr ⟨𝔰.ϱ, by omega⟩
    | .inr (.inr i) => .inr ⟨2 * 𝔰.ϱ - i.val, by omega⟩
  left_inv
    | .inl _ => rfl
    | .inr a => by
      have ha := a.isLt
      dsimp only
      split_ifs with h_lt h_eq
      · rfl
      · simp [Fin.ext_iff, h_eq]
      · simp only [Sum.inr.injEq, Fin.ext_iff]
        omega
  right_inv
    | .inl i => by simp [i.isLt]
    | .inr (.inl (.inl _)) => rfl
    | .inr (.inl (.inr ())) => by simp
    | .inr (.inr i) => by
      have hi := i.isLt
      have h_lt : ¬ 2 * 𝔰.ϱ - i.val < 𝔰.ϱ := by omega
      have h_eq : 2 * 𝔰.ϱ - i.val ≠ 𝔰.ϱ := by omega
      simp only [dite_eq_right h_lt, dite_eq_right h_eq, Sum.inr.injEq, Fin.ext_iff]
      omega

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
  let J : Matrix (D.Y j) (D.Y j) D.E := gradedGram (D.indexEquivY j hj) (D.N : D.E)
  let L : Matrix (D.Y j) (D.Y j) (𝔸f D.E) :=
    gradedLatticeBasis (D.indexEquivY j hj) D.ideleA D.piNIdele (D.latticeScale j)
  -- The same ordered complex frame puts the Gram matrix into the prescribed signs at every
  -- infinite place, since the string parameter is a natural number.
  let orderX := finCongr (Fintype.card_fin (D.n j - 1)).symm
  have h_card : Exchange.negCount (D.signsY j) = (2 * D.ϱ + 1 - j + 1) / 2 :=
    (D.negCount_gridSigns false 0 j).trans (by grind)
  let A := gradedGramFrame (D.indexEquivY j hj) orderX D.N h_card
  have h_A (w : D.Φ) : A.conjTranspose * J.map (NumberFields.Φ w) * A = signMatrix (D.signsY j) :=
    (gradedGramFrame_spec (D.indexEquivY j hj) orderX (NumberFields.Φ w) D.N_prime.pos h_card).1
  have h_det (w : D.Φ) : A.det ≠ 0 :=
    (A.isUnit_iff_isUnit_det.mp
      (isUnit_of_mul_isUnit_right (.of_mul_eq_one _ (by rw [h_A w, signMatrix_mul_self])))).ne_zero
  let y (w : D.Φ) : GL (D.Y j) ℂ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero A (h_det w)
  have hy (w : D.Φ) : (y w).val.conjTranspose * J.map (NumberFields.Φ w) * (y w).val = signMatrix (D.signsY j) :=
    h_A w
  -- At the finite places, the lattice with basis `L` is unimodular, so has an orthonormal basis
  -- `L * l` with `l` integral.
  obtain ⟨l, hl, hl_orth⟩ : ∃ l ∈ intGL (D.Y j) (Ô D.E),
      l.val.conjTranspose * (L.conjTranspose * J.map (algebraMap D.E (𝔸f D.E)) * L) * l.val = 1 :=
    exists_orthonormal_Ô
      (isUnimodular_gradedLatticeBasis_gram _ D.isSplitSquarefree_piNIdele.algebraMap_eq_mul_star)
  have hL_unit : IsUnit L :=
    isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right (.of_mul_eq_one _ hl_orth))
  -- Correct `l` by an integral unitary `k` with the inverse reductions at the chosen places.
  obtain ⟨k, hk⟩ : ∃ k : stdLevel D.E (D.Y j),
      stdLevel.reduceFamily D.chosenPlace k = fun x ↦
        (intGL.map (reduceAt (D.chosenPlace x)) ⟨l, hl⟩)⁻¹ :=
    ⟨liftResidue _, reduceFamily_liftResidue _⟩
  let k' : intGL (D.Y j) (Ô D.E) := ⟨k.val.val, k.prop⟩
  let V : Space D.E (D.Y j) (D.signsY j) :=
    { J
      x := mkAdelicGL (y, hL_unit.unit * (l * k'.val))
      gram_point :=
        gram_mkAdelicGL hy (gram_mul_of_gram_eq rfl (gram_mul_of_gram_eq hl_orth k.val.prop)) }
  refine ⟨V, fun h_le ↦ absurd h_le hj.not_ge, fun _ ↦ ⟨rfl, ⟨l, hl⟩ * k', fun x ↦ ?_, by rfl⟩⟩
  have hk' : intGL.map (reduceAt (D.chosenPlace x)) k' =
      (intGL.map (reduceAt (D.chosenPlace x)) ⟨l, hl⟩)⁻¹ :=
    congrFun hk x
  rw [map_mul, hk', mul_inv_cancel]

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
