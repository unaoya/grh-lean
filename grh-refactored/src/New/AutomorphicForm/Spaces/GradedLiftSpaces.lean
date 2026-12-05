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

namespace AutomorphicForm

open Seesaw

/-- A space can be chosen standard above the grading cutoff and with the
specified graded Gram matrix and lattice basis below it. -/
lemma exists_space_isStd_above_and_gradedGram_below
    {E ι X I : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    {j m s N : ℕ} {ε : ι → ℤˣ}
    (e : j < m → (X ⊕ Unit) ⊕ Fin s ≃ ι) (orderX : X ≃ Fin (Fintype.card X))
    (hN : 0 < N) (h_std : m ≤ j → ε = 1)
    (h_neg : j < m → Exchange.negCount ε = (s + 1) / 2)
    (a π : (𝔸f E)ˣ) (u : unitary (𝔸f E))
    (hπ : algebraMap E (𝔸f E) (N : E) = π * star (π : 𝔸f E))
    (w : I → FinPlace E) [Finite I] [IsConjApart w] :
    ∃ V : Space E ι ε, (m ≤ j → V.IsStd) ∧
      ∀ hj : j < m, V.J = gradedGram (e hj) (N : E) ∧
        ∃ k : intGL ι (Ô E),
          (∀ i, intGL.map (reduceAt (w i)) k = 1) ∧
          V.xFin.val = gradedLatticeBasis (e hj) a π u * (k : GL ι (𝔸f E)).val := by
  by_cases hj : m ≤ j
  · exact ⟨signedSpace E ε, fun h ↦ isStd_signedSpace (h_std h),
      fun h ↦ (h.not_ge hj).elim⟩
  · have hj' : j < m := Nat.lt_of_not_ge hj
    obtain ⟨V, h_gram, h_basis⟩ :=
      exists_space_gradedGram_and_latticeBasis (e hj') orderX hN (h_neg hj') a π u hπ w
    exact ⟨V, fun h ↦ (hj h).elim, fun _ ↦ ⟨h_gram, h_basis⟩⟩

/-- If the finite basis is a reference basis times an integral matrix reducing
to one at the chosen places, its change from the reference basis has the same properties. -/
lemma inv_mul_mem_intGL_and_reduce_eq_one_of_eq_mul
    {E n I : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    (w : I → FinPlace E) {L x : GL n (𝔸f E)} (k : intGL n (Ô E))
    (h_red : ∀ i : I, intGL.map (reduceAt (w i)) k = 1)
    (h_basis : x.val = L.val * k.val.val) :
    (L⁻¹ * x ∈ intGL n (Ô E)) ∧
      ∀ (hk : L⁻¹ * x ∈ intGL n (Ô E)) (i : I),
        intGL.map (reduceAt (w i)) ⟨_, hk⟩ = 1 := by
  have h_x : x = L * (k : GL n (𝔸f E)) := Units.ext h_basis
  have h_eq : L⁻¹ * x = (k : GL n (𝔸f E)) := by rw [h_x, inv_mul_cancel_left]
  refine ⟨h_eq.symm ▸ k.property, fun hk i ↦ ?_⟩
  exact (congrArg (intGL.map (reduceAt (w i))) (Subtype.ext h_eq)).trans (h_red i)

end AutomorphicForm

/-! ## Standard data -/

namespace New.Data

open Ideal Seesaw

variable {P : Parameters} (D : Data P) (ϑ : (ClassField.TameChar D.E (D.M * D.N))) (j : ℕ) {s : D.RowIndex → ℤˣ}
  (V : Space D.E D.RowIndex s) {w : FinPlace D.E}

/-- For index j, the finite idele (a/ā) raised to ⌈(m−j)/2⌉, exponent zero for j ≥ m, where a is
the idele `NumberFields.divideByStarGeneratorIdele`. -/
def latticeScale : unitary (𝔸f D.E) := divStar (NumberFields.divideByStarGeneratorIdele D.piM D.piM_ne_zero (fun _ h ↦ New.Data.IsChosen.not_star (D := D) h) WeilData.α) ^ ((D.m - j + 1) / 2)

/-- For j < m, a bijection from the indices of X_j plus 2ϱ + 1 − j string indices to those of Y_j:
`MatrixAlgebra.Shape.besselIndexEquiv` for j = 0, an arbitrary one (the two sides have the same number of
elements) otherwise. -/
def indexEquivY : ∀ j < D.m, D.X j ⊕ Fin (2 * D.ϱ + 1 - j) ≃ D.Y j
  | 0, _ => D.shape.besselIndexEquiv
  | _ + 1, _ =>
    Fintype.equivOfCardEq <| by
      simp
      grind [n_apply]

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
          (∀ x : Σ i : Fin 2, D.ChosenPlace i, intGL.map (reduceAt ((FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) x)) k = 1) ∧
          V.xFin.val =
            gradedLatticeBasis (D.indexEquivY j hj) (NumberFields.divideByStarGeneratorIdele D.piM D.piM_ne_zero (fun _ h ↦ New.Data.IsChosen.not_star (D := D) h) WeilData.α) (Seesaw.principalIdeleOfNormEq D.piN_mul_star) (D.latticeScale j) *
              (k : GL (D.Y j) (𝔸f D.E)).val := by
  let orderX := finCongr (Fintype.card_fin (D.n j - 1)).symm
  have h_neg (hj : j < D.m) : Exchange.negCount (D.signsY j) = (2 * D.ϱ + 1 - j + 1) / 2 :=
    (D.negCount_gridSigns false 0 j).trans (by have := hj; grind)
  have h_mod := Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq
  exact exists_space_isStd_above_and_gradedGram_below (D.indexEquivY j) orderX
    D.N_prime.pos D.gridSigns_eq_one h_neg
    (NumberFields.divideByStarGeneratorIdele D.piM D.piM_ne_zero (fun _ h ↦ New.Data.IsChosen.not_star (D := D) h) WeilData.α)
    (Seesaw.principalIdeleOfNormEq D.piN_mul_star) (D.latticeScale j)
    (Seesaw.isSplitSquarefree_principalIdeleOfNormEq h_mod D.piN_mul_star).algebraMap_eq_mul_star
    (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)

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
    IsUnit (gradedLatticeBasis (D.indexEquivY j hj) (NumberFields.divideByStarGeneratorIdele D.piM D.piM_ne_zero (fun _ h ↦ New.Data.IsChosen.not_star (D := D) h) WeilData.α) (Seesaw.principalIdeleOfNormEq D.piN_mul_star) (D.latticeScale j)) := by
  have h := ((D.exists_space_isStd_of_le_and_gram_eq_of_lt j).choose_spec.right hj).right
  obtain ⟨k, -, hk⟩ := h
  apply isUnit_of_mul_isUnit_left (y := k.val.val)
  rw [← hk]
  exact Units.isUnit _

/-- The graded lattice basis at a stage `j < D.m`, as an invertible finite adelic matrix. -/
noncomputable def gradedLatticeBasisGL (hj : j < D.m) : GL (D.Y j) (𝔸f D.E) :=
  Matrix.GeneralLinearGroup.mk''
    (gradedLatticeBasis (D.indexEquivY j hj) (NumberFields.divideByStarGeneratorIdele D.piM D.piM_ne_zero (fun _ h ↦ New.Data.IsChosen.not_star (D := D) h) WeilData.α) (Seesaw.principalIdeleOfNormEq D.piN_mul_star) (D.latticeScale j))
    ((Matrix.isUnit_iff_isUnit_det _).mp (D.isUnit_gradedLatticeBasis j hj))

/-- The change of finite basis is `L⁻¹ * (D.spaceY j).xFin`, where `L` is the graded lattice basis
at stage `j < D.m`. -/
noncomputable def spaceYFiniteChange (hj : j < D.m) : GL (D.Y j) (𝔸f D.E) :=
  (D.gradedLatticeBasisGL j hj)⁻¹ * (D.spaceY j).xFin

/-- The finite basis `(D.spaceY j).xFin` is the graded lattice basis times the computed change. -/
lemma spaceY_xFin_eq (hj : j < D.m) :
    (D.spaceY j).xFin.val =
      gradedLatticeBasis (D.indexEquivY j hj) (NumberFields.divideByStarGeneratorIdele D.piM D.piM_ne_zero (fun _ h ↦ New.Data.IsChosen.not_star (D := D) h) WeilData.α) (Seesaw.principalIdeleOfNormEq D.piN_mul_star) (D.latticeScale j) *
        (D.spaceYFiniteChange j hj).val := by
  exact congrArg Units.val
    (mul_inv_cancel_left (D.gradedLatticeBasisGL j hj) (D.spaceY j).xFin).symm

private lemma spaceYFiniteChange_mem_and_reduce_eq_one (hj : j < D.m) :
    (D.spaceYFiniteChange j hj ∈ intGL (D.Y j) (Ô D.E)) ∧
      ∀ (hk : D.spaceYFiniteChange j hj ∈ intGL (D.Y j) (Ô D.E)) (x : Σ i : Fin 2, D.ChosenPlace i),
        intGL.map (reduceAt ((FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) x)) ⟨_, hk⟩ = 1 := by
  have h : ∃ k : intGL (D.Y j) (Ô D.E),
      (∀ x : Σ i : Fin 2, D.ChosenPlace i, intGL.map (reduceAt ((FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) x)) k = 1) ∧
      (D.spaceY j).xFin.val =
        gradedLatticeBasis (D.indexEquivY j hj) (NumberFields.divideByStarGeneratorIdele D.piM D.piM_ne_zero (fun _ h ↦ New.Data.IsChosen.not_star (D := D) h) WeilData.α) (Seesaw.principalIdeleOfNormEq D.piN_mul_star) (D.latticeScale j) * k.val.val := by
    rw [spaceY, ite_eq_right hj.not_ge]
    exact ((D.exists_space_isStd_of_le_and_gram_eq_of_lt j).choose_spec.right hj).right
  obtain ⟨k, h_red, h_basis⟩ := h
  exact inv_mul_mem_intGL_and_reduce_eq_one_of_eq_mul
    (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
    (L := D.gradedLatticeBasisGL j hj) (x := (D.spaceY j).xFin) k h_red h_basis

/-- The change `L⁻¹ * (D.spaceY j).xFin` is integral. -/
lemma spaceYFiniteChange_mem (hj : j < D.m) :
    D.spaceYFiniteChange j hj ∈ intGL (D.Y j) (Ô D.E) :=
  (D.spaceYFiniteChange_mem_and_reduce_eq_one j hj).1

/-- At each chosen place `x`, reduction of the integral change of basis gives `1`. -/
lemma spaceYFiniteChange_spec (hj : j < D.m) (x : Σ i : Fin 2, D.ChosenPlace i) :
    intGL.map (reduceAt ((FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) x)) ⟨_, D.spaceYFiniteChange_mem j hj⟩ = 1 :=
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
  isStd_signedSpace (funext fun i ↦ by simp [signsW, signsWAt, positiveRankAt, ← r_add_one])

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

/-- The norm-one adele `D.latticeScale j = (a / ā) ^ ⌈(m - j) / 2⌉`, where `a = NumberFields.divideByStarGeneratorIdele` and
`m = 2 ϱ + 2` is the length of the chain, gains one factor `a / ā` from `j = 2 i + 2` to `j = 2 i`
when `i ≤ ϱ`. -/
lemma latticeScale_two_mul {i : ℕ} (hi : i ≤ D.ϱ) :
    D.latticeScale (2 * i) = divStar (NumberFields.divideByStarGeneratorIdele D.piM D.piM_ne_zero (fun _ h ↦ New.Data.IsChosen.not_star (D := D) h) WeilData.α) * D.latticeScale (2 * i + 2) := by
  have h_m : D.m = 2 * D.ϱ + 2 := D.m_eq_two_mul_varrho_add_two
  have h_exp : (D.m - 2 * i + 1) / 2 = (D.m - (2 * i + 2) + 1) / 2 + 1 := by lia
  rw [latticeScale, latticeScale, h_exp, pow_succ']

end New.Data

end
