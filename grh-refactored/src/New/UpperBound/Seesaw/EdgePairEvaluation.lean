module

public import New.AutomorphicForm.Spaces.LiftTowerGrading
public import New.ThetaLift.EdgePairs.Evaluation
public import New.ThetaLift.RowLiftData

/-!
# Finite edge pair evaluation in the tower of spaces

The middle and last double lifts evaluate the translated data along the tower
`Y_0, …, Y_m` at the prescribed adapted points.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Seesaw WeilData NeZero

variable {P : Parameters} {D : Data P}

/-- For `M = D.m`, the grading of `Y_M` (whose Gram matrix is `1`) as `D.InitIndex M`, a set of
`n_M - 1` indices in grade 0, plus a string of length 0. -/
def lastGrading {M : ℕ} (e : D.m = M) : Grading (D.spaceY M) D.N (D.InitIndex M) 0 :=
  e ▸ { indexEquiv := (Equiv.sumEmpty (D.InitIndex D.m) (Fin 0)).trans D.lastIndexEquiv.symm
        gram_eq := D.isStd_spaceY_last.std_induction
          (funext₂ (by simp [gradedGram, Matrix.one_apply]))
        N_ne_zero_and_star_eq := by simp [ne]
        genericConst := ⟨1, by simp⟩ }

/-- Number the basis indices of `Y_j` by its initial rows and the sizes of its blocks. -/
def yCoordinateNumber (j : ℕ) : D.Y j ↪ ℕ :=
  (BlockIndex.equivSum D.basisNumber j).toEmbedding.trans
    (sumIndexNumber ⟨Fin.val, Fin.val_injective⟩
      (productIndexNumber ⟨Fin.val, Fin.val_injective⟩ ⟨Fin.val, Fin.val_injective⟩))

/-- Number the basis indices of `X_j` by its initial indices and its last index. -/
def xCoordinateNumber (j : ℕ) : D.X j ↪ ℕ :=
  sumIndexNumber ⟨Fin.val, Fin.val_injective⟩ ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- Fix the grading and the hyperbolic plane for the middle double lift. -/
def middlePairData (i : ℕ) (hi : i < D.ϱ) :=
  middleDoubleLift (D.gradingY (2 * i)) (D.gradingY (2 * i + 1)) (D.gradingY (2 * i + 2))
    (by constructor <;> (try simp [gradingY]) <;> grind) (by simp; grind) (by grind)

/-- Fix the grading and scaling for the last double lift. -/
def lastPairData (i : ℕ) (hi : D.ϱ = i) :=
  lastDoubleLift (D.gradingY (2 * i)) (D.gradingY (2 * i + 1))
    (D.lastGrading (M := 2 * i + 2) (by rw [D.m_eq_two_mul_varrho_add_two, hi]))
    (by constructor <;> (try simp [gradingY]) <;> grind) (by simp; grind) congr($D.piN_mul_star)
    (by grind)

/-- The middle and last double lift use the same prescribed orders on the ambient basis. -/
def pairAmbientNumber (i : ℕ) : ((D.Y (2 * i) ⊕ D.Y (2 * i + 2)) × D.Y (2 * i + 1)) ↪ ℕ :=
  productIndexNumber (sumIndexNumber (D.yCoordinateNumber (2 * i)) (D.yCoordinateNumber (2 * i + 2)))
    (D.yCoordinateNumber (2 * i + 1))

/-- The adapted point for the middle double lift. -/
def middlePairPoint (i : ℕ) (hi : i < D.ϱ) :=
  (D.middlePairData i hi).evaluationPoint (D.pairAmbientNumber i) (D.xCoordinateNumber (2 * i))
    (D.xCoordinateNumber (2 * i + 1)) (D.xCoordinateNumber (2 * i + 2))
    ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- The adapted point for the last double lift. -/
def lastPairPoint (i : ℕ) (hi : D.ϱ = i) :=
  (D.lastPairData i hi).evaluationPoint (D.pairAmbientNumber i) (D.xCoordinateNumber (2 * i))
    (D.xCoordinateNumber (2 * i + 1)) (D.xCoordinateNumber (2 * i + 2))
    ⟨Empty.elim, fun x ↦ x.elim⟩

/-- The finite evaluation of the double lift from `Y_{2i}` through `Y_{2i+1}` to `Y_{2i+2}`. -/
def doubleLiftEvalY (i : ℕ) :
    𝒮 ((D.spaceY (2 * i + 1)).hom (flipSum (D.spaceY (2 * i)) (D.spaceY (2 * i + 2)))) →ₗ[ℂ]
      TensorProduct ℂ (D.homX (2 * i)).finitePart (D.homX (2 * i + 1)).finitePart :=
  if hi : i < D.ϱ then
    (D.middlePairData i hi).finEval (D.middlePairPoint i hi)
  else if hi : D.ϱ = i then
    (D.lastPairData i hi).finEval (D.lastPairPoint i hi)
  else 0

/-- The natural number `M ^ (f n²)`, with `M = p₀ p₁`, `f` the number of infinite places of `E` and
`n = n_m` the rank `D.n D.m`. -/
abbrev residueMatrixCount : ℕ := D.M ^ (D.f * D.n D.m ^ 2)

/-- For finite adelic points `y k` of the unitary groups, the datum `New.Data.pointDatumY ϑ k` on
Hom(Y_k, Y_{k+1}) moved by `(y k, y (k + 1))` under the finite Weil representation
`New.Seesaw.liftWeilFin` with the character `D.chainChar ϑ (k + 1)` of lift `k + 1`. -/
def translatedPointDatumY (ϑ : D.TameChar) (y : ∀ _ : ℕ, _) (k : ℕ) :=
  liftWeilFin (D.chainChar ϑ (k + 1)) (y k, y (k + 1)) (pointDatumY ϑ k)

/-- The finite evaluation `New.Data.doubleLiftEvalY` of pair i on the data of lifts 2i+1 and 2i+2,
moved by (y_{2i}, y_{2i+1}) and (y_{2i+1}, y_{2i+2}) as in `New.Data.translatedPointDatumY`. -/
def evaluatedDatum (ϑ : D.TameChar) y (i : ℕ) :=
  D.doubleLiftEvalY i
    (arrowProduct (translatedPointDatumY ϑ y (2 * i)).1 (translatedPointDatumY ϑ y (2 * i + 1)).1)

end New.Data

end
