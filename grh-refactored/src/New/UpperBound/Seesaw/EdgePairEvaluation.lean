module

public import New.AutomorphicForm.Spaces.LiftTowerGrading
public import AutomorphicTheory.ThetaLift.EdgePairs.Evaluation
public import AutomorphicTheory.ThetaLift.EdgePairs.EvaluatedTensors
public import New.ThetaLift.LowerRow.RowLiftData
public import New.ThetaLift.UpperRow.ColumnLiftData

/-!
# Finite edge pair evaluation in the tower of spaces

The middle and last double lifts evaluate the translated data along the tower
`Y_0, …, Y_m` at the prescribed adapted points.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

open Seesaw WeilData NeZero

variable {P : Parameters} {D : Data P}

/-- Number the basis indices of `Y_j` by its initial rows and the sizes of its blocks. -/
def yCoordinateNumber (j : ℕ) : D.Y j ↪ ℕ :=
  (BlockIndex.equivSum D.basisNumber j).toEmbedding.trans
    (sumIndexNumber ⟨Fin.val, Fin.val_injective⟩
      (productIndexNumber ⟨Fin.val, Fin.val_injective⟩ ⟨Fin.val, Fin.val_injective⟩))

/-- Number the basis indices of `X_j` by its initial indices and its last index. -/
def xCoordinateNumber (j : ℕ) : D.X j ↪ ℕ :=
  sumIndexNumber ⟨Fin.val, Fin.val_injective⟩ ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- For `i < ϱ`, apply `middleDoubleLift` to the gradings of
`Y (2 i)`, `Y (2 i + 1)` and `Y (2 i + 2)`. -/
def middlePairData (i : ℕ) (hi : i < D.ϱ) :=
  middleDoubleLift (D.gradingY (2 * i)) (D.gradingY (2 * i + 1)) (D.gradingY (2 * i + 2))
    (by constructor <;> (try simp [gradingY]) <;> grind) (by simp; grind) (by grind)

/-- Apply `lastDoubleLift` to the final three gradings, with `π_N * conj π_N = N`. -/
def lastPairData (i : ℕ) (hi : D.ϱ = i) :=
  lastDoubleLift (D.gradingY (2 * i)) (D.gradingY (2 * i + 1))
    (D.lastGrading (M := 2 * i + 2) (by rw [D.m_eq_two_mul_varrho_add_two, hi]))
    (by constructor <;> (try simp [gradingY]) <;> grind) (by simp; grind) congr($D.piN_mul_star)
    (by grind)

/-- The middle and last double lift use the same prescribed orders on the ambient basis. -/
def pairAmbientNumber (i : ℕ) : ((D.Y (2 * i) ⊕ D.Y (2 * i + 2)) × D.Y (2 * i + 1)) ↪ ℕ :=
  productIndexNumber (sumIndexNumber (D.yCoordinateNumber (2 * i)) (D.yCoordinateNumber (2 * i + 2)))
    (D.yCoordinateNumber (2 * i + 1))

/-- The adapted point of `middlePairData`, formed with the ambient order and the three definite basis orders. -/
def middlePairPoint (i : ℕ) (hi : i < D.ϱ) :=
  (D.middlePairData i hi).evaluationPoint (D.pairAmbientNumber i) (D.xCoordinateNumber (2 * i))
    (D.xCoordinateNumber (2 * i + 1)) (D.xCoordinateNumber (2 * i + 2))
    ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩

/-- The adapted point of `lastPairData`, using the same orders and an empty extra plane index. -/
def lastPairPoint (i : ℕ) (hi : D.ϱ = i) :=
  (D.lastPairData i hi).evaluationPoint (D.pairAmbientNumber i) (D.xCoordinateNumber (2 * i))
    (D.xCoordinateNumber (2 * i + 1)) (D.xCoordinateNumber (2 * i + 2))
    ⟨Empty.elim, fun x ↦ x.elim⟩

/-- The finite evaluation from `Y_{2i}` through `Y_{2i+1}` to `Y_{2i+2}`.
It uses the adapted point of the middle pair for `i < D.ϱ`, that of the last pair for
`i = D.ϱ`, and the zero map for `D.ϱ < i`. -/
def doubleLiftEvalY (i : ℕ) :
    𝒮 ((D.spaceY (2 * i + 1)).hom (flipSum (D.spaceY (2 * i)) (D.spaceY (2 * i + 2)))) →ₗ[ℂ]
      TensorProduct ℂ (D.homX (2 * i)).finitePart (D.homX (2 * i + 1)).finitePart :=
  if hi : i < D.ϱ then
    (D.middlePairData i hi).finEval (D.middlePairPoint i hi)
  else if hi : D.ϱ = i then
    (D.lastPairData i hi).finEval (D.lastPairPoint i hi)
  else 0

/-- Before the last pair, evaluate at the adapted point of `middlePairData`. -/
lemma doubleLiftEvalY_of_lt (i : ℕ) (hi : i < D.ϱ) :
    D.doubleLiftEvalY i = (D.middlePairData i hi).finEval (D.middlePairPoint i hi) :=
  dite_eq_left hi

/-- At the last pair, evaluate at the adapted point of `lastPairData`. -/
lemma doubleLiftEvalY_of_eq (i : ℕ) (hi : D.ϱ = i) :
    D.doubleLiftEvalY i = (D.lastPairData i hi).finEval (D.lastPairPoint i hi) :=
  (dite_eq_right (not_lt_of_ge hi.le)).trans (dite_eq_left hi)

/-- The finite evaluation `New.Data.doubleLiftEvalY` of pair i on the data of lifts 2i+1 and 2i+2,
moved by (y_{2i}, y_{2i+1}) and (y_{2i+1}, y_{2i+2}) as in `New.Data.translatedPointDatumY`. -/
def evaluatedDatum (ϑ : D.TameChar) (y : ∀ j, Gf D.E (D.Y j)) (i : ℕ) :=
  evaluatedPairDatum (D.doubleLiftEvalY i)
    (D.chainChar ϑ (2 * i + 1)) (D.chainChar ϑ (2 * i + 1 + 1))
    (y (2 * i), y (2 * i + 1), y (2 * i + 2))
    (pointDatumY ϑ (2 * i)) (pointDatumY ϑ (2 * i + 1))

end New.Data

end

@[expose] public section

noncomputable section

namespace New.Data

open TensorProduct Seesaw Space Grading Prod

variable {P : Parameters} {D : Data P} (ϑ : D.TameChar) (y : ∀ k : ℕ, Gf D.E (D.Y k))

set_option synthInstance.maxSize 512 in
/-- The action of `(1, u)` on the second tensor factor fixes `evaluatedDatum ϑ y i` if
`y (2 * i + 2)⁻¹ * z * y (2 * i + 2) ∈ levelY ϑ (2 * i + 2)`, where `z` is the image of
`u` in `U(Y_{2i+2})`. The conjugated point is integral and reduces to `1` at the chosen
places and those of `ϑ.Q`. The second factor uses the Weil action of
`D.liftKernel ϑ (2 * i + 1)` for the lift `X_{2i+1} → X_{2i+2}`. -/
lemma map_evaluatedDatum_of_conj_mem (ϑ : D.TameChar) (y : ∀ k : ℕ, Gf D.E (D.Y k)) (i : ℕ)
    (hi : 2 * i + 1 + 1 ≤ 2 * D.ϱ + 1) {u : Gf D.E (D.X (2 * i + 1 + 1))}
    (hu : (y (2 * i + 1 + 1))⁻¹ * ((D.gradingY (2 * i + 1 + 1) hi).inclXFin u * y (2 * i + 1 + 1)) ∈
      levelY ϑ (2 * i + 1 + 1)) :
    TensorProduct.map .id ((D.liftKernel ϑ (2 * i + 1)).ω (1, u)) (evaluatedDatum ϑ y i) =
      evaluatedDatum ϑ y i := by
  let z := (D.gradingY (2 * i + 1 + 1) hi).inclXFin u
  unfold evaluatedDatum
  refine evaluatedPairDatum_map_right_of_conj_fixed (D.doubleLiftEvalY i)
    (D.chainChar ϑ (2 * i + 1)) (D.chainChar ϑ (2 * i + 1 + 1))
    (y (2 * i), y (2 * i + 1), y (2 * i + 1 + 1)) z u
    (pointDatumY ϑ (2 * i)) (pointDatumY ϑ (2 * i + 1))
    (liftWeilFin_pointDatumY ϑ (2 * i + 1) (one_mem _) hu)
    ?_
  intro Φ Φ'
  have h_middle : i < D.ϱ := by omega
  let R := D.middlePairData i h_middle
  let point := D.middlePairPoint i h_middle
  have h_adapted := R.evaluationPoint_isAdapted (D.pairAmbientNumber i)
    (D.xCoordinateNumber (2 * i)) (D.xCoordinateNumber (2 * i + 1))
    (D.xCoordinateNumber (2 * i + 2)) ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have h_eval : D.doubleLiftEvalY i = R.finEval point := D.doubleLiftEvalY_of_lt i h_middle
  have h_embed : R.embX (1, u) = (1, u) := rfl
  simpa only [z, h_eval, MonoidHom.map_one, Prod.mk_one_one, Module.End.one_apply] using!
    R.finEval_arrowProduct_equivariant point h_adapted 1 (D.chainChar ϑ (2 * i + 1 + 1))
      (g := 1) (g' := 1) h_embed Φ Φ'

/-- If `y k` and `y' k` have the same class modulo `levelY ϑ k` for every `k`,
then `evaluatedDatum ϑ y' = evaluatedDatum ϑ y`. -/
lemma evaluatedDatum_eq_of_mk_eq (y' : ∀ k : ℕ, Gf D.E (D.Y k))
    (hy : ∀ k, (y k : Gf D.E (D.Y k) ⧸ levelY ϑ k) = y' k) :
    evaluatedDatum ϑ y' = evaluatedDatum ϑ y := by
  let u (k : ℕ) : levelY ϑ k := ⟨(y k)⁻¹ * y' k, QuotientGroup.eq.1 (hy k)⟩
  have h_mul (k : ℕ) : y' k = y k * (u k : Gf D.E (D.Y k)) := by simp [u]
  funext i
  simp only [evaluatedDatum, h_mul]
  refine evaluatedPairDatum_mul_of_fixed _ _ _
    (y (2 * i), y (2 * i + 1), y (2 * i + 2))
    (↑(u (2 * i)), ↑(u (2 * i + 1)), ↑(u (2 * i + 2))) _ _ ?_ ?_
  · exact liftWeilFin_pointDatumY ϑ (2 * i) (u _).2 (u _).2
  · exact liftWeilFin_pointDatumY ϑ (2 * i + 1) (u _).2 (u _).2

end New.Data

end
