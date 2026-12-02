module

public import New.AutomorphicForm.Spaces.LiftTowerGrading
public import New.ThetaLift.EdgePairs.Evaluation
public import New.ThetaLift.LowerRow.RowLiftData
public import New.ThetaLift.UpperRow.ColumnLiftData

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

/-- The finite evaluation of the double lift from `Y_{2i}` through `Y_{2i+1}` to `Y_{2i+2}`. -/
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
    D.doubleLiftEvalY i = (D.lastPairData i hi).finEval (D.lastPairPoint i hi) := by
  subst i
  exact (dite_eq_right (lt_irrefl D.ϱ)).trans (dite_eq_left rfl)

/-- The natural number `M ^ (f n²)`, with `M = p₀ p₁`, `f` the number of infinite places of `E` and
`n = n_m` the rank `D.n D.m`.
The former name `residueMatrixCount` referred to counting matrices after reduction modulo the level. -/
def residueMatrixCardBound : ℕ := D.M ^ (D.f * D.n D.m ^ 2)

/-- The coefficient bound from rescaling the seesaw combination to denominator one. -/
def seesawChainCoeffBound (D : Data P) : ℝ :=
  (D.residueMatrixCardBound ^ (2 * D.m) : ℕ) * D.residueMatrixCardBound ^ (2 * D.ϱ + 2)

/-- The finite evaluation `New.Data.doubleLiftEvalY` of pair i on the data of lifts 2i+1 and 2i+2,
moved by (y_{2i}, y_{2i+1}) and (y_{2i+1}, y_{2i+2}) as in `New.Data.translatedPointDatumY`. -/
def evaluatedDatum (ϑ : D.TameChar) y (i : ℕ) :=
  D.doubleLiftEvalY i
    (arrowProduct (translatedPointDatumY ϑ y (2 * i)).1 (translatedPointDatumY ϑ y (2 * i + 1)).1)

end New.Data

end

@[expose] public section

noncomputable section

namespace New.Data

open TensorProduct Seesaw Space Grading Prod

variable {P : Parameters} {D : Data P} (ϑ : D.TameChar) (y : ∀ k : ℕ, Gf D.E (D.Y k))

set_option synthInstance.maxSize 512 in
/-- The map `D.doubleLiftEvalY i` sends the join `arrowProduct Φ Φ'` of finite data `Φ`, `Φ'` on
`Hom(Y_{2i}, Y_{2i+1})` and `Hom(Y_{2i+1}, Y_{2i+2})` to a tensor of finite data on
`Hom(X_{2i}, X_{2i+1})` and `Hom(X_{2i+1}, X_{2i+2})`. If `2 i + 2 ≤ 2 ϱ + 1`, so that `Y_{2i+2}` is
graded by `D.gradingY`, it is equivariant for the finite points `u` of U(X_{2i+2}): acting on `Φ'`
by the image of `u` in U(Y_{2i+2}) before the map is acting by `u` on the second factor after it. -/
lemma doubleLiftEvalY_inclXFin (i : ℕ) (hi : 2 * i + 1 + 1 ≤ 2 * D.ϱ + 1) (b : AutChar D.E)
    (u : Gf D.E (D.X (2 * i + 1 + 1)))
    (Φ : ((D.spaceY (2 * i)).hom (D.spaceY (2 * i + 1))).finitePart)
    (Φ' : ((D.spaceY (2 * i + 1)).hom (D.spaceY (2 * i + 1 + 1))).finitePart) :
    D.doubleLiftEvalY i
        (arrowProduct Φ.1 (liftWeilFin b (1, (D.gradingY (2 * i + 1 + 1) hi).inclXFin u) Φ').1) =
      TensorProduct.map .id (liftWeilFin b (1, u))
        (D.doubleLiftEvalY i (arrowProduct Φ.1 Φ'.1)) := by
  -- Before the last pair, `doubleLiftEvalY i` is by definition the evaluation of a double lift
  -- datum `R`.
  have hi' : i < D.ϱ := by omega
  let R := D.middlePairData i hi'
  let gₐ := D.middlePairPoint i hi'
  have hgₐ := R.evaluationPoint_isAdapted (D.pairAmbientNumber i) (D.xCoordinateNumber (2 * i))
    (D.xCoordinateNumber (2 * i + 1)) (D.xCoordinateNumber (2 * i + 2))
    ⟨fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have hR : D.doubleLiftEvalY i = R.finEval gₐ := D.doubleLiftEvalY_of_lt i hi'
  have h_emb : R.embX (1, u) = (1, u) := rfl
  -- `using!`: the two index types `2 * i + 1 + 1` and `2 * i + 2` agree only after unfolding.
  simpa only [hR, MonoidHom.map_one, Prod.mk_one_one, Module.End.one_apply] using!
    R.finEval_arrowProduct_equivariant gₐ hgₐ 1 b (g := 1) (g' := 1) h_emb Φ Φ'

/-- If `z`, conjugated by `y (j + 1)`, lies in the level `levelY ϑ (j + 1)`, then `(1, z)` fixes the
translated datum `translatedPointDatumY ϑ y j` of lift `j + 1` under the finite Weil representation
`liftWeilFin` with the character `D.chainChar ϑ (j + 1)`. -/
lemma liftWeilFin_translatedPointDatumY (j : ℕ) {z : Gf D.E (D.Y (j + 1))}
    (hz : (y (j + 1))⁻¹ * (z * y (j + 1)) ∈ levelY ϑ (j + 1)) :
    liftWeilFin (D.chainChar ϑ (j + 1)) (1, z) (translatedPointDatumY ϑ y j) =
      translatedPointDatumY ϑ y j := by
  have h_conj : (1, z) * (y j, y (j + 1)) =
      (y j, y (j + 1)) * (1, (y (j + 1))⁻¹ * (z * y (j + 1))) := by simp
  rw [translatedPointDatumY, ← Module.End.mul_apply, ← map_mul, h_conj, map_mul,
    Module.End.mul_apply,
    liftWeilFin_pointDatumY ϑ _ (one_mem _) hz]

/-- Let `ϑ` be a tame character and `y k` finite points of U(Y_k). The tensor
`evaluatedDatum ϑ y i` is the finite datum of the two theta lifts `X_{2i} → X_{2i+1} → X_{2i+2}`.
Let `u` be a finite point of U(X_{2i+2}) whose image in U(Y_{2i+2}), conjugated by `y (2 * i + 2)`,
lies in `levelY ϑ`: it is integral and reduces to `1` at the chosen places and at those of `ϑ.Q`.
Then `(1, u)`, acting on the second tensor factor through the Weil action `ω` of the theta kernel
`D.liftKernel ϑ (2 * i + 1)`, fixes `evaluatedDatum ϑ y i`. -/
lemma map_evaluatedDatum_of_conj_mem (ϑ : D.TameChar) (y : ∀ k : ℕ, Gf D.E (D.Y k)) (i : ℕ)
    (hi : 2 * i + 1 + 1 ≤ 2 * D.ϱ + 1) {u : Gf D.E (D.X (2 * i + 1 + 1))}
    (hu : (y (2 * i + 1 + 1))⁻¹ * ((D.gradingY (2 * i + 1 + 1) hi).inclXFin u * y (2 * i + 1 + 1)) ∈
      levelY ϑ (2 * i + 1 + 1)) :
    TensorProduct.map .id ((D.liftKernel ϑ (2 * i + 1)).ω (1, u)) (evaluatedDatum ϑ y i) =
      evaluatedDatum ϑ y i := by
  -- The evaluation carries `ω(1, z)` on the data for the `Y_k` to `ω(1, u)`, where `z` is the image
  -- of `u`; the former fixes the translated datum, as the level fixes `pointDatumY`.
  let Φ (j : ℕ) : ((D.spaceY j).hom (D.spaceY (j + 1))).finitePart := translatedPointDatumY ϑ y j
  let z : Gf D.E (D.Y (2 * i + 1 + 1)) := (D.gradingY _ hi).inclXFin u
  have fix_lower :
      liftWeilFin (D.chainChar ϑ (2 * i + 1 + 1)) (1, z) (Φ (2 * i + 1)) = Φ (2 * i + 1) :=
    liftWeilFin_translatedPointDatumY ϑ y (2 * i + 1) hu
  have equivariant :
      D.doubleLiftEvalY i (arrowProduct (Φ (2 * i)).1
          (liftWeilFin (D.chainChar ϑ (2 * i + 1 + 1)) (1, z) (Φ (2 * i + 1))).1) =
        TensorProduct.map .id (liftWeilFin (D.chainChar ϑ (2 * i + 1 + 1)) (1, u))
          (D.doubleLiftEvalY i (arrowProduct (Φ (2 * i)).1 (Φ (2 * i + 1)).1)) :=
    doubleLiftEvalY_inclXFin i hi (D.chainChar ϑ (2 * i + 1 + 1)) u (Φ (2 * i)) (Φ (2 * i + 1))
  rw [fix_lower] at equivariant
  exact equivariant.symm

/-- The evaluated data depend only on the classes of the inputs modulo their levels. -/
lemma evaluatedDatum_eq_of_mk_eq (y' : ∀ k : ℕ, Gf D.E (D.Y k))
    (hy : ∀ k, (y k : Gf D.E (D.Y k) ⧸ levelY ϑ k) = y' k) :
    evaluatedDatum ϑ y' = evaluatedDatum ϑ y := by
  let u (k : ℕ) : levelY ϑ k := ⟨(y k)⁻¹ * y' k, QuotientGroup.eq.1 (hy k)⟩
  have h_mul (k : ℕ) : y' k = y k * (u k : Gf D.E (D.Y k)) := by simp [u]
  funext i
  simp [evaluatedDatum, translatedPointDatumY, h_mul, ← mk_mul_mk,
    liftWeilFin_pointDatumY ϑ _ (u _).2 (u _).2]

/-- Choosing a representative of each level class preserves the evaluated data. -/
lemma evaluatedDatum_out :
    evaluatedDatum ϑ (fun k : ℕ ↦ (y k : Gf D.E (D.Y k) ⧸ levelY ϑ k).out) =
      evaluatedDatum ϑ y :=
  evaluatedDatum_eq_of_mk_eq ϑ y _ fun k ↦
    (QuotientGroup.out_eq' (y k : Gf D.E (D.Y k) ⧸ levelY ϑ k)).symm

end New.Data

end
