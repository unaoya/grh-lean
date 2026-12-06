module

public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair

/-!
# Point forms

Forms supported on the selected point and their compatibility with the lifts.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

namespace ThetaLift.Rows
end ThetaLift.Rows

@[expose] public section

open Weil


open Exchange

namespace ThetaLift.Rows
open AutomorphicForm.Rows MatrixAlgebra.Rows UnitaryGroups.Rows Weil.Rows

open Matrix NumberField ComplexConjugate

variable {E r n : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r]
  [Fintype n] [DecidableEq n] {O : DescentPair E r n}

/-- The element `k` of the integral level `UnitaryGroups.stdLevel` has component 1 at every finite place
other than those of M and Q (the set `O.places`) and their conjugates, its reductions at the chosen
places `O.placeAt (Sum.inl i)` have the columns `Y i` at the indices `O.incl`, and its reductions at
the places `O.placeAt (Sum.inr i)` of the twist have unit vectors in the rows `e`. Columns are
selected by `inclMatrix R u`, the matrix whose columns are the unit vectors at the indices `u`. -/
structure IsPointLift (Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i))))
    (e : r ↪ n) (k : stdLevel E n) : Prop where
  /-- `k` is supported on the places of `O` and their conjugates. -/
  mem_supportedOn : (k : Gf E n) ∈ Gf.supportedOn n O.places
  /-- At a place of `O.ChosenIndex` the columns `O.incl` of the reduction of `k` form `Y i`. -/
  columns_eq (i : O.ChosenIndex) :
    (stdLevel.reduceAt (O.placeAt (Sum.inl i)) k).val *
      inclMatrix (ResField (O.placeAt (Sum.inl i))) O.incl = Y i
  /-- At a place of `O.TwistIndex` the row `e j` of the reduction of `k` is the unit vector
  `O.incl j`. -/
  rows_eq (i : O.TwistIndex) :
    (stdLevel.reduceAt (O.placeAt (Sum.inr i)) k).valᵀ * inclMatrix
      (ResField (O.placeAt (Sum.inr i))) e =
      inclMatrix (ResField (O.placeAt (Sum.inr i))) O.incl

/-- At a chosen place, complete the prescribed columns `Y i` so that they occupy the positions
`chosenPositions (.inl j)`. At a twist place, complete the columns of the inclusion matrix of
`O.incl` in the positions `twistPositions (.inl j)`, and transpose to specify those rows.
`pointLift` passes this family to `liftResidue`, which is supported on the level places and their
conjugates. -/
noncomputable def pointLiftResidueFamily {m t u : ℕ} (order : Fin m ≃ n)
    (chosenPositions : r ⊕ Fin t ≃ n) (twistPositions : r ⊕ Fin u ≃ n)
    {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i)))}
    (hY : ∀ i : O.ChosenIndex, (Y i).mulVec.Injective) :
    (i : O.ChosenIndex ⊕ O.TwistIndex) → GL n (ResField (O.placeAt i)) :=
  Sum.rec (fun i ↦ orderedColumnCompletion order chosenPositions (b := Y i) (hY i))
    (fun i ↦ transposeGL (orderedColumnCompletion order twistPositions
      (inclMatrix_mulVecLin_injective O.incl (ResField (O.placeAt (Sum.inr i))))))

/-- The completed residue matrices have the specified columns and rows. -/
lemma pointLiftResidueFamily_spec {m t u : ℕ} (order : Fin m ≃ n)
    (chosenPositions : r ⊕ Fin t ≃ n) (twistPositions : r ⊕ Fin u ≃ n)
    {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i)))}
    (hY : ∀ i : O.ChosenIndex, (Y i).mulVec.Injective) (e : r ↪ n)
    (h_chosen : ∀ j, chosenPositions (Sum.inl j) = O.incl j)
    (h_twist : ∀ j, twistPositions (Sum.inl j) = e j) :
    let A := pointLiftResidueFamily order chosenPositions twistPositions hY
    (∀ i : O.ChosenIndex, (A (Sum.inl i)).val * inclMatrix _ O.incl = Y i) ∧
      (∀ i : O.TwistIndex, (A (Sum.inr i)).valᵀ * inclMatrix _ e = inclMatrix _ O.incl) :=
  ⟨fun i ↦ orderedColumnCompletion_spec O.incl order chosenPositions (hY i) h_chosen,
    fun i ↦ by
      let hi := inclMatrix_mulVecLin_injective O.incl (ResField (O.placeAt (Sum.inr i)))
      let B := orderedColumnCompletion order twistPositions hi
      change (B.valᵀ)ᵀ * inclMatrix _ e = inclMatrix _ O.incl
      rw [transpose_transpose]
      exact orderedColumnCompletion_spec e order twistPositions hi h_twist⟩

variable (O) in
/-- The map sending `v` to the form `δ_h (v)` on `V = I_n` (`AutomorphicForm.deltaForm`), supported on the class
of the point `h` of the finite unitary group `Gf E n`: its value at `y` is the sum of
`O.levelChar (h⁻¹ γ y) • ρ γ⁻¹ v` over the rational `γ` (embedded by `embFin`) with `h⁻¹ γ y` in the
level group of `O`. Here `ρ` is the representation whose highest weight is given by `O.columnCount`
and the determinant exponents `O.detExp`, and `WeylIndex n O.columnCount` indexes the coordinates of
its vectors. -/
noncomputable def classForm (h : Gf E n) : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] O.FormV :=
  deltaForm (stdSpace E n).embFin ((stdSpace E n).weightRep O.columnCount O.detExp) O.levelChar h

/-- The inner product of two forms on `V` is the class sum of the pairings of their values under
`gramForm`, the hermitian form `(ξ, η) ↦ ξ* G η` of the integral Gram matrix `G` of the weight. The
class sum `stdClassSum` of a function `f` for the level group of `O` is the sum of
`f (g_c) / #Aut (g_c)` over the double cosets `c` of the rational points and that group. -/
lemma inner_eq_stdClassSum_gramForm (φ φ' : O.FormV) :
    inner ℂ φ φ' = stdClassSum O.levelGroup fun g : Gf E n ↦ gramForm (φ g) (φ' g) :=
  LevelPlaces.LevelForm.innerAt_eq_stdClassSum 1 φ φ'

/-- Let `h` be a point of the finite unitary group `Gf E n` of `V`. The inner product of the form
`δ_h (v) = classForm O h v`, supported on the class of `h`, with a form `φ` is the Gram pairing
`gramForm` of `v` with the value of `φ` at `h`. -/
lemma inner_classForm (h : Gf E n) (φ : O.FormV) (v : WeylIndex n O.columnCount → ℂ) :
    inner ℂ (classForm O h v) φ = gramForm v (φ h) := by
  -- The inner product is a class sum. By `classSum_deltaForm` the class sum of an invariant
  -- pairing against `δ_h (v)` is the value of the pairing at the point.
  let L (g : Gf E n) : (WeylIndex n O.columnCount → ℂ) →+ ℂ := (gramForm.flip (φ g)).toAddMonoidHom
  have h_sum : inner ℂ (classForm O h v) φ =
      stdClassSum O.levelGroup fun g : Gf E n ↦ L g (classForm O h v g) :=
    inner_eq_stdClassSum_gramForm (classForm O h v) φ
  refine h_sum.trans (classSum_deltaForm L fun γ k ↦ ?_)
  set ρ : Representation ℂ (U (stdSpace E n).J) (WeylIndex n O.columnCount → ℂ) :=
    (stdSpace E n).weightRep O.columnCount O.detExp
  have h_equivariant : φ ((stdSpace E n).embFin γ * h * k) = O.levelChar k • ρ γ (φ h) :=
    levelSpace_smoothFormRep_apply φ.property γ h k
  have h_unitary : gramForm (ρ γ v) (ρ γ (φ h)) = gramForm v (φ h) := by
    simp only [ρ, Space.weightRep_apply, gramForm_conjWeylRep]
  have h_unit : conj (O.levelChar k) * O.levelChar k = 1 := by
    rw [Complex.conj_mul', (LevelPlaces.isOfFinOrder_level_char k).norm_eq_one]
    simp
  change gramForm (O.levelChar k • ρ γ v) (φ ((stdSpace E n).embFin γ * h * k)) = gramForm v (φ h)
  rw [h_equivariant, LinearMap.map_smulₛₗ₂, map_smul, smul_smul, h_unit, one_smul, h_unitary]

/-- Let `h` be a point of the finite unitary group `Gf E n` of `V` and `g` a point of the adelic
unitary group `G E O.signs` of the space `O.W` of rank `r`. The descent `O.normalizedDescent` is the
linear map, adjoint to the theta lift from `O.W`, that takes forms on `V` to functions on that
group. Its value at `g` on the form `δ_h (v) = classForm O h v`, supported on the class of `h`, is
the complex conjugate of the theta kernel `modKernel` of the pair `(O.W, V)` at `(g, h)`, twisted
by the characters `O.charW`, `O.charV`. Its polynomial is `O.fockPoly (star v)`, the polynomial in
the Fock variables attached linearly to the conjugate weight vector. Its datum is a function of a
matrix `T` modulo `O.levelModulus 2`: it applies `O.residueBlockDatum` to the reductions
`levelResidueAt i` of `T` at the places `i` of M = `O.ChosenIndex` and Q = `O.TwistIndex`. That
datum is 0 unless each reduction at M is the inclusion matrix of `O.incl`, and is then the product
over the places w of Q of `O.tamePart w`, a character of the residue field, at the determinant of
the rows `O.incl`. -/
lemma normalizedDescent_classForm [WeilData E] (h : Gf E n) (v : WeylIndex n O.columnCount → ℂ)
    (g : G E O.signs) :
    O.normalizedDescent (classForm O h v) g = conj
      (modKernel O.W (stdSpace E n) O.charW O.charV (O.levelModulus 2)
      (fun T : Matrix n r (O.levelModulus 2).ResidueRing ↦
        O.residueBlockDatum fun i : O.ChosenIndex ⊕ O.TwistIndex ↦ T.map (levelResidueAt i))
      (O.fockPoly (star v)) g h) := by
  -- The right side is the definition of `O.conjKernel g h v`.
  change O.normalizedDescent (classForm O h v) g = O.conjKernel g h v
  exact classSum_deltaForm (fun x : Gf E n ↦ (O.conjKernel g x).toAddMonoidHom)
    fun γ k ↦ O.conjKernel_equivariant γ k v g h

open scoped Classical in
/-- Extend an embedding by numbering its complement with `Finite.equivFin`. -/
noncomputable def embeddingSumCompl {r n : Type*} [Finite n] (e : r ↪ n) :
    r ⊕ Fin (Nat.card {j : n // j ∉ Set.range e}) ≃ n :=
  (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Finite.equivFin _).symm).trans
    (Equiv.Set.sumCompl (Set.range e))

private lemma embeddingSumCompl_inl {r n : Type*} [Finite n] (e : r ↪ n) (j : r) :
    embeddingSumCompl e (.inl j) = e j := rfl

/-- Complete the columns `Y i` at the chosen places and the rows `e` at the twist places,
and pass the resulting matrices to `liftResidue`. The ambient order is given by `Fintype.equivFin`,
and each complementary block is numbered by `Finite.equivFin`. -/
noncomputable def pointLift
    {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i)))}
    (hY : ∀ i : O.ChosenIndex, (Y i).mulVec.Injective) (e : r ↪ n) : stdLevel E n :=
  liftResidue (w := O.placeAt)
    (pointLiftResidueFamily (Fintype.equivFin n).symm (embeddingSumCompl O.incl)
      (embeddingSumCompl e) hY)

/-- The lift is supported at `O.places` and their conjugates. At a chosen place `i` its
columns `O.incl` reduce to `Y i`. At a twist place its row `e j` reduces to the unit vector
at `O.incl j`. -/
lemma isPointLift_pointLift
    {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i)))}
    (hY : ∀ i : O.ChosenIndex, (Y i).mulVec.Injective) (e : r ↪ n) :
    IsPointLift Y e (pointLift hY e) := by
  let order := (Fintype.equivFin n).symm
  let A := pointLiftResidueFamily order (embeddingSumCompl O.incl) (embeddingSumCompl e) hY
  obtain ⟨h_cols, h_rows⟩ := pointLiftResidueFamily_spec order
    (embeddingSumCompl O.incl) (embeddingSumCompl e) hY e
    (embeddingSumCompl_inl O.incl) (embeddingSumCompl_inl e)
  have h_red (i : O.ChosenIndex ⊕ O.TwistIndex) :
      stdLevel.reduceAt (O.placeAt i) (pointLift hY e) = A i :=
    congrFun (reduceFamily_liftResidue A) i
  refine ⟨liftResidue_mem_supportedOn A, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [h_red (.inl i)]
    exact h_cols i
  · rw [h_red (.inr i)]
    exact h_rows i

/-- The point form: the map sending `v` to the form `δ_{h A} (v)`, supported on the class of `h A`,
where `A = pointLift hY e`. The finite datum of its descent is `1[T = Y i]` at `O.ChosenIndex` and
`ψ (det T_e)` at `O.TwistIndex`, with `T_e` the rows `e` of `T` (`pointFormDatum`,
`normalizedDescent_pointForm`). -/
noncomputable def pointForm (h : Gf E n)
    {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i)))}
    (hY : ∀ i : O.ChosenIndex, (Y i).mulVec.Injective) (e : r ↪ n) :
    (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] O.FormV :=
  classForm O (h * pointLift hY e)

/-- The inner product of the point form made from `v` with a form `φ` is the Gram pairing `gramForm`
of `v` with the value of `φ` at the point `h A`, where `A = pointLift hY e`. -/
lemma inner_pointForm (h : Gf E n)
    {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i)))}
    (hY : ∀ i : O.ChosenIndex, (Y i).mulVec.Injective) (e : r ↪ n)
    (φ : O.FormV) (v : WeylIndex n O.columnCount → ℂ) :
    inner ℂ (pointForm h hY e v) φ = gramForm v (φ (h * pointLift hY e)) :=
  inner_classForm (h * (pointLift hY e : Gf E n)) φ v

open scoped Classical in
/-- The finite datum of the descent of a point form, as a function of families `X` of matrices over
the residue fields at the places of `O`. If `X` equals `Y` at every place of `O.ChosenIndex`, it is
the product over the places `w` of `O.TwistIndex` of `O.tamePart w` of the determinant of the rows
`e` of `X` at `w`; otherwise it is `0`. Here `O.tamePart w` is the character of the residue field at
`w` given by `O`. -/
noncomputable def pointFormDatum
    (Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i)))) (e : r ↪ n)
    (X : ∀ i : O.ChosenIndex ⊕ O.TwistIndex, Matrix n r (ResField (O.placeAt i))) : ℂ :=
  if ∀ i : O.ChosenIndex, X (Sum.inl i) = Y i then
    ∏ i : O.TwistIndex, O.tamePart (O.placeAt (Sum.inr i)) ((X (Sum.inr i)).submatrix e id).det
  else
    0

/-- Let `Y i` be matrices of full column rank at the places of M = `O.ChosenIndex` and `e` an
injection choosing `r` rows. Let `A = pointLift hY e` be the chosen integral element whose
reductions have the columns `Y i` at `O.incl` over M, and unit vectors in the rows `e` over
Q = `O.TwistIndex`. Let `X` be a family of matrices over the residue fields at M and Q.
`O.residueBlockDatum` is 0 unless the matrices at M are the inclusion matrix of `O.incl`, and is
then the product over w in Q of `O.tamePart w`, a character of the residue field, at the determinant
of the rows `O.incl`. At the family `A⁻¹ X` it equals `pointFormDatum Y e X`, the same expression
with `Y i` for the inclusion matrix and the rows `e` for `O.incl`. -/
lemma residueBlockDatum_inv_pointLift_mul
    {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i)))}
    (hY : ∀ i : O.ChosenIndex, (Y i).mulVec.Injective) (e : r ↪ n)
    (X : ∀ i : O.ChosenIndex ⊕ O.TwistIndex, Matrix n r (ResField (O.placeAt i))) :
    O.residueBlockDatum (fun i : O.ChosenIndex ⊕ O.TwistIndex ↦
        (stdLevel.reduceAt (O.placeAt i) (pointLift hY e)⁻¹).val * X i) =
      pointFormDatum Y e X := by
  classical
  set A : stdLevel E n := pointLift hY e
  have hA : IsPointLift Y e A := isPointLift_pointLift hY e
  have h_chosen (i : O.ChosenIndex) :
      (stdLevel.reduceAt (O.placeAt (.inl i)) A⁻¹).val * X (.inl i) = inclMatrix _ O.incl ↔
        X (.inl i) = Y i := by
    rw [← hA.columns_eq, map_inv, Matrix.coe_units_inv, inv_mul_eq_iff_eq_mul_of_invertible]
  have h_twist (i : O.TwistIndex) :
      ((stdLevel.reduceAt (O.placeAt (.inr i)) A⁻¹).val * X (.inr i)).submatrix O.incl id =
        (X (.inr i)).submatrix e id := by
    -- Rows are selected by transposed inclusion matrices, and those for `O.incl` and `e` differ
    -- by the reduction of `A`, which cancels against that of `A⁻¹`.
    have h_incl : (inclMatrix (ResField (O.placeAt (.inr i))) O.incl)ᵀ =
        (inclMatrix (ResField (O.placeAt (.inr i))) e)ᵀ *
          (stdLevel.reduceAt (O.placeAt (.inr i)) A).val := by
      rw [← hA.rows_eq, transpose_mul, transpose_transpose]
    rw [← inclMatrix_transpose_mul, ← inclMatrix_transpose_mul, h_incl, Matrix.mul_assoc, map_inv,
      Matrix.coe_units_inv, mul_inv_cancel_left_of_invertible]
  simp only [DescentPair.residueBlockDatum, pointFormDatum, h_chosen, h_twist]

/-- Let `Y i` be matrices of full column rank at the places of M = `O.ChosenIndex`, `e` a choice of
`r` rows, and `h` a point of the finite unitary group of `V`. The point form `pointForm h hY e v`
is the form with vector `v` supported on the class of `h A`, where `A = pointLift hY e` is an
integral element with columns `Y i` over M and unit vectors in the rows `e` over
Q = `O.TwistIndex`. Its descent `O.normalizedDescent` (adjoint to the theta lift from `O.W`), at a
point `g` of the adelic unitary group `G E O.signs` of `O.W`, is the complex conjugate of the theta
kernel `modKernel` of the pair `(O.W, V)` at `(g, h)`, twisted by the characters `O.charW`,
`O.charV`. Its polynomial is `O.fockPoly (star v)`, the polynomial in the Fock variables attached
linearly to the conjugate weight vector. Its datum applies `pointFormDatum Y e` to the reductions
`levelResidueAt i` of a matrix modulo `O.levelModulus 2`: this is 0 unless they are `Y i` at M,
and is then the product over w in Q of `O.tamePart w`, a character of the residue field, at the
determinant of the rows `e`. -/
lemma normalizedDescent_pointForm [WeilData E] (h : Gf E n)
    {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (Sum.inl i)))}
    (hY : ∀ i : O.ChosenIndex, (Y i).mulVec.Injective) (e : r ↪ n)
    (v : WeylIndex n O.columnCount → ℂ) (g : G E O.signs) :
    O.normalizedDescent (pointForm h hY e v) g = conj
      (modKernel O.W (stdSpace E n) O.charW O.charV (O.levelModulus 2)
      (fun T : Matrix n r (O.levelModulus 2).ResidueRing ↦
        pointFormDatum Y e fun i : O.ChosenIndex ⊕ O.TwistIndex ↦ T.map (levelResidueAt i))
      (O.fockPoly (star v)) g h) := by
  -- Move `A` from the argument of the kernel into the datum, which becomes `O.residueBlockDatum` of
  -- the reductions of `A⁻¹ T`, times the factor `O.charW (det A) = 1`.
  let A : stdLevel E n := pointLift hY e
  have h_red (T : Matrix n r (O.levelModulus 2).ResidueRing) (i : O.ChosenIndex ⊕ O.TwistIndex) :
      (((O.levelModulus 2).reductionGL A)⁻¹.val * T).map (levelResidueAt i) =
        (stdLevel.reduceAt (O.placeAt i) A⁻¹).val * T.map (levelResidueAt i) := by
    simp [← map_inv]
  rw [pointForm, normalizedDescent_classForm, modKernel_mul_stdLevel_right,
    show (O.charW.val (detFin 1 A.val) : ℂ) = 1 by simp, one_smul]
  simp only [h_red, A, residueBlockDatum_inv_pointLift_mul]

end ThetaLift.Rows
