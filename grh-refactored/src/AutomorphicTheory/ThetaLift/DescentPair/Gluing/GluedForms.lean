module

public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.GluedLattices

/-!
# Descent of product forms on glued lattices

This file treats forms on the definite space `V = V″ ⊕ V°` glued, in
`AutomorphicTheory.ThetaLift.DescentPair.Gluing.GluedLattices`, from a vector for `V″` and a vector for `V°`
across a change of lattice at the chosen places.

The data are a descent pair `O` (`ThetaLift.DescentPair`), with the space `W = O.W` of rank `r`, and a
splitting `V : ThetaLift.Rows.DividedSplitting N m a O z`. Here `N` indexes `V″`, `m` indexes `V°`,
`z : r ↪ m` marks `r` basis vectors of `V°`, and `a` indexes the rows of a matrix `s` modulo `ϖ²`,
the linear forms on `V″` on which a finer congruence is imposed. The idele `ϖ = O.genIdele`
generates the product of the chosen places `O.chosenPlace i`, and `Q` is the product of the places
`O.twistPlace i`. We write `(1; 0)` for an inclusion matrix `MatrixAlgebra.inclMatrix` with `r` columns.

The datum of the theta lift from `W` to `V` asks for `x ≡ (1; 0)` modulo `ϖ`. A product datum asks
for conditions modulo `ϖ²` on the two blocks of `x`. The lattice that connects them is spanned by
the columns of the matrix that is `(1; 0)` on both summands, by `L″_s = {u | s u ≡ 0 modulo ϖ}` in
`V″` and by `ϖ` times the standard lattice of `V°`. The matrix of a basis is called `γ`, and it is
handled through the integral matrix `ϖ γ⁻¹`.

This file computes the descent to `W` of product forms on a glued lattice, from which the slices
of a lift are read off.

## Main definitions and results

* Slices of lifts. `ThetaLift.Rows.DividedSplitting.normalizedDescent_productForm`: if
  `V.HasBlockNormalisation s L` and
  `b * b' = O.charV`, the descent to `W` of a product form is the complex conjugate of the product
  of `L.weilScalar` with a sum over the congruence group, whose terms are products of a kernel on
  `V″` and one on `V°`. `ThetaLift.Rows.DividedSplitting.normalizedDescent_stdClassSum_productForm`: the
  same for the sum of product forms over the classes, with `ThetaLift.Rows.kernelClassSum` on `V″`.

Notions from other files:
* `ThetaLift.DescentPair`: A descent pair: chosen places and twist places, a space W of rank r with
  numbered basis vectors, an embedding of indices into n > r, two diagrams given by their numbers of
  columns of each height, and a character μ whose tame part, a character `O.tamePart w` of the
  residue field at each place w, is trivial off these places.
* `AutomorphicForm.LevelPlaces.levelModulus`, `Weil.Rows.liftMod`: `levelModulus c` is the modulus ϖ^c·Q, and
  `levelModulus c false` is ϖ^c. `liftMod` is a chosen lift of an invertible matrix modulo an
  ideal to an integral point of G_f that is 1 outside the places dividing the ideal and their
  conjugates.
* `MatrixAlgebra.inclMatrix`: For a map u: m → n of index sets, the n×m matrix whose j-th column is the
  standard basis vector e_{u(j)}.
* `Weil.modKernel`: The theta kernel at (g, h) of the datum given by a function on matrices modulo an
  ideal and the Fock vector of a polynomial.
* `SchurModule.WeylIndex`: `WeylIndex n κ` indexes the standard basis of the vectors of weight κ in n
  letters. Here `κ τ h` is the number of columns of height h at the infinite place τ.

## Relation to the literature

Source: undetermined. The products of forms arise from the congruence classes of the glued lattices.

See `LowerBound.ComparisonOperators.GluingMaps` and
`LowerBound.ComparisonOperators.FirstFactorBounds` for related work.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil Weil

@[expose] public section

open ThetaLift

open Exchange

open Exchange

open FiniteGL

noncomputable section

namespace ThetaLift.Rows
open AutomorphicForm.Rows MatrixAlgebra.Rows ThetaLift.Rows UnitaryGroups.Rows Weil.Rows

/-!
## The descent of product forms

The descent `O.normalizedDescent` pairs a form on `V` with the theta kernel; it is adjoint to the
lift from `W`. So the slices of a lift are read off from the descents of product forms.

* `ThetaLift.Rows.DividedLattice.normalizedDescent_classForm_mul`: the descent of the form supported on
  the class of `h * L.point` is the complex conjugate of the product of `L.weilScalar` with a kernel
  at `h`. The datum of the kernel at `S` is nonzero only when `(ϖ γ⁻¹) S ≡ ϖ (1; 0)` modulo `ϖ²`.
  There it is a product of values of `O.tamePart` on determinants at the places of `Q`.
* `ThetaLift.Rows.fockPoly_cartanProduct`: the Fock polynomial of the product of a vector on `V″` and a
  vector on `V°` is the product of their polynomials.
-/

section GluedFormTheta

open Matrix ComplexConjugate Finset Modulus MvPolynomial Sum

variable {E r n N m a : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] [Fintype N] [DecidableEq N] [Fintype m]
  {O : DescentPair E r n} {z : r ↪ m} (V : DividedSplitting N m a O z) {L : DividedLattice O}

omit [DecidableEq r] in
/-- Let `f : N → n` map the letters `N` to the letters `n`, and let `κ` satisfy
`HasColumnsBelow n N κ`: `#N ≤ #n`, and `κ` has no column of a height `h` with `#N ≤ h < #n`. The
polynomial `letterPoly` of the image of `y` under the Schur matrix of the inclusion matrix of `f` is
the polynomial of `y` with the rows of its variables renamed along `f`. -/
lemma letterPoly_schur_inclMatrix_mulVec {Φ : Type} [Fintype Φ] [DecidableEq Φ] {κ : Φ → ℕ → ℕ}
    (hκ : HasColumnsBelow n N κ) (s : r → ℤˣ) (ord : r → ℕ) (c : ℤˣ) (f : N → n)
    (y : WeylIndex N κ → ℂ) :
    letterPoly s ord c κ (schur κ (fun _ : Φ ↦ inclMatrix ℂ f) *ᵥ y) =
      renameRowsCols f id (letterPoly s ord c κ y) := by
  -- The Schur matrix acts on polynomials by substituting the transpose, with no determinant factor.
  have h_toPoly : toPoly (fun _ : Φ ↦ n) κ (schur κ (fun _ : Φ ↦ inclMatrix ℂ f) *ᵥ y) =
      rowSubst (fun _ : Φ ↦ (inclMatrix ℂ f)ᵀ) (toPoly (fun _ : Φ ↦ N) κ y) := by
    rw [toPoly_schur hκ.fitsRanks, hκ.schurDetExp_eq_zero, detPow_zero, mul_one]
  -- This substitution sends the variable in row `i` to that in row `f i`.
  rw [letterPoly, letterPoly, LinearMap.comp_apply, LinearMap.comp_apply, h_toPoly]
  simp [rowSubst, fockLetters, rename_bind₁, bind₁_bind₁, Matrix.one_apply]

/-- Let `ε : N ⊕ m ≃ n` split the indices of `V = V″ ⊕ V°`, and let `O.colsPlus` and `O.colsMinus`
satisfy `HasColumnsBelow`: each column of height below the rank of `V` has height below the rank of
`V″`, respectively of `V°`. For `y` of weight `O.colsPlus` on `V″` and `η` of weight `O.colsMinus`
on `V°`, the polynomial `O.fockPoly` of `cartanProduct ε 1 y η` is the polynomial `letterPoly` of
`y` in the variables of the basis vectors of `O.W` of sign `1` on the rows of `V″`, times that of
`η` in the variables of sign `-1` on the rows of `V°`. -/
lemma fockPoly_cartanProduct [DecidableEq m] (h_plus : HasColumnsBelow n N O.colsPlus)
    (h_minus : HasColumnsBelow n m O.colsMinus) (ε : N ⊕ m ≃ n)
    (y : WeylIndex N O.colsPlus → ℂ) (η : WeylIndex m O.colsMinus → ℂ) :
    O.fockPoly (cartanProduct ε 1 y η) =
      renameRowsCols (ε ∘ inl) id (letterPoly O.signs O.numbering 1 O.colsPlus y) *
        renameRowsCols (ε ∘ inr) id (letterPoly O.signs O.numbering (-1) O.colsMinus η) := by
  -- The polynomial is read on the image under `mixedCartan`, the tensor of the included vectors.
  calc O.fockPoly (cartanProduct ε 1 y η)
    _ = O.tensorPoly ((mixedCartan n O.colsPlus O.colsMinus).matrix.map (↑) *ᵥ
          cartanProduct ε 1 y η) := rfl
    _ = letterPoly O.signs O.numbering 1 O.colsPlus
            (schur O.colsPlus (fun _ ↦ inclMatrix ℂ (ε ∘ inl)) *ᵥ y) *
          letterPoly O.signs O.numbering (-1) O.colsMinus
            (schur O.colsMinus (fun _ ↦ inclMatrix ℂ (ε ∘ inr)) *ᵥ η) := by
      rw [mixedCartan_mulVec_cartanProduct h_plus h_minus, transpose_vecMulVec,
        DescentPair.tensorPoly_vecMulVec]
    _ = _ := by
      rw [letterPoly_schur_inclMatrix_mulVec h_plus, letterPoly_schur_inclMatrix_mulVec h_minus]

namespace DividedSplitting

/-- Let `ϖ` generate the product of the chosen places of `O`, let `Q` be the product of its twist
places, and let `idem` be the adele that is `1` at the places dividing `ϖ² Q = O.levelModulus 2` and
`0` elsewhere. Let `γ = L.point` be a unitary point at the chosen places with `ϖ γ⁻¹` integral. If
`idem * (γ⁻¹ x)` has integral entries, then so has `idem * x`. -/
lemma idem_mul_mem_of_inv_mul_mem (x : Matrix n r (𝔸f E))
    (hx : ∀ (k : n) (j : r),
      idem (O.levelModulus 2).places * (L.point⁻¹.val.val * x) k j ∈ Ô E) (i : n) (j : r) :
    idem (O.levelModulus 2).places * x i j ∈ Ô E := by
  -- By unitarity the conjugate of `ϖ γ⁻¹` is `conj ϖ • γᵀ`, which is integral. Here `conj ϖ` is
  -- `1` at a place `w` of the level, as `star w` is not a chosen place.
  refine idem_mul_mem_Ô.2 fun w hw ↦ ?_
  have hπ : O.genIdele.val (star w) = 1 :=
    genIdele_apply_of_notMem fun ⟨t, ht⟩ ↦
      (isConjDisjoint_places _).le_bot ⟨hw, places_levelModulus.ge ⟨inl t, ht⟩⟩
  have h_int (k : n) : star (O.genIdele * L.point.val.valᴴ k i) ∈ Ô E := by
    rw [← U.inv_val_eq_conjTranspose]
    exact star_mem_Ô (L.mul_inv_mem k i)
  have h_sum : ∑ k : n, star (O.genIdele * L.point.val.valᴴ k i) *
      (idem (O.levelModulus 2).places * (L.point⁻¹.val.val * x) k j) ∈ Ô E :=
    sum_mem fun k _ ↦ mul_mem (h_int k) (hx k j)
  simpa [mul_assoc, mul_left_comm _ (idem _), ← mul_sum, ← mul_apply,
    ← Matrix.mul_assoc, hw, hπ] using mem_Ô.1 h_sum w

omit [DecidableEq N] in
/-- Let `ϖ` generate the product of the chosen places, with class `O.genResidue` modulo `ϖ²`, let
`Q` be the product of the twist places, and let `ι` be the inclusion matrix of `O.incl : r ↪ n`. The
map `liftFn` extends a function on matrices modulo `ϖ² Q` to adelic vectors `x`, by `0` where `x` is
not integral at the places of `ϖ² Q`. Consider two functions of `T`, supported on `ϖ T ≡ ϖ ι` and on
`(ϖ γ⁻¹) T ≡ ϖ ι` modulo `ϖ²`, where `γ = L.point` and `L.reducedScaledInverse` is `ϖ γ⁻¹` modulo `ϖ²`. On
its support each is the product over the twist places of the residue characters `O.tamePart` at the
determinant of the rows `O.incl` of `T`. Then the extension of the first at `γ⁻¹ x` equals that of
the second at `x`. Formerly `ThetaLift.Rows.DividedSplitting.liftFn_datum_point_inv_mul`. -/
lemma _root_.ThetaLift.Rows.DividedLattice.liftFn_datum_point_inv_mul
    (L : DividedLattice O) (x : n × r → 𝔸f E) :
    (O.levelModulus 2).liftFn
        ((fun T : Matrix n r (O.levelModulus 2).ResidueRing ↦
          if O.genResidue • T.map reduceToChosenModulusSq =
              O.genResidue • inclMatrix O.chosenModulusSq.ResidueRing O.incl then
            ∏ i : O.TwistIndex, O.tamePart (O.placeAt (inr i))
              ((T.map (levelResidueAt (inr i))).submatrix O.incl id).det
          else 0) ∘ vecToMatrix)
        (matrixToVec (L.point⁻¹.val.val * vecToMatrix x)) =
      (O.levelModulus 2).liftFn
        ((fun T : Matrix n r (O.levelModulus 2).ResidueRing ↦
          if L.reducedScaledInverse * T.map reduceToChosenModulusSq =
              O.genResidue • inclMatrix O.chosenModulusSq.ResidueRing O.incl then
            ∏ i : O.TwistIndex, O.tamePart ((O.chosenPlace ⊕ᵥ O.twistPlace) (inr i))
              ((T.map (levelResidueAt (inr i))).submatrix O.incl id).det
          else 0) ∘ vecToMatrix) x := by
  classical
  -- Each side is `0` unless its vector, `γ⁻¹ x` or `x`, is integral on the level.
  simp only [liftFn_apply, vecToMatrix, Function.comp_apply, DividedLattice.reducedScaledInverse,
    DescentPair.genResidue,
    Matrix.map,
    smul_of, ← ext_iff, of_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Gf.coe_inv,
    Prod.forall, factor_reduction, modulusResidue_reduction, mul_apply, MulMemClass.mk_mul_mk,
    ← map_mul, ← map_sum]
  split
  next h_inv_mul =>
    have hx : ∀ (i : n) (j : r), idem (O.levelModulus 2).places * x (i, j) ∈ Ô E :=
      idem_mul_mem_of_inv_mul_mem (vecToMatrix x) h_inv_mul
    rw [dite_eq_left hx]
    refine ite_congr (propext (forall₂_congr fun i j ↦ ?_))
      (fun _ ↦ prod_congr rfl fun l _ ↦ ?_) fun _ ↦ rfl
    · -- The two conditions agree, as `genIdele γ⁻¹ x = (genIdele γ⁻¹) x` entrywise.
      congr! 2
      ext
      simp [mul_apply, mul_sum, mul_left_comm, mul_assoc]
    · -- At a place of `Q` the matrix `γ⁻¹` is `1`, so `γ⁻¹ x` and `x` have the same component.
      congr 3 with i j
      congrm ⟦⟨_ * ?_, _⟩⟧
      have h_one : L.point⁻¹.val.val.map (evalAt (O.twistPlace l)) = 1 :=
        congrArg Units.val (atPlace_twistPlace_eq_one (inv_mem L.mem_supportedOn) l)
      have h_comp : (L.point⁻¹.val.val * vecToMatrix x).map (evalAt (O.twistPlace l)) =
          (vecToMatrix x).map (evalAt (O.twistPlace l)) := by
        rw [Matrix.map_mul, h_one, Matrix.one_mul]
      exact congrFun₂ h_comp i j
  next h_inv_mul =>
    split_ifs with hx h_cond
    · -- If `x` is integral and satisfies the condition, multiply the condition by `genResidue`:
      -- as `genResidue ^ 2 = 0`, the entries of `genIdele ^ 2 γ⁻¹ x` vanish modulo `ϖ²`, so
      -- `γ⁻¹ x` is integral (`reduction_levelModulus_eq_zero_iff`), against `h_inv_mul`.
      refine (h_inv_mul fun i j ↦ ?_).elim
      simpa [DescentPair.genResidue, mul_assoc, mul_apply, mul_sum, mul_left_comm, sq,
        reduction_levelModulus_eq_zero_iff.2, ← map_mul, reduction_levelModulus_eq_zero_iff,
        ← map_sum, Matrix.one_apply] using congrArg (O.genResidue * ·) (h_cond i j)
    all_goals rfl

-- Keeps definitional checks from unfolding the finite sums.
omit [DecidableEq N] in
/-- Let `v` be a vector of the weight whose columns are counted by `O.columnCount`, and let
`γ = L.point`, so that `L.reducedScaledInverse` is `ϖ γ⁻¹` modulo `ϖ²`, with `ϖ` generating the product of
the chosen places. The form `classForm O (h γ) v` on the standard definite space of rank `n` is
supported on the class of `h γ`. Its descent `O.normalizedDescent` to the space `O.W` is, at `g`,
the complex conjugate of a product of two factors. One is `L.weilScalar = χ(δ) / √|δ| ^ #r`, with
`δ` the determinant of `γ` at the chosen places and `χ` the character attached to `O.charW`. The
other is the theta kernel `modKernelStdSpace` of `O.W` and the standard space at `(g, h)`, for the
characters `O.charW`, `O.charV` of the two spaces, the Fock polynomial `O.fockPoly (star v)` of the
conjugate vector, and the following function of `S` modulo `ϖ² Q`. It is `0` unless
`(ϖ γ⁻¹) S ≡ ϖ • inclMatrix _ O.incl` modulo `ϖ²`, and it is then the product over the twist places,
those of `Q`, of the residue characters `O.tamePart` at the determinant of the rows `O.incl` of
`S`. Formerly `ThetaLift.Rows.DividedSplitting.normalizedDescent_classForm_mul`. -/
lemma _root_.ThetaLift.Rows.DividedLattice.normalizedDescent_classForm_mul [WeilData E]
    (L : DividedLattice O) (v : WeylIndex n O.columnCount → ℂ) (g : G E O.signs) (h : Gf E n) :
    O.normalizedDescent (classForm O (h * L.point) v) g =
      conj (L.weilScalar * modKernelStdSpace O.W O.charW O.charV (O.levelModulus 2)
        (fun S : Matrix n r (O.levelModulus 2).ResidueRing ↦
          if L.reducedScaledInverse * S.map reduceToChosenModulusSq =
            O.genResidue • inclMatrix O.chosenModulusSq.ResidueRing O.incl then
          ∏ i : O.TwistIndex, O.tamePart ((O.chosenPlace ⊕ᵥ O.twistPlace) (inr i))
            ((S.map (levelResidueAt (inr i))).submatrix O.incl id).det
          else 0)
        (O.fockPoly (star v)) g h) := by
  -- Split off `L.point` from the point `(g, h γ)`. By `pairWeil_schrodingerOp_of_mem_supportedOn`
  -- it acts on the finite datum by the scalar `L.weilScalar` and the substitution `y ↦ γ⁻¹ y`, and
  -- `liftFn_datum_point_inv_mul` compares the data.
  have h_supp_chosen : L.point ∈ Gf.supportedOn n (Set.range O.chosenPlace) := L.mem_supportedOn
  -- `γ` lies at the places of the level and is `1` at those of `Q`, which do not change `det γ`.
  obtain ⟨h_supp_level, h_det⟩ : L.point ∈ Gf.supportedOn n (O.levelModulus 2).places ∧
      detOn (O.levelModulus 2).places L.point.val = detOn (Set.range O.chosenPlace)
        L.point.val := by
    aesop (add simp [places_levelModulus, atPlace_twistPlace_eq_one, Set.Sum.elim_range])
  -- Write the point as `(g, h) * (1, γ)`, so that `γ` acts on the datum.
  have h_point : (g, ((1, h * L.point) : G E (1 : n → ℤˣ))) =
      (g, (1, h)) * ((1, 1), (1, L.point)) := by simp
  rw [normalizedDescent_classForm, modKernel, h_point, pairTheta_mul]
  rw [modDatum, pairWeil_integrated_fin,
    pairWeil_schrodingerOp_of_mem_supportedOn (isConjDisjoint_places _)
      (one_mem _) h_supp_level, h_det]
  simp [pairTheta, DescentPair.residueBlockDatum, ← O.genResidue_smul_eq_inclMatrix_iff,
    DividedLattice.weilScalar,
    -elim_inl, -elim_inr, -coe_units_inv]
  congr with x
  exact L.liftFn_datum_point_inv_mul x

omit [DecidableEq n] in
/-- Let `Y` be invertible modulo `ϖ²` and `1` modulo `ϖ`, let `k = liftMod Y` be its chosen lift to
an integral unitary point, reduced at a place by `stdLevel.reduceAt`, and let `x` be a matrix modulo
`ϖ² Q`. Suppose that the rows `S` of `x Y` in `N` satisfy `w S = w ι` modulo `ϖ²`, where
`w = V.stackOverGenScalar s` is `s` stacked above `ϖ • 1` and `ι` is the inclusion matrix of
`V.fixedEmb`. Then the product over the twist places of the residue characters `O.tamePart` at the
determinant of the rows `O.incl` of `x` is `χ` of the determinant of the same rows of `x k`, divided
by the product of `O.tamePart (det k)` over the twist places. Here `χ = charOfTamePart` is the
product of the `O.tamePart` over all places dividing `ϖ² Q`. -/
lemma prod_twist_det_eq_inv_mul_charOfTamePart {s : Matrix a N O.chosenModulusSq.ResidueRing}
    (x : Matrix n r (O.levelModulus 2).ResidueRing) (Y : V.congruenceGroup)
    (h_stack_mul_eq : V.stackOverGenScalar s *
        (x.map reduceToChosenModulusSq * Y.val.val).submatrix (V.ε ∘ inl) id =
      V.stackOverGenScalar s * inclMatrix O.chosenModulusSq.ResidueRing V.fixedEmb) :
    ∏ i : O.TwistIndex, O.tamePart ((O.chosenPlace ⊕ᵥ O.twistPlace) (inr i))
        ((x.map (levelResidueAt (inr i))).submatrix O.incl id).det =
      (∏ i : O.TwistIndex, O.tamePart ((O.chosenPlace ⊕ᵥ O.twistPlace) (inr i))
          (stdLevel.reduceAt ((O.chosenPlace ⊕ᵥ O.twistPlace) (inr i)) (liftMod Y.val)).val.det)⁻¹ *
        charOfTamePart (O.levelModulus 2) O.tamePart
          ((x * ((O.levelModulus 2).reductionGL (liftMod Y.val)).val).submatrix
            ((V.ε ∘ inl) ∘ V.fixedEmb) id).det := by
  -- The character modulo `ϖ² Q` is the product of the `O.tamePart` over the places of the level.
  have h_char (t : (O.levelModulus 2).ResidueRing) :
      charOfTamePart (O.levelModulus 2) O.tamePart t =
        ∏ᶠ j, O.tamePart ((O.chosenPlace ⊕ᵥ O.twistPlace) j) (levelResidueAt j t) :=
    (finprod_comp_equiv (.trans (.ofInjective _ O.apart.1)
      (.subtypeEquivRight fun _ ↦ by rw [places_levelModulus]))).symm
  -- The rows `O.genResidue • 1` in `V.stackOverGenScalar s` give `S ≡ inclMatrix V.fixedEmb`
  -- modulo `ϖ` for the rows `S` of `x Y` in `N`.
  let S : Matrix N r (O.levelModulus 2).ResidueRing :=
    (x * ((O.levelModulus 2).reductionGL (liftMod Y.val)).val).submatrix (V.ε ∘ inl) id
  have hS : O.genResidue • S.map reduceToChosenModulusSq =
      O.genResidue • inclMatrix O.chosenModulusSq.ResidueRing V.fixedEmb := by
    simpa [S, stackOverGenScalar, ← submatrix_map] using congrArg toRows₂ h_stack_mul_eq
  -- So at the chosen places the rows `V.fixedEmb` of `S` have determinant `1`.
  have h_tame (i : O.ChosenIndex) :
      O.tamePart ((O.chosenPlace ⊕ᵥ O.twistPlace) (inl i))
        (levelResidueAt (inl i) (S.submatrix V.fixedEmb id).det) = 1 := by
    simp [RingHom.map_det, ← submatrix_map, (O.genResidue_smul_eq_inclMatrix_iff S V.fixedEmb).1 hS,
      inclMatrix, -elim_inl]

  -- At the places of `Q` the lift of `Y` reduces to `1`.
  have h_lift (i : O.TwistIndex) :
    stdLevel.reduceAt ((O.chosenPlace ⊕ᵥ O.twistPlace) (inr i)) (liftMod Y.val) = 1 :=
    stdLevel.reduceAt_eq_one_of_atPlace (atPlace_twistPlace_eq_one (liftMod_mem_supportedOn Y.val)
      i)
  change _ = _ * charOfTamePart (O.levelModulus 2) O.tamePart (S.submatrix V.fixedEmb id).det
  rw [h_char, finprod_eq_prod_of_fintype, Fintype.prod_sum_type, prod_eq_one fun i _ ↦ h_tame i]
  simp [S, RingHom.map_det, ← submatrix_map, h_lift, Function.comp_def, V.equiv_inl_fixedEmb,
    -elim_inr]

variable {s : Matrix a N O.chosenModulusSq.ResidueRing} {b b' : AutChar E}

open scoped Classical in
/-- Let `V.ε : N ⊕ m ≃ n` split the standard definite space on `n` as `V″ ⊕ V°`, with indices `N`
and `m`. Let `ϖ` generate the product of the chosen places, let the lattice `L` with point `γ` be
block normalisable for `s`, and let the characters `b`, `b'` have product `O.charV`. The product form
is the form supported on the class of `diag(h, h') γ` built from the Cartan product of `y` and `η`.
Its descent to `O.W` is, at `g`, the complex conjugate of `L.weilScalar = χ(δ) / √|δ| ^ #r` (`δ` the
determinant of `γ` at the chosen places, `χ` attached to `O.charW`) times a sum over `Y` in
`V.congruenceGroup`, the invertible matrices modulo `ϖ²` that are `1` modulo `ϖ`. The term of `Y` is
a product of two theta kernels `modKernelStdSpace` of `O.W` with a standard space, at `g` times the
integral lift `liftMod Y`.
* On `V″`, at `h`: the finite datum `Exchange.columnDatum` at `σ` is the character `charOfTamePart` of the
determinant of the rows `e = V.fixedEmb` of `σ` if `w σ ≡ w * inclMatrix _ e` modulo `ϖ²`, where
`w = V.stackOverGenScalar s` is `s` above `ϖ • 1`, and `0` otherwise. The polynomial is that of
`star y` in the basis vectors of `O.W` of sign `1`.
* On `V°`, at `h'`: the datum is the indicator of the inclusion matrix of `z : r ↪ m`, and the
polynomial is that of `star η` in the basis vectors of sign `-1`. -/
lemma normalizedDescent_productForm [DecidableEq m] [Fintype a] [WeilData E]
    (hL : V.HasBlockNormalisation s L) (hb : b * b' = O.charV) (h : Gf E N)
    (h' : Gf E m) (y : WeylIndex N O.colsPlus → ℂ) (η : WeylIndex m O.colsMinus → ℂ)
    (g : G E O.signs) :
    O.normalizedDescent (V.productForm L (h, h') y η) g =
      conj (L.weilScalar * ∑ Y : V.congruenceGroup,
        modKernelStdSpace O.W O.charW b (O.levelModulus 2)
            (Exchange.columnDatum (charOfTamePart (O.levelModulus 2) O.tamePart) reduceToChosenModulusSq
              (V.stackOverGenScalar s) V.fixedEmb)
            (letterPoly O.signs O.numbering 1 O.colsPlus (star y)) (g * (liftMod Y.val).val) h *
          modKernelStdSpace O.W O.charW b' O.chosenModulusSq
            (Pi.single (inclMatrix O.chosenModulusSq.ResidueRing z) 1)
            (letterPoly O.signs O.numbering (-1) O.colsMinus (star η))
            (g * (liftMod Y.val).val) h') := by
  -- Apply `normalizedDescent_classForm_mul` on the left. On the right, join the two kernels by the
  -- rule for sums `modKernelStdSpace_block` and move the lift of `Y` into the finite datum. Both
  -- sides are then values of the bilinear form `modKernelBilin`, and it remains to compare the
  -- finite data and the polynomials.
  rw [V.productForm_apply, L.normalizedDescent_classForm_mul]
  simp_rw [← modKernel_factor levelModulus_ideal_le, ← modKernelStdSpace_block V.ε, hb,
    modKernel_mul_stdLevel_left, ← modKernelBilin_apply, ← LinearMap.sum_apply, ← map_sum]
  refine congrArg conj (congrArg (L.weilScalar * ·)
    (congrArg₂ (fun Ψ P ↦ modKernelBilin _ _ _ _ _ _ _ Ψ P) ?_ ?_))
  · -- The finite data at a matrix `x`. By `hL.indicator_eq_sum` the left datum is a sum over `Y`
    -- with the same support conditions as on the right; compare the values on the support.
    ext x
    simp [← ite_and, ← submatrix_map, Exchange.columnDatum, reduceAt_liftMod_congruenceGroup,
      hL.indicator_eq_sum, IsBlockNormalised,
      O.hasWeight.hasWeight_rankTwist.apply_det_eq_prod O.apart.1 O.tame_eq_one,
      Pi.single_apply, -elim_inl, -elim_inr]
    refine sum_congr rfl fun Y _ ↦ ite_congr rfl (fun h_supp ↦ ?_) fun _ ↦ rfl
    exact V.prod_twist_det_eq_inv_mul_charOfTamePart x Y h_supp.2
  · -- Conjugation commutes with the product `cartanProduct`, and the polynomial of a product is the
    -- product of the polynomials.
    have h_star : star (cartanProduct V.ε 1 y η) = cartanProduct V.ε 1 (star y) (star η) :=
      map_cartanProduct V.hasColumnsBelow.1 V.hasColumnsBelow.2 _ _ _ conj
    rw [h_star, fockPoly_cartanProduct V.hasColumnsBelow.1 V.hasColumnsBelow.2]

open scoped Classical in
/-- Let the lattice `L` with point `γ` have block normalisation for `s`, and let `b * b' = O.charV`. Fix a point
`h'` of `Gf E m` on `V°`. Sum (`stdClassSum`) the forms supported on the class of `diag(h, h') γ`
and built from `φ h` and `η` (`productForm`) over the classes `h` of level `rowFixingLevel`. The
descent `O.normalizedDescent` of this sum to `O.W` is, at `g`, the complex conjugate of
`L.weilScalar` times a sum over the invertible matrices `Y` modulo `ϖ²` that are `1` modulo `ϖ`. The
term of `Y` is `kernelClassSum`, the theta kernel of `O.W` and `V″` summed over those classes, times
the theta kernel `modKernelStdSpace` of `O.W` and `V°` at `h'`. Both are taken at `g` times
`liftMod Y`, an integral lift of `Y`. -/
lemma normalizedDescent_stdClassSum_productForm [DecidableEq m] [Fintype a] [WeilData E]
    (hL : V.HasBlockNormalisation s L) (hb : b * b' = O.charV)
    (h' : Gf E m) (φ : Gf E N → WeylIndex N O.colsPlus → ℂ) (η : WeylIndex m O.colsMinus → ℂ)
    (g : G E O.signs) :
    O.normalizedDescent
        (stdClassSum (rowFixingLevel O.toLevelPlaces (V.stackOverGenScalar s) V.fixedEmb)
          fun h : Gf E N ↦ V.productForm L (h, h') (φ h) η) g =
      conj (L.weilScalar * ∑ Y : V.congruenceGroup,
        kernelClassSum O b (V.stackOverGenScalar s) V.fixedEmb (fun h : Gf E N ↦ star (φ h))
            (g * (liftMod Y.val).val) *
          modKernelStdSpace O.W O.charW b' O.chosenModulusSq
            (Pi.single (inclMatrix O.chosenModulusSq.ResidueRing z) 1)
            (letterPoly O.signs O.numbering (-1) O.colsMinus (star η))
            (g * (liftMod Y.val).val) h') := by
  let K := rowFixingLevel O.toLevelPlaces (V.stackOverGenScalar s) V.fixedEmb
  calc
    _ = stdClassSum K (fun h : Gf E N ↦ O.normalizedDescent (V.productForm L (h, h') (φ h) η) g) :=
      map_classSum (LinearMap.proj g ∘ₗ O.normalizedDescent) _
    _ = _ := by
      simp [kernelClassSum, K, map_classSum, ← classSum_sum, mul_classSum,
        ↓V.normalizedDescent_productForm hL hb, mul_sum]

end DividedSplitting

end GluedFormTheta

end ThetaLift.Rows

end
