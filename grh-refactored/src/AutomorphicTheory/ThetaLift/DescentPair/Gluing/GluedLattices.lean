module

public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.ClassKernels
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge

/-!
# Divided lattices and block normalisation

This file sets up the change of lattice at the chosen places for a divided splitting
`V : ThetaLift.Rows.DividedSplitting N m a O z` of `V = V″ ⊕ V°`. The congruence group consists of matrices that are `1` modulo `ϖ`. The block normalisation condition
expresses the datum at `γ⁻¹ x` as a sum over this group.

Here `O` is a descent pair with the space `W = O.W` of rank `r`. `N` indexes `V″`, `m` indexes
`V°`, `z : r ↪ m` marks `r` basis vectors of `V°`, and `a` indexes the rows of a matrix `s` modulo
`ϖ²`, the linear forms on `V″` on which a finer congruence is imposed. The idele `ϖ = O.genIdele`
generates the product of the chosen places `O.chosenPlace i`, and `Q` is the product of the places
`O.twistPlace i`. We write `(1; 0)` for an inclusion matrix `MatrixAlgebra.inclMatrix` with `r` columns.
The datum of the theta lift from `W` to `V` asks for `x ≡ (1; 0)` modulo `ϖ`. A product datum asks
for conditions modulo `ϖ²` on the two blocks of `x`. The lattice that connects them is spanned by
the columns of the matrix that is `(1; 0)` on both summands, by `L″_s = {u | s u ≡ 0 modulo ϖ}` in
`V″` and by `ϖ` times the standard lattice of `V°`. The matrix of a basis is called `γ`, and it is
handled through the integral matrix `ϖ γ⁻¹`.

## Main definitions and results

* `ThetaLift.Rows.DividedLattice`, `ThetaLift.Rows.DividedLattice.reducedScaledInverse`: a point `γ` of G_f supported
  at the chosen places such that `ϖ γ⁻¹` is integral, and the reduction of `ϖ γ⁻¹` modulo `ϖ²`.
* `ThetaLift.Rows.DividedSplitting.congruenceGroup`: the invertible `r × r` matrices modulo `ϖ²` that are
  `1` modulo `ϖ`.
* `ThetaLift.Rows.DividedSplitting.productForm`: the form supported on the class of `(h, h°) γ` with the
  product of two vectors as its value. The product of vectors is `AutomorphicForm.Rows.cartanProduct`.
* `ThetaLift.Rows.DividedSplitting.HasBlockNormalisation.indicator_eq_sum`: the datum at `γ⁻¹ x` is the
  sum of the translates of the product datum under the congruence group.

Notions from other files:
* `ThetaLift.DescentPair`: A descent pair: chosen places and twist places, a space W of rank r with
  numbered basis vectors, an embedding of indices into n > r, two diagrams given by their numbers of
  columns of each height, and a character μ whose tame part, a character `O.tamePart w` of the
  residue field at each place w, is trivial off these places.
* `AutomorphicForm.LevelPlaces.levelModulus`: `levelModulus c` is the modulus ϖ^c·Q, and `levelModulus c false`
  is ϖ^c.
* `MatrixAlgebra.inclMatrix`: For a map u: m → n of index sets, the n×m matrix whose j-th column is the
  standard basis vector e_{u(j)}.
* `Weil.Rows.liftMod`: A chosen lift of an invertible matrix modulo an ideal to an integral point of
  G_f that is 1 outside the places dividing the ideal and their conjugates.

## Relation to the literature

Source: undetermined. The formulas use the local congruence conditions of a divided splitting.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ThetaLift

open Exchange

noncomputable section

namespace ThetaLift.Rows
open AutomorphicForm.Rows MatrixAlgebra.Rows ThetaLift.Rows UnitaryGroups.Rows Weil.Rows

section DividedSplitting

open Matrix NumberField Ideal Modulus Set Gf Sum LevelPlaces Quotient

variable {E r n : Type} (N m a : Type) [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n]
  [Fintype N] [Fintype m] {S : LevelPlaces E} (O : DescentPair E r n)

/-! ### The splitting and the generator `ϖ` -/

/-- A splitting `N ⊕ m ≃ n` of the indices of `V = V″ ⊕ V°` with embeddings of `r` and of `a` in
`N`, with `O.incl` landing in `N` through the embedding of `r`. The diagram `O.colsPlus` for `V″`
and the diagram `O.colsMinus` for `V°` satisfy `AutomorphicForm.Rows.HasColumnsBelow`: each column of height
below the rank of `V` has height below the rank of the summand. -/
structure DividedSplitting (z : r ↪ m) extends ε : N ⊕ m ≃ n where
  /-- The `r` indices of `V″` that form the top block of a datum. -/
  fixedEmb : r ↪ N
  /-- The embedding `O.incl` lands in `V″`, where it is given by `fixedEmb`. -/
  equiv_inl_fixedEmb (i : r) : ε (inl (fixedEmb i)) = O.incl i
  /-- As many indices of `V″` as `a` has elements. After a change of basis these are the directions
  in which the lattice of `V″` is made smaller. -/
  dividedEmb : a ↪ N
  /-- The diagram `O.colsPlus` has no column of a height `h` with `#N ≤ h < #n`, and `O.colsMinus`
  none with `#m ≤ h < #n`. -/
  hasColumnsBelow : HasColumnsBelow n N O.colsPlus ∧ HasColumnsBelow n m O.colsMinus

end DividedSplitting

/-! ## Divided lattice points, the congruence group and product forms -/

section GluedForms

open Matrix Sum Set Finset Gf Units Modulus

variable {E r n N m a : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m] [Fintype a]
  {O : DescentPair E r n} {z : r ↪ m}

variable (O) in
/-- A lattice `γ 𝒪ⁿ`, where `γ` is the field `point`, with `ϖ 𝒪ⁿ ⊆ γ 𝒪ⁿ ⊆ 𝒪ⁿ` at the chosen places,
where `ϖ = O.genIdele`. The one condition, that `ϖ γ⁻¹` is integral, gives the first inclusion; read
at the conjugate places, it gives the second by unitarity. -/
structure DividedLattice where
  /-- The point of G_f. -/
  point : Gf E n
  /-- The point is supported on the chosen places. -/
  mem_supportedOn : point ∈ supportedOn n (Set.range O.chosenPlace)
  /-- The entries of `ϖ γ⁻¹` are integral. -/
  mul_inv_mem (a b : n) : O.genIdele * point⁻¹.val.val a b ∈ Ô E

/-- The reduction modulo `ϖ²` of the integral matrix `ϖ γ⁻¹`. Formerly `reducedInverse`. -/
def DividedLattice.reducedScaledInverse (L : DividedLattice O) :
    Matrix n n O.chosenModulusSq.ResidueRing :=
  of fun a b : n ↦ O.chosenModulusSq.reduction
    ⟨O.genIdele * L.point⁻¹.val.val a b, L.mul_inv_mem a b⟩

/-- After applying the column operation `K` to the `f`-columns of `ϖ γ⁻¹`, the columns outside
`S` are killed by `ϖ` modulo `ϖ²`. -/
def DividedLattice.ColumnsKilledOutside (L : DividedLattice O) {l : Type} [Fintype l] [DecidableEq l]
    (f : l → n) (S : Finset l) (K : GL l O.chosenModulusSq.ResidueRing) : Prop :=
  ∀ i : n, ∀ j : l, j ∉ S → O.genResidue * (L.reducedScaledInverse.submatrix id f * K.val) i j = 0

/-- The scalar `c_γ = χ(δ) / √|δ| ^ r` by which the matrix `γ` of the lattice multiplies the finite
datum. Here `δ` is the determinant of `γ` at the chosen places, `χ` the character that `O.charW`
attaches to a space of rank `r`, and `r` the rank of `O.W`. -/
def DividedLattice.weilScalar [WeilData E] (L : DividedLattice O) : ℂ :=
  let δ : (𝔸 E)ˣ := detOn (Set.range O.chosenPlace) L.point.val
  (O.charW.spaceChar (Fintype.card r)).val δ / √(ideleAbs δ) ^ Fintype.card r

section

/-- Let `ϖ = O.genIdele` generate the product of the chosen places, and let `γ = L.point` be a point
of the finite adelic unitary group, supported at the chosen places, with `ϖ γ⁻¹` integral (a
`DividedLattice`). If the integral point `j` is `1` modulo `ϖ²`, then `γ⁻¹ j γ` is integral and
the difference from the identity has entries divisible by `ϖ`. -/
lemma DividedLattice.conj_sub_one_integral (L : DividedLattice O) (j : stdLevel E n)
    (hj : O.chosenModulusSq.reductionGL j = 1) :
    ∀ a b : n, O.genIdele⁻¹.val * ((L.point⁻¹ * j * L.point).val.val - 1) a b ∈ Ô E := by
  -- Write `γ⁻¹ j γ - 1 = γ⁻¹ (j - 1) γ`. At a chosen place `γ` and `ϖ γ⁻¹` are integral and
  -- `j - 1` is divisible by `ϖ²`. To cover the conjugate places as well, use that `ϖ γ⁻¹` and
  -- `conj ϖ • γ` are integral everywhere and that `j - 1` is divisible by `ϖ² conj ϖ`.
  have h_sq (k : stdLevel E n) (hk : O.chosenModulusSq.reductionGL k = 1) (c d : n) :
      O.genIdele⁻¹.val ^ 2 * (k.val.val.val - 1) c d ∈ Ô E := by
    simpa using reduction_levelModulus_eq_zero_iff.1 ((stdLevel.map_eq_one n).1 hk c d)
  -- As `j⁻¹ = jᴴ` is also `1` modulo `ϖ`, the matrix `j - 1` is divisible by `conj ϖ`.
  have h_star (c d : n) : star O.genIdele⁻¹.val * (j.val.val.val - 1) c d ∈ Ô E := by
    have h_inv : O.genIdele.val * (O.genIdele⁻¹.val ^ 2 * ((j⁻¹).val.val.val - 1) d c) ∈ Ô E :=
      mul_mem O.genIntAdele.2 (h_sq j⁻¹ (by simp [hj]) d c)
    rw [Subgroup.coe_inv, U.inv_val_eq_conjTranspose] at h_inv
    simpa [sq, mul_assoc, one_apply, apply_ite star, @eq_comm n] using star_mem_Ô h_inv
  have h_div (c d : n) :
      star O.genIdele⁻¹.val * (O.genIdele⁻¹.val ^ 2 * (j.val.val.val - 1) c d) ∈ Ô E := by
    refine mem_Ô.2 fun w ↦ ?_
    have := mem_Ô.1 (h_star c d) w
    have := mem_Ô.1 (h_sq j hj c d) w
    -- At the place `w` one of `ϖ` and `conj ϖ` is `1`.
    have h_one {w : FinPlace E} (hw : w ∉ O.chosenModulusSq.places) : O.genIdele.val w = 1 :=
      genIdele_apply_of_notMem (by rwa [← places_levelModulus_false (c := 2)])
    obtain hw | hw : O.genIdele.val w = 1 ∨ O.genIdele.val (star w) = 1 :=
      (imp_iff_not_or.1 (disjoint_left.1 O.chosenModulusSq.isConjDisjoint_places ·)).imp h_one h_one
    <;> simp_all [idele_inv_apply_and_ne_zero]
  intro a b
  have h_conj : (L.point⁻¹ * j * L.point).val.val - 1 =
      L.point⁻¹.val.val * (j.val.val.val - 1) * L.point.val.val := by simp [mul_sub, sub_mul]
  have h_int (d : n) : star O.genIdele.val * L.point.val.val d b ∈ Ô E := by
    have h_adj := star_mem_Ô (L.mul_inv_mem b d)
    rw [U.inv_val_eq_conjTranspose] at h_adj
    simpa using h_adj
  -- Each term is a product of the three integral factors above.
  have h_sum : ∑ d : n, ∑ c : n,
        O.genIdele.val * L.point⁻¹.val.val a c *
            (star O.genIdele⁻¹.val * (O.genIdele⁻¹.val ^ 2 * (j.val.val.val - 1) c d)) *
          (star O.genIdele.val * L.point.val.val d b) ∈ Ô E :=
    sum_mem fun d _ ↦ sum_mem fun c _ ↦
      mul_mem (mul_mem (L.mul_inv_mem a c) (h_div c d)) (h_int d)
  rw [h_conj]
  simpa [mul_apply, sum_mul, mul_sum, sq, mul_assoc, mul_left_comm, ← Units.coe_star,
    -coe_star_inv] using h_sum

/-- The conjugate by the lattice point is integral. -/
lemma DividedLattice.conj_mem_stdLevel (L : DividedLattice O) (j : stdLevel E n)
    (hj : O.chosenModulusSq.reductionGL j = 1) : L.point⁻¹ * j.val * L.point ∈ stdLevel E n :=
  mem_stdLevel.2 fun a b ↦ by
    simpa [sub_eq_add_neg, add_mem_cancel_right, ite_mem, Matrix.one_apply] using
      mul_mem O.genIntAdele.2 (L.conj_sub_one_integral j hj a b)

/-- The integral conjugate reduces to the identity at each chosen place. -/
lemma DividedLattice.reduceAt_conj (L : DividedLattice O) (j : stdLevel E n)
    (hj : O.chosenModulusSq.reductionGL j = 1) (i : O.ChosenIndex) :
    stdLevel.reduceAt (O.chosenPlace i) ⟨L.point⁻¹ * j.val * L.point, L.conj_mem_stdLevel j hj⟩ = 1 := by
  apply (stdLevel.map_eq_one _).2
  intro a b
  rw [← modulusResidue_reduction (O.levelModulus 1 _) (places_levelModulus_false.ge ⟨i, rfl⟩),
    reduction_levelModulus_eq_zero_iff.2 (by simpa using L.conj_sub_one_integral j hj a b), map_zero]

/-- Restrict the matrix `C` and its inverse `ϖ⁻¹ G` to the chosen places, taking the identity
elsewhere. -/
noncomputable def cutDividedLatticeMatrix (C G : Matrix n n (Ô E))
    (hCG : C * G = O.genIntAdele • 1) : GL n (𝔸f E) :=
  have hC : C.map (Ô E).subtype * O.genIdele⁻¹.1 • G.map (Ô E).subtype = 1 := by
    ext
    simp [← Matrix.map_mul, hCG, apply_ite, -Subring.coe_subtype, Matrix.one_apply]
  cutGL (idem_mul_self O.chosenModulusSq.places) ⟨_, _, hC, mul_eq_one_comm.1 hC⟩

/-- The adelic unitary point of the lattice is `(cᴴ)⁻¹ c`, where `c` is the matrix supported on the
chosen places. -/
noncomputable def dividedLatticeUnitaryPoint (C G : Matrix n n (Ô E))
    (hCG : C * G = O.genIntAdele • 1) : Gf E n :=
  let c := cutDividedLatticeMatrix (O := O) C G hCG
  let e := idem O.chosenModulusSq.places
  have he : e = idem O.chosenModulusSq.places := rfl
  have h_disj : e * star e = 0 := idem_mul_star O.chosenModulusSq.isConjDisjoint_places
  have h_comm : Commute (star c) c := Units.ext <| by
    simp [c, cutDividedLatticeMatrix, cutGL, mul_add, add_mul, smul_smul, h_disj, mul_comm, ← he]
    ac_rfl
  have h_unitary : star (star c⁻¹ * c) * 1 * (star c⁻¹ * c) = 1 := by
    simp [h_comm.inv_right.eq]
  ⟨star c⁻¹ * c, val_inj.2 h_unitary⟩

/-- The entries of the scaled inverse are those of `G` on the chosen places, those of `ϖ Cᴴ`
on their conjugates, and those of `ϖ • 1` elsewhere. -/
private lemma dividedLatticeScaledInverse_apply (C G : Matrix n n (Ô E))
    (hCG : C * G = O.genIntAdele • 1) (a b : n) :
    let e := idem O.chosenModulusSq.places
    O.genIdele * (dividedLatticeUnitaryPoint (O := O) C G hCG)⁻¹.1.1 a b =
      e * G a b + star e * (O.genIdele * star (C b a).1) +
        if a = b then (1 - e - star e) * O.genIdele else 0 := by
  classical
  intro e
  have he : e = idem O.chosenModulusSq.places := rfl
  have h_disj : e * star e = 0 := idem_mul_star O.chosenModulusSq.isConjDisjoint_places
  simp [dividedLatticeUnitaryPoint, cutDividedLatticeMatrix, cutGL, mul_add, add_mul,
    h_disj, mul_left_comm O.genIdele.1, ← mul_assoc (star _), mul_comm (star _), ← he,
    Matrix.one_apply]
  grind

open scoped Classical in
/-- Construct the divided lattice from integral matrices `C` and `G` with `C * G = ϖ • 1`.
The lattice point has matrix `C` at the chosen places, inverse adjoint at their conjugates, and
identity elsewhere. Its scaled inverse is `G` at the chosen places.
See `reducedInverseLattice_spec` for the reduction modulo `ϖ²`. -/
noncomputable def DividedLattice.reducedInverseLattice (C G : Matrix n n (Ô E))
    (hCG : C * G = O.genIntAdele • 1) : DividedLattice O :=
  let γ := dividedLatticeUnitaryPoint (O := O) C G hCG
  have h_support : γ ∈ supportedOn n (Set.range O.chosenPlace) := by
    simp +contextual [atPlace, γ, dividedLatticeUnitaryPoint, cutDividedLatticeMatrix,
      map_evalAt_cutGL, Units.ext_iff, evalAt_star_GL (star_star _), places_levelModulus_false]
  ⟨γ, h_support, fun a b ↦ by
    rw [dividedLatticeScaledInverse_apply (O := O) C G hCG a b]
    simp (maxDischargeDepth := 5) [star_mem_Ô, O.genIntAdele.2, add_mem, mul_mem, sub_mem, ite_mem]⟩

/-- If `C * G = O.genIntAdele • 1`, the lattice `L` constructed from `C` and `G` has
`L.reducedScaledInverse = G.map O.chosenModulusSq.reduction`. -/
lemma DividedLattice.reducedInverseLattice_spec (C G : Matrix n n (Ô E))
    (hCG : C * G = O.genIntAdele • 1) :
    let L := DividedLattice.reducedInverseLattice C G hCG
    L.reducedScaledInverse = G.map O.chosenModulusSq.reduction := by
  classical
  let γ := dividedLatticeUnitaryPoint (O := O) C G hCG
  let e := idem O.chosenModulusSq.places
  have h_disj : e * star e = 0 := idem_mul_star O.chosenModulusSq.isConjDisjoint_places
  refine ext fun a b ↦ reduction_congr _ fun w hw ↦ ?_
  have h_star : star e w = 0 := by
    simpa [e, idem_apply, hw] using congrArg (fun x : 𝔸f E ↦ x w) h_disj
  calc
    _ = (O.genIdele * γ⁻¹.1.1 a b) w := rfl
    _ = (G a b).1 w := by
      rw [dividedLatticeScaledInverse_apply (O := O) C G hCG a b]
      split_ifs <;> simp [h_star, e, hw, -finAdele_star_apply]

/-- The rows of `s`, indexed by `a`, stacked above the rows of `ϖ • 1`, indexed by `N`. With this
matrix `w`, the one equation `w x = w x'` modulo `ϖ²` says that `s x ≡ s x'` modulo `ϖ²` and
`x ≡ x'` modulo `ϖ`. -/
def DividedSplitting.stackOverGenScalar (_ : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing) :
    Matrix (a ⊕ N) N O.chosenModulusSq.ResidueRing :=
  fromRows s (O.genResidue • 1 : Matrix N N O.chosenModulusSq.ResidueRing)

omit [DecidableEq n] [DecidableEq m] [Fintype a] in
/-- Let `V` split the indices `n` as `N ⊕ m`, with the embedding `V.fixedEmb : r ↪ N`, and let `s`
be an `a × N` matrix modulo `ϖ²`. Consider the integral unitary `N × N` matrices whose reduction
fixes the rows `V.stackOverGenScalar s` modulo `ϖ²` and has the columns of the identity off
`V.fixedEmb` modulo `ϖ² Q` (`rowFixingLevel`). Each of them reduces to `1` at every chosen place,
that is, lies in the level `levelOf O.chosenPlace ⊥`. -/
lemma rowFixingLevel_le_levelOf (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing) :
    rowFixingLevel O.toLevelPlaces (V.stackOverGenScalar s) V.fixedEmb ≤
      levelOf O.chosenPlace ⊥ := by
  intro g hg
  obtain ⟨k, -, h_rows, rfl⟩ :=
    (mem_rowFixingLevel_iff O.toLevelPlaces (V.stackOverGenScalar s) V.fixedEmb).1 hg
  -- The lower rows of `V.stackOverGenScalar s` are `genResidue • 1`, and they are fixed by the
  -- reduction of `k`.
  have h_fix :
      O.genResidue • ((O.levelModulus 2).reductionGL k).val.map reduceToChosenModulusSq =
        O.genResidue • inclMatrix O.chosenModulusSq.ResidueRing id := by
    simpa [DividedSplitting.stackOverGenScalar, inclMatrix, -factor_reductionGL] using
      congrArg toRows₂ h_rows
  -- It remains that `k` reduces to `1` at each chosen place.
  refine ⟨k, funext fun i ↦ ext ?_, rfl⟩
  exact (reductionGL_map_modulusResidue ..).symm.trans
    ((O.genResidue_smul_eq_inclMatrix_iff _ id).1 h_fix i)

end

namespace DividedSplitting

/-- The subgroup Γ of GL_r(`O.chosenModulusSq.ResidueRing`) of matrices that are 1 modulo ϖ. It is
defined as the stabiliser of the scalar matrix `O.genResidue • 1` under multiplication. -/
def congruenceGroup (_ : DividedSplitting N m a O z) :
    Subgroup (GL r O.chosenModulusSq.ResidueRing) :=
  MulAction.stabilizer (GL r O.chosenModulusSq.ResidueRing)
    (O.genResidue • 1 : Matrix r r O.chosenModulusSq.ResidueRing)

omit [DecidableEq n] [DecidableEq N] [DecidableEq m] [Fintype a] in
/-- An invertible matrix `A` lies in `V.congruenceGroup` exactly when
`O.genResidue • A = O.genResidue • 1`. Here `O.genResidue` is the class of `ϖ = O.genIdele` modulo
`ϖ²`, so this says that `A` is `1` modulo `ϖ`. -/
lemma mem_congruenceGroup_iff (V : DividedSplitting N m a O z)
    (A : GL r O.chosenModulusSq.ResidueRing) :
    A ∈ V.congruenceGroup ↔ O.genResidue • A.val = O.genResidue • 1 := by
  simp [congruenceGroup, MulAction.mem_stabilizer_iff, Units.smul_def]

omit [DecidableEq n] [DecidableEq N] [DecidableEq m] [Fintype a] in
/-- The lift of an element of the congruence group (the matrices that are `1` modulo `ϖ`) reduces to
`1` at every chosen place. -/
lemma reduceAt_liftMod_congruenceGroup (V : DividedSplitting N m a O z) (Y : V.congruenceGroup)
    (i : O.ChosenIndex) :
    stdLevel.reduceAt (O.placeAt (inl i)) (liftMod Y.val) = 1 := by
  -- The equation `genResidue • Y = genResidue • 1` says that the lift of `Y` is `1` modulo each
  -- chosen place.
  have hY :
      O.genResidue • ((O.levelModulus 2).reductionGL (liftMod Y.val)).val.map
        reduceToChosenModulusSq =
        O.genResidue • inclMatrix O.chosenModulusSq.ResidueRing id := by
    simpa [inclMatrix] using (V.mem_congruenceGroup_iff _).1 Y.2
  exact ext ((reductionGL_map_modulusResidue ..).symm.trans
    ((O.genResidue_smul_eq_inclMatrix_iff _ id).1 hY i))

/-- The two conditions on the blocks of a matrix `x`: its block on `V°` is `(1; 0)` modulo `ϖ²`, and
its block on `V″` lies in `(1; 0) + ϖ L″_s`, where `L″_s` consists of the `u` with `s u ≡ 0` modulo
`ϖ`. Here the `1` of `(1; 0)` stands in the rows `z` of `V°` and in the rows `V.fixedEmb` of `V″`,
which are the rows `O.incl` of `V`. -/
def IsBlockNormalised (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing)
    (x : Matrix n r O.chosenModulusSq.ResidueRing) : Prop :=
  x.submatrix (V.ε ∘ inr) id = inclMatrix O.chosenModulusSq.ResidueRing z ∧
    V.stackOverGenScalar s * x.submatrix (V.ε ∘ inl) id =
      V.stackOverGenScalar s * inclMatrix O.chosenModulusSq.ResidueRing V.fixedEmb

omit [DecidableEq n] [DecidableEq N] [DecidableEq m] [Fintype a] in
/-- A matrix killed by the uniformizer has square zero modulo its square. -/
lemma square_zero_of_genResidue_smul_eq_zero (_ : DividedSplitting N m a O z)
    {Y : Matrix r r O.chosenModulusSq.ResidueRing} (hY : O.genResidue • Y = 0) : Y ^ 2 = 0 := by
  have h_div {i j : r} (x : Ô E) (hx : O.chosenModulusSq.reduction x = Y i j) :
      O.genIdele⁻¹.val * x.val ∈ Ô E := by
    have h_zero : O.chosenModulusSq.reduction (O.genIntAdele * x) = 0 := by
      simpa [DescentPair.genResidue, hx] using congrFun₂ hY i j
    simpa [sq, mul_assoc] using reduction_levelModulus_eq_zero_iff.1 h_zero
  have h_mul (i j k : r) : Y i j * Y j k = 0 := by
    obtain ⟨x, hx⟩ := reduction_surjective O.chosenModulusSq (Y i j)
    obtain ⟨y, hy⟩ := reduction_surjective O.chosenModulusSq (Y j k)
    rw [← hx, ← hy, ← map_mul]
    exact reduction_levelModulus_eq_zero_iff.2
      (by simpa [sq, mul_mul_mul_comm] using mul_mem (h_div x hx) (h_div y hy))
  ext i k
  simp [sq, mul_apply, h_mul]

/-- The unit with value `1 + Y` and inverse `1 - Y`. -/
def congruenceTranslation (V : DividedSplitting N m a O z)
    (Y : Matrix r r O.chosenModulusSq.ResidueRing) (hY : O.genResidue • Y = 0) :
    V.congruenceGroup :=
  let hsq : Y * Y = 0 := (pow_two Y) ▸ V.square_zero_of_genResidue_smul_eq_zero hY
  let u : GL r O.chosenModulusSq.ResidueRing :=
    ⟨1 + Y, 1 - Y, by simp [mul_sub, add_mul, hsq], by simp [sub_mul, mul_add, hsq]⟩
  ⟨u, (V.mem_congruenceGroup_iff _).2 (by simp [u, smul_add, hY])⟩

omit [DecidableEq n] [DecidableEq N] [DecidableEq m] [Fintype a] in
/-- The value of the congruence translation is the identity plus its parameter. -/
lemma congruenceTranslation_val (V : DividedSplitting N m a O z)
    (Y : Matrix r r O.chosenModulusSq.ResidueRing) (hY : O.genResidue • Y = 0) :
    (V.congruenceTranslation Y hY).val.val = 1 + Y := rfl

omit [DecidableEq n] [DecidableEq N] [DecidableEq m] [Fintype a] in
/-- Subtracting the identity from a congruence translation recovers its parameter. -/
lemma congruenceTranslation_sub_one (V : DividedSplitting N m a O z)
    (Y : Matrix r r O.chosenModulusSq.ResidueRing) (hY : O.genResidue • Y = 0) :
    (V.congruenceTranslation Y hY).val.val - 1 = Y := by
  simp [congruenceTranslation_val]

omit [DecidableEq n] [DecidableEq N] [DecidableEq m] [Fintype a] in
/-- The congruence translation has matrix `1 + Y` and inverse matrix `1 - Y`, since `Y ^ 2 = 0`. -/
lemma congruenceTranslation_spec (V : DividedSplitting N m a O z)
    (Y : Matrix r r O.chosenModulusSq.ResidueRing) (hY : O.genResidue • Y = 0) :
    (V.congruenceTranslation Y hY)⁻¹.val.val = 1 - Y := rfl

/-- For the block `B = x.submatrix (V.ε ∘ inr ∘ z) id` that reduces to the identity modulo `ϖ`,
the translation has matrix `1 + (1 - B)` and inverse matrix `B`. -/
def blockNormalizer (V : DividedSplitting N m a O z)
    (x : Matrix n r O.chosenModulusSq.ResidueRing)
    (hx : O.genResidue • (1 - x.submatrix (V.ε ∘ inr ∘ z) id) = 0) : V.congruenceGroup :=
  V.congruenceTranslation (1 - x.submatrix (V.ε ∘ inr ∘ z) id) hx

omit [DecidableEq n] [DecidableEq N] [DecidableEq m] [Fintype a] in
/-- The inverse of the normalizing translation is the block read off the rows `z` of `x`. -/
lemma blockNormalizer_inv_val (V : DividedSplitting N m a O z)
    (x : Matrix n r O.chosenModulusSq.ResidueRing)
    (hx : O.genResidue • (1 - x.submatrix (V.ε ∘ inr ∘ z) id) = 0) :
    (V.blockNormalizer x hx)⁻¹.val.val = x.submatrix (V.ε ∘ inr ∘ z) id := by
  simp only [blockNormalizer, congruenceTranslation_spec, sub_sub_cancel]

/-- With `γ = L.point`, the congruence `γ⁻¹ x ≡ (1; 0)` modulo `ϖ`, written as
`(ϖ γ⁻¹) x ≡ ϖ (1; 0)` modulo `ϖ²`, holds exactly when `x Y` satisfies the conditions on the two
blocks (`IsBlockNormalised`) for some `Y` in the congruence group, and this `Y` is then unique.
These two implications were fields of `IsGlued`. -/
structure HasBlockNormalisation (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing) (L : DividedLattice O) : Prop where
  /-- If `γ⁻¹ x ≡ (1; 0)` modulo `ϖ`, then for exactly one `Y` that is `1` modulo `ϖ` the translate
  `x Y` satisfies the conditions on the two blocks. The former `blockNormalizer_spec`
  expressed these same conditions with the normalizer written out in the result. -/
  existsUnique_isBlockNormalised (x : Matrix n r O.chosenModulusSq.ResidueRing)
    (hx : L.reducedScaledInverse * x = O.genResidue • inclMatrix O.chosenModulusSq.ResidueRing O.incl) :
    ∃! Y : V.congruenceGroup, V.IsBlockNormalised s (x * Y.val.val)
  /-- Conversely, a matrix with such a translate satisfies the congruence. -/
  mul_eq_of_isBlockNormalised (x : Matrix n r O.chosenModulusSq.ResidueRing) (Y : V.congruenceGroup)
    (hY : V.IsBlockNormalised s
      (x * ((Y : GL r O.chosenModulusSq.ResidueRing) : Matrix r r O.chosenModulusSq.ResidueRing))) :
    L.reducedScaledInverse * x = O.genResidue • inclMatrix O.chosenModulusSq.ResidueRing O.incl

/-- A lattice glued for `s` has block normalisation and a change of basis on `V″` such that
`γ⁻¹` is integral at the chosen places on the columns outside `V.dividedEmb`. -/
structure IsGlued (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing) (L : DividedLattice O) : Prop
    extends V.HasBlockNormalisation s L where
  /-- A column operation killing the specified columns of `ϖ γ⁻¹` in `V″` modulo `ϖ`. -/
  exists_cols_eq_zero : ∃ K : GL N O.chosenModulusSq.ResidueRing,
    L.ColumnsKilledOutside (V.ε ∘ inl) (univ.map V.dividedEmb) K

open scoped Classical in
omit [Fintype a] in
/-- Under `HasBlockNormalisation`, the congruence `(ϖ γ⁻¹) x ≡ ϖ • inclMatrix _ O.incl` modulo
`ϖ²` holds exactly when `x Y` is block normalised for some `Y` in `V.congruenceGroup`, and this `Y`
is unique. So the indicator of the congruence is the sum over `Y` of the indicators that `x Y` is
block normalised. Formerly `IsGlued.indicator_eq_sum`. -/
lemma HasBlockNormalisation.indicator_eq_sum {V : DividedSplitting N m a O z}
    {s : Matrix a N O.chosenModulusSq.ResidueRing} {L : DividedLattice O}
    (hL : V.HasBlockNormalisation s L)
    (x : Matrix n r O.chosenModulusSq.ResidueRing) (c : ℂ) :
    (if L.reducedScaledInverse * x = O.genResidue • inclMatrix O.chosenModulusSq.ResidueRing O.incl then c
      else 0) =
      ∑ Y : V.congruenceGroup,
        if V.IsBlockNormalised s (x * ((Y : GL r O.chosenModulusSq.ResidueRing) :
          Matrix r r O.chosenModulusSq.ResidueRing))
        then c else 0 := by
  split_ifs with hx
  · -- Exactly one `Y` contributes to the sum.
    obtain ⟨Y, hY, h_unique⟩ := hL.existsUnique_isBlockNormalised x hx
    rw [Fintype.sum_eq_single Y fun Y' h_ne ↦ ite_eq_right (mt (h_unique Y') h_ne), ite_eq_left hY]
  · -- No `Y` contributes to the sum.
    rw [sum_eq_zero fun Y _ ↦ ite_eq_right (mt (hL.mul_eq_of_isBlockNormalised x Y) hx)]

/-! ### Product forms -/

/-- For a pair `h = (h.1, h.2)` of points on `V″` and `V°` and a vector `y` of weight `O.colsPlus`
on `V″`, the linear map sending a vector `η` of weight `O.colsMinus` on `V°` to the form on `V` that
is supported on the class of `U.block V.ε h * γ`, the block diagonal point of `h` times the matrix
of the lattice `L`. Its value there (`classForm`) is the product `cartanProduct V.ε 1 y η` of `y`
and `η`, moved by the identity. -/
def productForm (V : DividedSplitting N m a O z) (L : DividedLattice O) (h : Gf E N × Gf E m)
    (y : WeylIndex N O.colsPlus → ℂ) :
    (WeylIndex m O.colsMinus → ℂ) →ₗ[ℂ] O.FormV :=
  classForm O (U.block V.ε h * L.point) ∘ₗ cartanProduct V.ε 1 y

omit [Fintype a] in
/-- The product form is the class form of the Cartan product at the translated block point. -/
lemma productForm_apply (V : DividedSplitting N m a O z) (L : DividedLattice O)
    (h : Gf E N × Gf E m) (y : WeylIndex N O.colsPlus → ℂ) (η : WeylIndex m O.colsMinus → ℂ) :
    V.productForm L h y η = classForm O (U.block V.ε h * L.point) (cartanProduct V.ε 1 y η) :=
  rfl

end DividedSplitting

end GluedForms

end ThetaLift.Rows

end
