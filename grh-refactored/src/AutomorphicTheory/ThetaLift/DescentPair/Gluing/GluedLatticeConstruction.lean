module

public import AutomorphicTheory.ThetaLift.DescentPair.Gluing.GluedLattices
public import Foundations.LinearAlgebra.General.LinearAlgebra.HermiteAlgorithm

/-!
# Construction of glued lattices

The rows of the residual matrix `s` and the scalar rows `ϖ • 1` give a
Hermite factorisation. Its divisor supplies the blocks of the integral
matrix `ϖ γ⁻¹` for the glued lattice. The construction also gives the
block normalisation and the column operation used in the gauge bound.

## Relation to the literature

Source: undetermined. The construction uses Hermite factorisation over the
integral finite adeles and column operations over the residue ring.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ThetaLift

open Exchange

noncomputable section

namespace ThetaLift.Rows
open AutomorphicForm.Rows MatrixAlgebra.Rows ThetaLift.Rows UnitaryGroups.Rows Weil.Rows

open Matrix Sum Set Finset Gf Units Modulus

variable {E r n N m a : Type} [Field E] [CMType E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] [Fintype N] [DecidableEq N] [Fintype m] [DecidableEq m] [Fintype a]
  {O : DescentPair E r n} {z : r ↪ m}

namespace DividedSplitting

variable (O z) in
/-- The matrix with the blocks `D`, `-D ι_e ι_zᵀ`, `0` and the diagonal matrix that is `ϖ` on the
range of `z` and `1` elsewhere, where `ι_e` and `ι_z` are the inclusion matrices (`inclMatrix`) of
`e` and `z`. For suitable `D` and `e` it is `ϖ γ⁻¹` at the chosen places, up to the order of the
rows, for the lattice of `exists_isGlued`. -/
def glueMatrix (e : r ↪ N) (D : Matrix N N (Ô E)) : Matrix (N ⊕ m) (N ⊕ m) (Ô E) :=
  fromBlocks D (-D.submatrix id e * (inclMatrix (Ô E) z)ᵀ) 0
    (.diagonal fun i ↦ if i ∈ range z then O.genIntAdele else 1)

omit [DecidableEq n] [Fintype a] in
/-- Let `V.ε : N ⊕ m ≃ n` split the indices, let `ϖ` generate the product of the chosen places, with
class `O.genResidue` modulo `ϖ²`, and let `w = V.stackOverGenScalar s` be `s` stacked above `ϖ • 1`.
Write `ι_e` for the inclusion matrix of `e`, whose `j`-th column is the basis vector `e j`. A matrix
`x` modulo `ϖ²` is block normalised if its rows in `m` form `ι_z` and its rows `u` in `N` satisfy
`w u = w ι_e`, for `e = V.fixedEmb : r ↪ N`. Let the integral matrix `D` impose the same equations
as `w` modulo `ϖ²`, and let `glueMatrix` have the blocks `D`, `-D ι_e ι_zᵀ`, `0` and the diagonal
matrix that is `ϖ` on the range of `z` and `1` elsewhere. Then `x` is block normalised if and only
if its rows `z` in `m` form the identity matrix and `glueMatrix` takes `x` to `ϖ ι_{inr ∘ z}`. -/
lemma isBlockNormalised_iff (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing) {D : Matrix N N (Ô E)}
    (h_rows : ∀ X Y : Matrix N r O.chosenModulusSq.ResidueRing,
      V.stackOverGenScalar s * X = V.stackOverGenScalar s * Y ↔
        D.map O.chosenModulusSq.reduction * X = D.map O.chosenModulusSq.reduction * Y)
    (x : Matrix n r O.chosenModulusSq.ResidueRing) :
    V.IsBlockNormalised s x ↔ x.submatrix (V.ε ∘ inr ∘ z) id = 1 ∧
      (glueMatrix O z V.fixedEmb D).map O.chosenModulusSq.reduction * x.submatrix V.ε id =
        O.genResidue • inclMatrix O.chosenModulusSq.ResidueRing (inr ∘ z) := by
  -- Read the last equation by blocks: the rows of `V″` give the condition with `D`, and the rows
  -- of `V°` say that the block on `V°` is the inclusion of `z`.
  let X : Matrix N r O.chosenModulusSq.ResidueRing := x.submatrix (V.ε ∘ inl) id
  let X' : Matrix m r O.chosenModulusSq.ResidueRing := x.submatrix (V.ε ∘ inr) id
  let D' : Matrix N N O.chosenModulusSq.ResidueRing := D.map O.chosenModulusSq.reduction
  let Δ : Matrix m m O.chosenModulusSq.ResidueRing :=
    .diagonal fun i ↦ if i ∈ range z then O.genResidue else 1
  have h_split :
      (glueMatrix O z V.fixedEmb D).map O.chosenModulusSq.reduction * x.submatrix V.ε id =
          O.genResidue • inclMatrix O.chosenModulusSq.ResidueRing (inr ∘ z) ↔
        D' * X = D'.submatrix id V.fixedEmb * X'.submatrix z id ∧
          Δ * X' = O.genResidue • inclMatrix O.chosenModulusSq.ResidueRing z := by
    simp [glueMatrix, DescentPair.genResidue, D', X, X', Δ, inclMatrix, apply_ite O.chosenModulusSq.reduction,
      diagonal_apply, sum_mul, sum_comm (γ := m), add_neg_eq_zero,
      ← ext_iff, Matrix.mul_apply, Matrix.one_apply]
  have h_diag_mul_eq_iff (h_top : X'.submatrix z id = 1) :
      Δ * X' = O.genResidue • inclMatrix O.chosenModulusSq.ResidueRing z ↔
        X' = inclMatrix O.chosenModulusSq.ResidueRing z := by
    simp only [← ext_iff, Δ, X', diagonal_mul, inclMatrix, Matrix.smul_apply, submatrix_apply,
      id_eq, Function.comp_apply, _root_.smul_eq_mul, mul_ite, mul_one, mul_zero,
      Matrix.one_apply] at h_top ⊢
    grind
  rw [IsBlockNormalised, h_rows, mul_inclMatrix, h_split]
  constructor
  · rintro ⟨h_m : X' = inclMatrix O.chosenModulusSq.ResidueRing z, h_N⟩
    have h_top : X'.submatrix z id = 1 := by
      simp [h_m, inclMatrix]
    exact ⟨h_top, by rwa [h_top, Matrix.mul_one], (h_diag_mul_eq_iff h_top).2 h_m⟩
  · rintro ⟨h_top : X'.submatrix z id = 1, h_N, h_m⟩
    exact ⟨(h_diag_mul_eq_iff h_top).1 h_m, by rwa [h_top, Matrix.mul_one] at h_N⟩

omit [Fintype a] in
/-- Let `ϖ` generate the product of the chosen places, with class `O.genResidue` modulo `ϖ²`, and
let `L.reducedScaledInverse` be `ϖ γ⁻¹` modulo `ϖ²` for the point `γ` of the lattice `L`. Suppose that it
is the reduction of an integral matrix `G` whose rows are ordered by `ε'` and whose columns are
ordered by the splitting `V.ε : N ⊕ m ≃ n`, where `ε'` takes the indices `z : r ↪ m` to the indices
`O.incl : r ↪ n`. Then `(ϖ γ⁻¹) x` is `ϖ` times the inclusion matrix of `O.incl` if and only if `G`
takes `x`, with its rows ordered by `V.ε`, to `ϖ` times the inclusion matrix of `inr ∘ z`. -/
lemma reducedInverse_mul_eq_iff (V : DividedSplitting N m a O z) {L : DividedLattice O}
    {G : Matrix (N ⊕ m) (N ⊕ m) (Ô E)} {ε' : N ⊕ m ≃ n}
    (hε' : ∀ i : r, ε' (inr (z i)) = O.incl i)
    (hL : L.reducedScaledInverse = (reindex ε' V.ε G).map O.chosenModulusSq.reduction)
    (x : Matrix n r O.chosenModulusSq.ResidueRing) :
    L.reducedScaledInverse * x = O.genResidue • inclMatrix O.chosenModulusSq.ResidueRing O.incl ↔
      G.map O.chosenModulusSq.reduction * x.submatrix V.ε id =
        O.genResidue • inclMatrix O.chosenModulusSq.ResidueRing (inr ∘ z) := by
  rw [hL, ← (reindex ε'.symm (.refl r)).injective.eq_iff]
  have h_reindex_mul :
      reindex ε'.symm (.refl r) ((reindex ε' V.ε G).map O.chosenModulusSq.reduction * x) =
      G.map O.chosenModulusSq.reduction * x.submatrix V.ε id := by
    ext i j
    simp [mul_apply, ← V.ε.sum_comp]
  have h_reindex_incl : reindex ε'.symm (.refl r)
      (O.genResidue • inclMatrix O.chosenModulusSq.ResidueRing O.incl) =
        O.genResidue • inclMatrix O.chosenModulusSq.ResidueRing (inr ∘ z) := by
    ext i j
    simp [← hε', Matrix.one_apply]
  rw [h_reindex_mul, h_reindex_incl]

omit [DecidableEq n] [DecidableEq N] [DecidableEq m] [Fintype a] in
/-- Right multiplication by an element of the congruence group, whose elements fix `ϖ • 1`, does not
change whether a matrix equals `ϖ B` modulo `ϖ²`. -/
lemma mul_congruenceGroup_eq_smul_iff (V : DividedSplitting N m a O z)
    (A B : Matrix n r O.chosenModulusSq.ResidueRing) (Y : V.congruenceGroup) :
    A * Y.val.val = O.genResidue • B ↔ A = O.genResidue • B := by
  have hY : O.genResidue • Y.val.val = O.genResidue • 1 := (V.mem_congruenceGroup_iff _).1 Y.2
  have h_fix : O.genResidue • B * Y.val.val = O.genResidue • B := by
    rw [smul_mul, ← Matrix.mul_smul, hY, Matrix.mul_smul, Matrix.mul_one]
  nth_rw 1 [← h_fix]
  exact Matrix.mul_left_inj_of_invertible (m := n) Y.val.val

omit [Fintype a] in
/-- Let `V.ε : N ⊕ m ≃ n` split the indices, let `ϖ` generate the product of the chosen places, and
let the integral matrix `D` impose modulo `ϖ²` the same equations as `w = V.stackOverGenScalar s`,
which is `s` stacked above `ϖ • 1`. Write `ι_e` for the inclusion matrix of `e`. Suppose that
`L.reducedScaledInverse`, the matrix `ϖ γ⁻¹` modulo `ϖ²` for the point `γ` of `L`, is `glueMatrix`, with
rows ordered by an `ε'` taking `z` to `O.incl`. Let `Y` be invertible and `1` modulo `ϖ`. Then `x Y`
is block normalised if and only if the rows `z` of `x` in `m` form `Y⁻¹` and
`(ϖ γ⁻¹) x ≡ ϖ ι_{O.incl}` modulo `ϖ²`. -/
lemma isBlockNormalised_mul_iff (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing) {L : DividedLattice O} {D : Matrix N N (Ô E)}
    {ε' : N ⊕ m ≃ n} (hε' : ∀ i : r, ε' (inr (z i)) = O.incl i)
    (hL : L.reducedScaledInverse =
      (reindex ε' V.ε (glueMatrix O z V.fixedEmb D)).map O.chosenModulusSq.reduction)
    (h_rows : ∀ X Y : Matrix N r O.chosenModulusSq.ResidueRing,
      V.stackOverGenScalar s * X = V.stackOverGenScalar s * Y ↔
        D.map O.chosenModulusSq.reduction * X = D.map O.chosenModulusSq.reduction * Y)
    (x : Matrix n r O.chosenModulusSq.ResidueRing) (Y : V.congruenceGroup) :
    V.IsBlockNormalised s (x * Y.val.val) ↔
      x.submatrix (V.ε ∘ inr ∘ z) id = Y⁻¹.val.val ∧
        L.reducedScaledInverse * x = O.genResidue • inclMatrix O.chosenModulusSq.ResidueRing O.incl := by
  -- The rows `z` of `x` form `Y⁻¹` exactly when those of `x Y` form `1`, and right multiplication
  -- by `Y` does not change the congruence.
  have h_top : x.submatrix (V.ε ∘ inr ∘ z) id = Y⁻¹.val.val ↔
      (x * Y.val.val).submatrix (V.ε ∘ inr ∘ z) id = 1 := Y.val.mul_eq_one_iff_eq_inv.symm
  rw [h_top, V.isBlockNormalised_iff s h_rows, ← V.reducedInverse_mul_eq_iff hε' hL,
    ← Matrix.mul_assoc, V.mul_congruenceGroup_eq_smul_iff]

open scoped Classical in
/-- The frame is the first output of `hermiteOfOrder` on `fromRows t (O.genIntAdele • 1)`,
with the rows of `t` ordered first. -/
def stackOverGenScalarFrame (rows : List a) (cols : List N) (t : Matrix a N (Ô E)) :
    GL (a ⊕ N) (Ô E) :=
  ((ValuationPairOps.finAdele (E := E)).top.hermiteOfOrder (rows.map Sum.inl ++ cols.map Sum.inr)
    cols .inr (fromRows t (O.genIntAdele • 1 : Matrix N N (Ô E))) 0).1

open scoped Classical in
/-- The divisor is the second output of the same ordered Hermite factorization of
`fromRows t (O.genIntAdele • 1)`. -/
def stackOverGenScalarDivisor (rows : List a) (cols : List N) (t : Matrix a N (Ô E)) :
    Matrix N N (Ô E) :=
  ((ValuationPairOps.finAdele (E := E)).top.hermiteOfOrder (rows.map Sum.inl ++ cols.map Sum.inr)
    cols .inr (fromRows t (O.genIntAdele • 1 : Matrix N N (Ô E))) 0).2

open scoped Classical in
/-- The cofactor is `K.val.toBlocks₂₂` for the Hermite frame `K`. Multiplying it by the divisor
gives the scalar generator on the lower block. -/
def stackOverGenScalarCofactor (rows : List a) (cols : List N) (t : Matrix a N (Ô E)) :
    Matrix N N (Ô E) :=
  (stackOverGenScalarFrame (O := O) rows cols t).val.toBlocks₂₂

open scoped Classical in
/-- The column map is `(K.val.submatrix id inr).map O.chosenModulusSq.reduction`,
where `K` is the Hermite frame. -/
def stackOverGenScalarColumnMap (rows : List a) (cols : List N) (t : Matrix a N (Ô E)) :
    Matrix (a ⊕ N) N O.chosenModulusSq.ResidueRing :=
  ((stackOverGenScalarFrame (O := O) rows cols t).val.submatrix id inr).map
    O.chosenModulusSq.reduction

open scoped Classical in
/-- The row map is `(K⁻¹.val.submatrix inr id).map O.chosenModulusSq.reduction`,
where `K` is the Hermite frame. -/
def stackOverGenScalarRowMap (rows : List a) (cols : List N) (t : Matrix a N (Ô E)) :
    Matrix N (a ⊕ N) O.chosenModulusSq.ResidueRing :=
  ((stackOverGenScalarFrame (O := O) rows cols t)⁻¹.val.submatrix inr id).map
    O.chosenModulusSq.reduction

open scoped Classical in
omit [DecidableEq n] [DecidableEq m] in
/-- The Hermite cofactor `B` and divisor `H` satisfy `B * H = O.genIntAdele • 1`. Modulo `ϖ²`, the
column map sends the reduced divisor to the reduced stack and the row map sends it back. -/
lemma stackOverGenScalarFactors_spec (V : DividedSplitting N m a O z)
    (rows : List a) (cols : List N) (hr : ∀ i, i ∈ rows) (hc : ∀ i, i ∈ cols)
    (hn : cols.Nodup) (t : Matrix a N (Ô E)) :
    let B := stackOverGenScalarCofactor (O := O) rows cols t
    let D := stackOverGenScalarDivisor (O := O) rows cols t
    let s := t.map O.chosenModulusSq.reduction
    B * D = O.genIntAdele • 1 ∧
      V.stackOverGenScalar s =
        stackOverGenScalarColumnMap (O := O) rows cols t * D.map O.chosenModulusSq.reduction ∧
      D.map O.chosenModulusSq.reduction =
        stackOverGenScalarRowMap (O := O) rows cols t * V.stackOverGenScalar s := by
  let split := (ValuationPairOps.finAdele (E := E)).top
  have h_order : ∀ i : a ⊕ N, i ∈ rows.map Sum.inl ++ cols.map Sum.inr := by
    rintro (i | i) <;> simp [hr, hc]
  obtain ⟨-, -, hP, hQ⟩ :=
    split.hermiteOfOrder_spec _ cols h_order hc hn (.inr : N ↪ a ⊕ N)
      (fromRows t (O.genIntAdele • 1 : Matrix N N (Ô E))) 0
  dsimp only [stackOverGenScalarCofactor, stackOverGenScalarDivisor, stackOverGenScalarColumnMap,
    stackOverGenScalarRowMap, stackOverGenScalarFrame]
  -- Reduction takes `t` stacked over `ϖ` to the matrix `V.stackOverGenScalar s`.
  have h_stack : (fromRows t (O.genIntAdele • 1 : Matrix N N (Ô E))).map
      O.chosenModulusSq.reduction = V.stackOverGenScalar (t.map O.chosenModulusSq.reduction) := by
    simp [stackOverGenScalar, DescentPair.genResidue, map_smul', fromRows_map]
  refine ⟨(congrArg toRows₂ hP).symm, ?_, ?_⟩
  · rw [← h_stack, ← Matrix.map_mul]
    exact congrArg (fun X ↦ X.map O.chosenModulusSq.reduction) hP
  · rw [← h_stack, ← Matrix.map_mul]
    exact (congrArg (fun X ↦ X.map O.chosenModulusSq.reduction) hQ).symm

open scoped Classical in
/-- Clear the columns of the top block outside the divided embedding by residue-ring
operations with the supplied enumeration. -/
def clearStackOverGenScalar (V : DividedSplitting N m a O z)
    (entries : List O.chosenModulusSq.ResidueRing) (h_entries : ∀ i, i ∈ entries)
    (rows : List N) (cols : List a) (s : Matrix a N O.chosenModulusSq.ResidueRing) :
    GL N O.chosenModulusSq.ResidueRing :=
  (ValuationPairOps.residueRingOfOrder O.chosenModulusSq entries h_entries).clearColsOfOrder
    rows cols s V.dividedEmb

open scoped Classical in
omit [DecidableEq n] [DecidableEq m] [Fintype a] in
/-- The cleared columns are killed by multiplication by the generator. -/
lemma clearStackOverGenScalar_spec (V : DividedSplitting N m a O z)
    (entries : List O.chosenModulusSq.ResidueRing) (h_entries : ∀ i, i ∈ entries)
    (rows : List N) (cols : List a) (hr : ∀ i, i ∈ rows) (hc : ∀ i, i ∈ cols)
    (hn : cols.Nodup) (s : Matrix a N O.chosenModulusSq.ResidueRing) :
    let K := V.clearStackOverGenScalar entries h_entries rows cols s
    ∀ i : a ⊕ N, ∀ y ∉ range V.dividedEmb,
      O.genResidue * (V.stackOverGenScalar s * K.val) i y = 0 := by
  let : Finite a := Set.finite_univ_iff.mp (cols.finite_toSet.subset fun i _ ↦ hc i)
  let split := ValuationPairOps.residueRingOfOrder O.chosenModulusSq entries h_entries
  let K := split.clearColsOfOrder rows cols s V.dividedEmb
  have hK : ∀ (i : a) (y : N), y ∉ range V.dividedEmb → (s * K.val) i y = 0 :=
    (split.clearColsOfOrder_spec rows cols hr hc hn s V.dividedEmb).2
  change ∀ i : a ⊕ N, ∀ y ∉ range V.dividedEmb,
    O.genResidue * (V.stackOverGenScalar s * K.val) i y = 0
  have h_sq : O.genResidue * O.genResidue = 0 := by
    simp [DescentPair.genResidue, ← map_mul, reduction_levelModulus_eq_zero_iff, sq, mul_assoc]
  intro i y hy
  cases i with
  | inl i => simp [stackOverGenScalar, hK i y hy]
  | inr i => simp [stackOverGenScalar, ← mul_assoc, h_sq]

open scoped Classical in
omit [DecidableEq n] [Fintype a] in
/-- The gluing change matrix has blocks `B`, `ι_e ι_zᵀ`, `0` and a diagonal block that is
`1` on the range of `z` and `ϖ` elsewhere. Here `e = V.fixedEmb`, `ι_e` and `ι_z` are the
inclusion matrices, and `ϖ = O.genIntAdele` generates the product of the chosen places.
If `B D = ϖ • 1`, then `gluingChangeMatrix_spec` gives its product with `glueMatrix O z e D`. -/
noncomputable def gluingChangeMatrix (V : DividedSplitting N m a O z) (B : Matrix N N (Ô E)) :
    Matrix (N ⊕ m) (N ⊕ m) (Ô E) :=
  fromBlocks B (inclMatrix (Ô E) V.fixedEmb * (inclMatrix (Ô E) z)ᵀ) 0
    (.diagonal fun i ↦ if i ∈ range z then 1 else O.genIntAdele)

omit [DecidableEq n] [Fintype a] in
/-- Multiplying the gluing matrix by the change matrix gives the generator times the identity. -/
lemma gluingChangeMatrix_spec (V : DividedSplitting N m a O z) {B D : Matrix N N (Ô E)}
    (hBD : B * D = O.genIntAdele • 1) :
    let C := V.gluingChangeMatrix B
    C * glueMatrix O z V.fixedEmb D = O.genIntAdele • 1 := by
  classical
  -- `C` has the blocks `B`, `ι_e ι_zᵀ`, `0` and the diagonal matrix with `ϖ` off the range of `z`.
  dsimp only [gluingChangeMatrix]
  -- Only the top right block needs an argument: the rows `z` of the diagonal block of
  -- `glueMatrix` are `ϖ` times those of `1`.
  have h_diag :
      inclMatrix (Ô E) V.fixedEmb *
          (Matrix.diagonal fun i : m ↦ if ∃ y : r, z y = i then O.genIntAdele else 1).submatrix
            z id =
        O.genIntAdele • (inclMatrix (Ô E) V.fixedEmb * (inclMatrix (Ô E) z)ᵀ) := by
    rw [← Matrix.mul_smul]
    congr 1
    ext i j
    simp [diagonal_apply, Matrix.one_apply, eq_comm]
  rw [glueMatrix, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul, fromBlocks_inj]
  refine ⟨by simp [hBD], ?_, by simp, ?_⟩
  · rw [Matrix.mul_assoc _ _ᵀ, inclMatrix_transpose_mul]
    simp [← mul_inclMatrix, ← B.mul_assoc, hBD, h_diag]
  · ext i j
    by_cases i ∈ Set.range z <;> simp_all [diagonal_apply, Matrix.one_apply]

/-- Construct the lattice from the Hermite factors in the supplied basis order. This is the
lattice expression formerly inside `exists_isGlued`. -/
def gluedLatticeFromFactors (V : DividedSplitting N m a O z)
    {B D : Matrix N N (Ô E)} (hBD : B * D = O.genIntAdele • 1)
    (ε' : N ⊕ m ≃ n) : DividedLattice O :=
  DividedLattice.reducedInverseLattice
    (reindex V.ε ε' (V.gluingChangeMatrix B))
    (reindex ε' V.ε (glueMatrix O z V.fixedEmb D)) (by
      simp [V.gluingChangeMatrix_spec hBD, submatrix_smul])

/-- The lattice from the Hermite factors satisfies the gluing conditions for the residue matrix
of the lift. This is the specification from `exists_isGlued` with the lift, orders and basis
permutation supplied. -/
lemma isGlued_gluedLatticeFromFactors (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing) (t : Matrix a N (Ô E))
    (ht : t.map O.chosenModulusSq.reduction = s)
    (rows : List a) (cols : List N) (hr : ∀ i, i ∈ rows) (hc : ∀ i, i ∈ cols)
    (hnr : rows.Nodup) (hn : cols.Nodup)
    (entries : List O.chosenModulusSq.ResidueRing) (h_entries : ∀ i, i ∈ entries)
    (ε' : N ⊕ m ≃ n) (hε' : ∀ i : r, ε' (inr (z i)) = O.incl i) :
    V.IsGlued s (V.gluedLatticeFromFactors
      (V.stackOverGenScalarFactors_spec rows cols hr hc hn t).1 ε') := by
  classical
  let D := stackOverGenScalarDivisor (O := O) rows cols t
  obtain ⟨-, hP, hQ⟩ := V.stackOverGenScalarFactors_spec rows cols hr hc hn t
  rw [ht] at hP hQ
  have h_rows (X Y : Matrix N r O.chosenModulusSq.ResidueRing) :
      V.stackOverGenScalar s * X = V.stackOverGenScalar s * Y ↔
        D.map O.chosenModulusSq.reduction * X = D.map O.chosenModulusSq.reduction * Y :=
    ⟨fun h ↦ by rw [hQ, Matrix.mul_assoc, h, Matrix.mul_assoc],
      fun h ↦ by rw [hP, Matrix.mul_assoc, h, Matrix.mul_assoc]⟩
  let G : Matrix (N ⊕ m) (N ⊕ m) (Ô E) := glueMatrix O z V.fixedEmb D
  let L := V.gluedLatticeFromFactors
    (V.stackOverGenScalarFactors_spec rows cols hr hc hn t).1 ε'
  have hL : (V.gluedLatticeFromFactors
      (V.stackOverGenScalarFactors_spec rows cols hr hc hn t).1 ε').reducedScaledInverse =
      (reindex ε' V.ε G).map O.chosenModulusSq.reduction :=
    DividedLattice.reducedInverseLattice_spec _ _ _
  have h_blockNormalised_iff (x : Matrix n r O.chosenModulusSq.ResidueRing)
      (Y : V.congruenceGroup) :
      V.IsBlockNormalised s (x * Y.val.val) ↔
        x.submatrix (V.ε ∘ inr ∘ z) id = Y⁻¹.val.val ∧
          L.reducedScaledInverse * x = O.genResidue • inclMatrix O.chosenModulusSq.ResidueRing O.incl :=
    V.isBlockNormalised_mul_iff s hε' hL h_rows x Y
  refine
    { existsUnique_isBlockNormalised := fun x hx ↦ ?_
      mul_eq_of_isBlockNormalised := fun x Y hY ↦ ((h_blockNormalised_iff x Y).1 hY).2
      exists_cols_eq_zero := ?_ }
  · -- The rows `z` show that the top block of `x` on `V°` is `1` modulo `ϖ`; `Y` is its inverse,
    -- and this determines it.
    have h_one : O.genResidue • (1 - x.submatrix (V.ε ∘ inr ∘ z) id) = 0 := by
      ext i j
      simpa [G, glueMatrix, DescentPair.genResidue, apply_ite, mul_apply, diagonal_apply, mul_sub,
        Matrix.one_apply, sub_eq_zero] using
        congrFun₂ ((V.reducedInverse_mul_eq_iff hε' hL x).1 hx).symm (inr (z i)) j
    let Y := V.blockNormalizer x h_one
    have hY : Y⁻¹.val.val = x.submatrix (V.ε ∘ inr ∘ z) id :=
      V.blockNormalizer_inv_val x h_one
    refine ⟨Y, (h_blockNormalised_iff x Y).2 ⟨hY.symm, hx⟩,
      fun Y' hY' ↦ inv_injective (Subtype.ext (Units.ext ?_))⟩
    rw [hY, ((h_blockNormalised_iff x Y').1 hY').1]
  · -- The columns of `glueMatrix` in `V″` are `(D; 0)`, and `D` is a left multiple of the stacked
    -- rows.
    let K := V.clearStackOverGenScalar entries h_entries cols rows s
    have hK (i : a ⊕ N) (y : N) (hy : y ∉ range V.dividedEmb) :
        O.genResidue * (V.stackOverGenScalar s * K.val) i y = 0 :=
      V.clearStackOverGenScalar_spec entries h_entries cols rows hc hr hnr s i y hy
    have h_cols (x y : N) (hy : y ∉ range V.dividedEmb) :
        O.genResidue * (D.map O.chosenModulusSq.reduction * K.val) x y = 0 := by
      rw [hQ, Matrix.mul_assoc, mul_apply]
      simp [mul_add, mul_sum, mul_left_comm O.genResidue, hK _ y hy]
    refine ⟨K, ?_⟩
    simpa [DividedLattice.ColumnsKilledOutside, hL, G, glueMatrix,
      ← submatrix_map, ε'.surjective.forall, mul_apply, -map_apply,
      fromBlocks_map] using h_cols

/-- Construct a glued lattice when a basis order placing the indicated rows first is supplied. -/
lemma exists_isGlued_of_basisOrder (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing)
    (ε' : N ⊕ m ≃ n) (hε' : ∀ i : r, ε' (inr (z i)) = O.incl i) :
    ∃ L : DividedLattice O, V.IsGlued s L := by
  classical
  obtain ⟨t, ht⟩ : ∃ t : Matrix a N (Ô E), t.map O.chosenModulusSq.reduction = s :=
    ((reduction_surjective O.chosenModulusSq).comp_left.comp_left) s
  obtain ⟨rows, hnr, hr⟩ := ValuationPairOps.exists_fullOrder a
  obtain ⟨cols, hn, hc⟩ := ValuationPairOps.exists_fullOrder N
  obtain ⟨entries, -, h_entries⟩ := ValuationPairOps.exists_fullOrder O.chosenModulusSq.ResidueRing
  exact ⟨_, V.isGlued_gluedLatticeFromFactors s t ht rows cols hr hc hnr hn entries h_entries ε' hε'⟩

/-- Let `V.ε : N ⊕ m ≃ n` split the indices, let `ϖ` generate the product of the chosen places of
`O`, and write `ι_e` for the inclusion matrix of `e`. For every `a × N` matrix `s` modulo `ϖ²` there
is a divided lattice `L` (a unitary point `γ` at the chosen places with `ϖ γ⁻¹` integral) that is
glued for `s`. This means two things. First, an `n × r` matrix `x` modulo `ϖ²` satisfies
`(ϖ γ⁻¹) x ≡ ϖ ι_{O.incl}` if and only if `x Y` is block normalised for some invertible `Y ≡ 1`
modulo `ϖ`, and this `Y` is unique. Block normalised means that the rows in `m` form `ι_z` and the
rows `u` in `N` have `s u ≡ s ι_e` modulo `ϖ²` and `u ≡ ι_e` modulo `ϖ`, for `e = V.fixedEmb`.
Second, for some invertible `N × N` matrix `K`, the columns of `ϖ γ⁻¹` in `N`, multiplied by `K` on
the right, vanish modulo `ϖ` outside the range of `V.dividedEmb : a ↪ N`. -/
lemma exists_isGlued (V : DividedSplitting N m a O z)
    (s : Matrix a N O.chosenModulusSq.ResidueRing) :
    ∃ L : DividedLattice O, V.IsGlued s L := by
  classical
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (f := V.ε ∘ inr ∘ z) (g := O.incl)
    (V.ε.injective.comp (inr_injective.comp z.injective)) O.incl.injective
  exact V.exists_isGlued_of_basisOrder s (V.ε.trans σ) hσ

end DividedSplitting

end ThetaLift.Rows

end
