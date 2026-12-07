module

public import KeyTheorems.PoincareMap.RemainingTerms.TermLattices.TermAndPairLattices
public import NumberTheory.NumberFields.NumberTheory.General.AdelicRepresentatives
public import Representations.UnitaryGroups.Adelic.HermitianIsometries.WittTheorem

/-!
# Matrices and lattice indices over the finite adeles

Rational solutions approximate adelic solutions. For integral
matrices the column lattice and its saturation have index formulas
in terms of determinants.

## Relation to the literature

Source: undetermined. General facts on matrices and lattice indices over the finite adeles; no
reference is recorded here.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open PoincareMap

namespace PoincareMap.BesselSeriesData

open PoincareMap.Filling MatrixAlgebra.Filling NumberFields.Filling UnitaryGroups.Filling

open NumberField Matrix Module Fintype ENNReal Pointwise

variable {E : Type} [Field E] [CMType E]

/-! ## Matrices and lattices over the finite adeles -/

lemma finAdeleMatrix_mul {l m n : Type} [Fintype m] (A : Matrix l m E) (B : Matrix m n E) :
    finAdeleMatrix (A * B) = finAdeleMatrix A * finAdeleMatrix B :=
  Matrix.map_mul (f := algebraMap E (𝔸f E))

lemma finAdeleMatrix_add {m n : Type} (A B : Matrix m n E) :
    finAdeleMatrix (A + B) = finAdeleMatrix A + finAdeleMatrix B :=
  Matrix.map_add _ (map_add (algebraMap E (𝔸f E))) A B

/-- Read entries indexed by row and column as a matrix. -/
def matrixOfEntries {m n R : Type} (p : m × n → R) : Matrix m n R :=
  of fun i j ↦ p (i, j)

/-- Select rational coefficients in the given neighborhood of the adelic kernel coefficients. -/
noncomputable def rationalKernelCoefficients {p ι : Type} {k : ℕ}
    (basis : Module.Basis (Fin k) ℤ (𝓞 E)) (z : Matrix p ι (𝔸f E))
    {V : Set (Matrix p ι (𝔸f E))}
    (h_near : matrixOfEntries ⁻¹' V ∈ nhds (fun i : p × ι ↦ z i.1 i.2)) : Matrix p ι E :=
  matrixOfEntries (finAdeleVectorRepresentative basis (fun i : p × ι ↦ z i.1 i.2) h_near)

/-- A linear system `M w = T` over `E` that has a solution `s` over the finite adeles
(`finAdeleMatrix` reads a rational matrix there) has rational solutions near `s`: every open set
that contains `s` contains one. -/
lemma exists_rationalSolutionNear {m n ι : Type} [Finite m] [Fintype n] {k : ℕ}
    (basis : Module.Basis (Fin k) ℤ (𝓞 E))
    {M : Matrix m n E}
    {T : Matrix m ι E} {U : Set (Matrix n ι (𝔸f E))} (hU : IsOpen U) {s : Matrix n ι (𝔸f E)}
    (hs : s ∈ U) (h_solves : finAdeleMatrix M * s = finAdeleMatrix T) :
    ∃ w : Matrix n ι E, finAdeleMatrix w ∈ U ∧ M * w = T := by
  -- Take a basis `y` of the kernel of `M` and write `1 = y e + b M`. The solutions are the matrices
  -- `y t + b T`, and `t` can be approximated by a rational matrix.
  classical
  let : Fintype m := Fintype.ofFinite m
  let d : ℕ := finrank E M.mulVecLin.ker
  let y : Matrix n (Fin d) E := subspaceColumnBasis M.mulVecLin.ker
  have hy : colSpan y = M.mulVecLin.ker := (subspaceColumnBasis_spec M.mulVecLin.ker).2
  obtain ⟨e, b, h_one⟩ : ∃ (e : Matrix (Fin d) n E) (b : Matrix n m E), y * e + b * M = 1 :=
    exists_mul_add_mul_eq_one hy.ge
  have h_ker : M * y = 0 := mul_eq_zero_of_colSpan_le_ker hy.le
  have h_split : finAdeleMatrix y * (finAdeleMatrix e * s) + finAdeleMatrix (b * T) = s :=
    calc finAdeleMatrix y * (finAdeleMatrix e * s) + finAdeleMatrix (b * T)
        = finAdeleMatrix (y * e + b * M) * s := by
          rw [finAdeleMatrix_mul b T, ← h_solves]
          simp [finAdeleMatrix_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = s := by simp [h_one]
  have h_special : M * (b * T) = T := by
    apply Matrix.map_injective (algebraMap E (𝔸f E)).injective
    calc finAdeleMatrix (M * (b * T))
        = finAdeleMatrix M *
          (finAdeleMatrix y * (finAdeleMatrix e * s) + finAdeleMatrix (b * T)) := by
          rw [Matrix.mul_add, ← Matrix.mul_assoc (finAdeleMatrix M), ← finAdeleMatrix_mul,
            ← finAdeleMatrix_mul, h_ker]
          simp
      _ = finAdeleMatrix T := by rw [h_split, h_solves]
  let V : Set (Matrix (Fin d) ι (𝔸f E)) := {t | finAdeleMatrix y * t + finAdeleMatrix (b * T) ∈ U}
  have h_mem : finAdeleMatrix e * s ∈ V := by rwa [Set.mem_ofPred_eq, h_split]
  let z := finAdeleMatrix e * s
  have h_cont : Continuous (matrixOfEntries : (Fin d × ι → 𝔸f E) → Matrix (Fin d) ι (𝔸f E)) :=
    continuous_matrix fun i j ↦ continuous_apply (i, j)
  have h_near : matrixOfEntries ⁻¹' V ∈ nhds (fun i : Fin d × ι ↦ z i.1 i.2) :=
    ((hU.preimage (by fun_prop)).preimage h_cont).mem_nhds h_mem
  let t := rationalKernelCoefficients basis z h_near
  have ht : finAdeleMatrix t ∈ V :=
    finAdeleVectorRepresentative_spec basis (fun i : Fin d × ι ↦ z i.1 i.2) h_near
  refine ⟨y * t + b * T, ?_, ?_⟩
  · rwa [finAdeleMatrix_add, finAdeleMatrix_mul]
  · rw [Matrix.mul_add, ← Matrix.mul_assoc, h_ker, Matrix.zero_mul, zero_add, h_special]

/-- A matrix whose columns lie in the column lattice of `ξ` is `ξ` times an integral matrix. -/
lemma exists_isIntMatrix_mul_eq_of_col_mem {σ τ ι : Type} [Fintype ι] {M : Matrix σ τ (𝔸f E)}
    {ξ : Matrix σ ι (𝔸f E)} (h_col : ∀ j : τ, M.col j ∈ colLattice (Ô E) ξ) :
    ∃ W : Matrix ι τ (𝔸f E), IsIntMatrix (Ô E) W ∧ ξ * W = M := by
  obtain ⟨w, hw⟩ : ∃ w : τ → ι → 𝔸f E, ∀ j : τ, w j ∈ intVectors (Ô E) ι ∧ ξ *ᵥ w j = M.col j :=
    Classical.skolem.1 h_col
  exact ⟨(of w)ᵀ, fun i j ↦ (hw j).left i, Matrix.ext fun i j ↦ congrFun (hw j).right i⟩

/-- Scaling a matrix by an idele scales the lattice spanned by its columns. -/
lemma colLattice_smul {σ ι : Type} [Fintype ι] (a : (𝔸f E)ˣ) (M : Matrix σ ι (𝔸f E)) :
    colLattice (Ô E) (a • M) = a • colLattice (Ô E) M := by
  ext w
  simp [colLattice, Submodule.mem_smul_pointwise_iff_exists, Units.smul_def]

/-- Multiplication by an adelic matrix with a left inverse is injective. -/
lemma injective_restrictScalars_mulVecLin {κ τ : Type} [Fintype κ] [Fintype τ] [DecidableEq τ]
    {m : Matrix κ τ (𝔸f E)} {l : Matrix τ κ (𝔸f E)} (hl : l * m = 1) :
    Function.Injective (m.mulVecLin.restrictScalars (Ô E)) :=
  Function.LeftInverse.injective (g := l.mulVec) fun v ↦ by simp [hl]

/-- Let the idele `d` be the nonzero number `δ`. If the columns of the rational matrix `v` lie in
`d` times the lattice of the vectors that `H` makes integral, then `H` makes `δ⁻¹ v` integral. -/
lemma isIntMatrix_mul_finAdeleMatrix_inv_smul {σ κ n : Type} [Fintype κ] {H : Matrix σ κ (𝔸f E)}
    {v : Matrix κ n E} {δ : E} (hδ : δ ≠ 0) {d : (𝔸f E)ˣ} (hd : d.val = δ)
    (h_mem : ∀ i : n, ((↑) : E → 𝔸f E) ∘ v.col i ∈ d • preimageLattice (Ô E) H) :
    IsIntMatrix (Ô E) (H * finAdeleMatrix (δ⁻¹ • v)) := by
  intro r i
  obtain ⟨x, hx, h_multiple⟩ := h_mem i
  have h_col : (finAdeleMatrix (δ⁻¹ • v)).col i = x := by
    funext a
    have h_entry : d.val * x a = v a i := congrFun h_multiple a
    change ((δ⁻¹ * v a i : E) : 𝔸f E) = x a
    rw [map_mul, ← h_entry, hd, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hδ, map_one, one_mul]
  change (H *ᵥ (finAdeleMatrix (δ⁻¹ • v)).col i) r ∈ Ô E
  rw [h_col]
  exact hx r

variable [HasPrimitiveRoot5040 E] {𝔰 : Shape} {S : BesselSeriesData E 𝔰}

/-- Let `m` have a left inverse, and let `A` be invertible over the finite adeles, with integral
entries. Then the lattice spanned by the columns of `m A` has index `[det A]`, the generalised
index, in the lattice spanned by the columns of `m`. -/
lemma submoduleIndex_colLattice_mul {κ τ : Type} [Fintype κ] [Fintype τ] [DecidableEq τ]
    {m : Matrix κ τ (𝔸f E)} (hm : HasLeftInv m) {A : GL τ (𝔸f E)} (hA : IsIntMatrix (Ô E) A.val) :
    submoduleIndex (colLattice (Ô E) (m * A.val)) (colLattice (Ô E) m) = genIndex A.val.det := by
  obtain ⟨l, hl⟩ := hm
  have h_inj : Function.Injective (m.mulVecLin.restrictScalars (Ô E)).toAddMonoidHom :=
    injective_restrictScalars_mulVecLin hl
  have h_unfold : colLattice (Ô E) m =
      (intVectors (Ô E) τ).map (m.mulVecLin.restrictScalars (Ô E)) := rfl
  rw [← submoduleIndex_colLattice_intVectors hA, colLattice_mul, h_unfold, submoduleIndex,
    Submodule.map_toAddSubgroup, Submodule.map_toAddSubgroup]
  exact congrArg Nat.cast (AddSubgroup.relIndex_map_map_of_injective _ _ h_inj)

/-- Let the columns of the rational matrix `y` be independent, and let `L` be the lattice with the
basis `B = y a`, where `Bᴴ B` is integral. The rows of the products of `B` with the vectors of `L`
are the integral combinations of the rows of `Bᴴ B`. Their index among all integral rows, that is
the index of `L` in its dual lattice, is the square of `discriminant r L`, which is by definition
the square root of the generalised index of the Gram determinant `det (Bᴴ B)`. -/
lemma submoduleIndex_colLattice_gram_transpose {κ : Type} [Fintype κ] {r : ℕ}
    {y : Matrix κ (Fin r) E} (hy : HasLeftInv y) (a : GL (Fin r) (𝔸f E))
    (h_int : IsIntMatrix (Ô E) ((finAdeleMatrix y * a.val)ᴴ * (finAdeleMatrix y * a.val))) :
    (submoduleIndex (colLattice (Ô E) ((finAdeleMatrix y * a.val)ᴴ * (finAdeleMatrix y * a.val))ᵀ)
        (intVectors (Ô E) (Fin r)) : ℝ) =
      discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) ^ 2 := by
  have h_disc_pos : 0 < discriminant r (colLattice (Ô E) (finAdeleMatrix y * a.val)) :=
    IsLatticeOfRank.discriminant_pos ⟨y, a, hy, rfl⟩
  rw [discriminant_colLattice hy] at h_disc_pos ⊢
  set Γ : Matrix (Fin r) (Fin r) (𝔸f E) := (finAdeleMatrix y * a.val)ᴴ * (finAdeleMatrix y * a.val)
  have h_pos : 0 < genIndex Γ.det := Real.sqrt_pos.1 h_disc_pos
  obtain ⟨G, hG⟩ : IsUnit Γᵀ := (isUnit_transpose Γ).2
    ((isUnit_iff_isUnit_det Γ).2 (genIndex.apply_ne_zero_iff.1 h_pos.ne'))
  have hG_int : IsIntMatrix (Ô E) G.val := by
    rw [hG]
    exact h_int.transpose
  rw [Real.sq_sqrt h_pos.le, ← hG, submoduleIndex_colLattice_intVectors hG_int, hG, det_transpose]

section Saturated

variable {κ P : Type} [Fintype κ] [DecidableEq κ] [Fintype P] {H' : Matrix κ P (𝔸f E)}
  {H : Matrix P κ (𝔸f E)}

omit [HasPrimitiveRoot5040 E] in
/-- Let the adelic matrix `H` have a left inverse. A rational vector of the subspace `V` that `H`
makes integral lies in the saturated lattice of `V`, the lattice of the vectors in the adelic span
of `V` that `H` makes integral. -/
lemma coe_mem_saturatedLattice (h_inv : H' * H = 1) {V : Submodule E (κ → E)} {v : κ → E}
    (hv : v ∈ V) (hv_int : ((↑) : E → 𝔸f E) ∘ v ∈ preimageLattice (Ô E) H) :
    ((↑) : E → 𝔸f E) ∘ v ∈ saturatedLattice h_inv V := by
  classical
  -- The vector has coordinates `s` in the basis `m` of the saturated lattice. They are integral,
  -- since `H m` has an integral left inverse `p`.
  let m : Matrix κ (Fin (finrank E V)) (𝔸f E) := (sublatticeBasis h_inv V)
  obtain ⟨-, p, hp_int, hp : p * (H * m) = 1⟩ := isPrimitiveMatrix_mul_sublatticeBasis h_inv V
  let y := subspaceColumnBasis V
  let a := sublatticeMultiplier h_inv V
  have hy := (subspaceColumnBasis_spec V).2
  have hm : m = finAdeleMatrix y * a.val := sublatticeBasis_eq h_inv V
  obtain ⟨t, rfl⟩ : ∃ t : Fin (finrank E V) → E, y *ᵥ t = v := hy.ge hv
  let s := a⁻¹.val *ᵥ (((↑) : E → 𝔸f E) ∘ t)
  have hs : m *ᵥ s = ((↑) : E → 𝔸f E) ∘ (y *ᵥ t) := by
    change m *ᵥ (a⁻¹.val *ᵥ (((↑) : E → 𝔸f E) ∘ t)) = _
    rw [mulVec_mulVec, hm, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    exact (funext ((algebraMap E (𝔸f E)).map_mulVec y t)).symm
  have hs_int : p *ᵥ H *ᵥ m *ᵥ s ∈ intVectors (Ô E) (Fin (finrank E V)) := by
    rw [hs]
    exact hp_int.mulVec hv_int
  rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, hp, one_mulVec] at hs_int
  exact ⟨s, hs_int, hs⟩

/-- Let the adelic matrix `H` have the left inverse `H'`, and let `Λ` be the saturated lattice of
the subspace `V`, the lattice of the vectors in the adelic span of `V` that `H` makes integral. For
a finite idele `d` in `Ô`, the index of `d Λ` in `Λ` as additive groups is `[d] ^ dim V`. Here
`[d] = genIndex d` is the generalised index, the inverse of the factor by which `d` scales Haar
measure on the finite adeles. -/
lemma submoduleIndex_smul_saturatedLattice (h_inv : H' * H = 1) (V : Submodule E (κ → E))
    {d : (𝔸f E)ˣ} (hd : d.val ∈ Ô E) :
    (submoduleIndex (d • saturatedLattice h_inv V) (saturatedLattice h_inv V) : ℝ) =
      genIndex d.val ^ finrank E V := by
  -- If `m` is the basis of `Λ`, then `d Λ` has the basis `m A`, with `A` the scalar matrix of `d`.
  let m : Matrix κ (Fin (finrank E V)) (𝔸f E) := (sublatticeBasis h_inv V)
  let A : GL (Fin (finrank E V)) (𝔸f E) := d • 1
  obtain ⟨p, -, hp : p * (H * m) = 1⟩ := (isPrimitiveMatrix_mul_sublatticeBasis h_inv V).right
  have hm : HasLeftInv m := ⟨p * H, by rw [Matrix.mul_assoc, hp]⟩
  have hA : A.val = d.val • 1 := rfl
  have h_basis : d • saturatedLattice h_inv V = colLattice (Ô E) (m * A.val) := by
    rw [hA, Matrix.mul_smul, Matrix.mul_one, saturatedLattice, ← colLattice_smul, Units.smul_def]
  calc (submoduleIndex (d • saturatedLattice h_inv V) (saturatedLattice h_inv V) : ℝ)
      = genIndex A.val.det := by
        rw [h_basis]
        exact submoduleIndex_colLattice_mul hm (.smul hd .one)
    _ = genIndex d.val ^ finrank E V := by simp [hA]

end Saturated

end PoincareMap.BesselSeriesData
