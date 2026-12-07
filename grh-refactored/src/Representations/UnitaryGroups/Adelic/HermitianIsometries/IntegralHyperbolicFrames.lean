module

public import NumberTheory.ClassField.SplittingCharacters.TraceOneAdele
public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleTopology
public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.ComponentsAndBlockSums
public import Representations.UnitaryGroups.Adelic.Unitary.Defs
public import Representations.UnitaryGroups.Adelic.Unitary.OrthoIntegral

/-!
# Integral and orthonormal frames in hyperbolic spaces

The standard hyperbolic frame is integral at the finite places and orthonormal at
the infinite places. These conditions are preserved by the frame operations used below.
-/

open Analysis ClassField MatrixAlgebra NumberFields UnitaryGroups Weil

@[expose] public section

open Exchange

noncomputable section

/-! ## Hyperbolic space; matrices orthonormal at infinity and integral -/

namespace UnitaryGroups

open NumberField Matrix stdLattice Prod Weil

variable (E : Type _) [Field E] [CMType E] [WeilData E] {n : Type _} [DecidableEq n]
  (p : Type _) [Fintype p] [DecidableEq p] {m q : Type _} [DecidableEq q] [Fintype m]

/-- Hyperbolic space of rank `2 p`: the Gram matrix has blocks `(0, 1; 1, 0)`, and the adelic frame
carries it to the standard form with signs `+1` on the first `p` and `−1` on the last `p`
coordinates. The frame is `(1/√2) (1, −1; 1, 1)` at every infinite place and `(1, −c; ϵ, c ϵ̄)` at
the finite places, with `c` the integral unit `UnitaryGroups.Weil.normNegOne` (`c̄ c = −1`) and
`ϵ = stdLattice.traceOneAdele` (`ϵ + ϵ̄ = 1`). -/
@[simps J]
noncomputable def hyperbolicSpace : Space E (p ⊕ p) (hyperbolicSigns p) :=
  -- The identities at the finite places use `star c * c = -1` and `ϵ + star ϵ = 1`, for the chosen
  -- integral adeles `c` of norm `-1` and `ϵ` of trace `1`.
  let c := normNegOne.1.1
  let ϵ : 𝔸f E := stdLattice.traceOneAdele
  { J := fromBlocks 0 1 1 0
    x := mkAdelicGL
      (fun _ ↦
        { val := (√2 : ℂ)⁻¹ • fromBlocks 1 (-1) 1 1
          inv := (√2 : ℂ)⁻¹ • fromBlocks 1 1 (-1) 1
          val_inv := by
            simp [fromBlocks_multiply, ← ext_iff, ← mul_assoc, ← mul_inv, ← Complex.ofReal_mul,
              Matrix.one_apply]
            grind
          inv_val := by
            simp [fromBlocks_multiply, ← ext_iff, ← mul_assoc, ← mul_inv, ← Complex.ofReal_mul,
              Matrix.one_apply]
            grind },
        { val := fromBlocks 1 (-c • 1) (ϵ • 1) ((c * star ϵ) • 1)
          inv := fromBlocks (star ϵ • 1) 1 ((star c * ϵ) • 1) (-star c • 1)
          val_inv := by
            simp [fromBlocks_multiply, ← ext_iff, Matrix.one_apply, ← mul_assoc]
            grind [star_normNegOne_mul_self]
          inv_val := by
            simp [fromBlocks_multiply, ← ext_iff, Matrix.one_apply, ← mul_assoc]
            grind [star_normNegOne_mul_self] })
    gram_point := by
      refine gram_mkAdelicGL ?_ ?_
      · simp [signMatrix, fromBlocks_conjTranspose, fromBlocks_map, fromBlocks_multiply, ← ext_iff,
          ← mul_assoc, ← mul_inv, ← Complex.ofReal_mul, diagonal_apply, Matrix.one_apply]
        grind
      · simp [fromBlocks_conjTranspose, fromBlocks_map, fromBlocks_multiply, ← ext_iff,
          Matrix.one_apply, ← mul_assoc]
        grind [star_normNegOne_mul_self] }

variable {E p}

lemma signs_comp_refl {m : Sort*} {t : m → ℤˣ} : t ∘ Equiv.refl m = t := rfl

attribute [local simp] Exchange.IsOrthoIntegral

/-- The adelic frame `x` of hyperbolic space is orthonormal at infinity and integral. -/
lemma Exchange.isOrthoIntegral_hyperbolicSpace_x : IsOrthoIntegral (hyperbolicSpace E p).x.val := by
  -- The entries are integral; at the infinite places the diagonal entries of
  -- `(1/√2)² (2 · 1)` are `2⁻¹ + 2⁻¹ = 1`.
  have h_half : (2⁻¹ : ℂ) + 2⁻¹ = 1 := by norm_num
  refine ⟨fun w ↦ ?_, ?_⟩
  · simp [hyperbolicSpace, ← ext_iff, Matrix.mul_apply, Matrix.one_apply, ← mul_inv,
      ← Complex.ofReal_mul, ite_add_ite, h_half, eq_comm]
  · simp [hyperbolicSpace, ite_mem, star_mem_Ô, traceOneAdele_mem, mul_mem, Matrix.one_apply]

/-- The inverse `x⁻¹` of the adelic frame of hyperbolic space is orthonormal at infinity and
integral. -/
lemma Exchange.isOrthoIntegral_hyperbolicSpace_x_inv :
    IsOrthoIntegral (hyperbolicSpace E p).x⁻¹.val := by
  have h_half : (2⁻¹ : ℂ) + 2⁻¹ = 1 := by norm_num
  refine ⟨fun w ↦ ?_, ?_⟩
  · simp [hyperbolicSpace, ← map_inv, ← ext_iff, Matrix.mul_apply, Matrix.one_apply, ← mul_inv,
      ← Complex.ofReal_mul, ite_add_ite, h_half, eq_comm]
  · simp [hyperbolicSpace, ← map_inv, ite_mem, star_mem_Ô, traceOneAdele_mem, mul_mem,
      Matrix.one_apply]

/-- For the hyperbolic space `hyperbolicSpace E p` of rank `2 p` (Gram matrix with blocks
`(0, 1; 1, 0)`), consider its adelic frame `x`, which carries the Gram matrix to the signed standard
form with signs `+1` on the first `p` and `−1` on the last `p` coordinates. Both `x` and its inverse
`x⁻¹` are orthonormal at infinity and integral: at each infinite place `w` the complex matrix `M_w`
of components satisfies `M_wᴴ M_w = 1` (unitary for the standard definite form), and every entry has
finite part in `Ô E`. -/
lemma Exchange.isOrthoIntegral_hyperbolicSpace :
    IsOrthoIntegral (hyperbolicSpace E p).x.val ∧ IsOrthoIntegral (hyperbolicSpace E p).x⁻¹.val :=
  ⟨isOrthoIntegral_hyperbolicSpace_x, isOrthoIntegral_hyperbolicSpace_x_inv⟩

namespace Exchange.IsOrthoIntegral

omit [WeilData E] in
lemma one [Fintype n] :
    IsOrthoIntegral (1 : Matrix n n (𝔸 E)) := by aesop (add simp Matrix.one_apply)

variable {A : Matrix m n (𝔸 E)} (hA : IsOrthoIntegral A)

include hA

section

omit [WeilData E]

/-- The first half of `IsOrthoIntegral A`: `A_wᴴ A_w = 1` at each infinite place `w`, where `A_w` is
the complex matrix `A.map (evalInf w)`. -/
lemma conjTranspose_map_mul_map (w : InfinitePlace E) :
    (A.map (evalInf w))ᴴ * A.map (evalInf w) = 1 := hA.left w

/-- The second half of `IsOrthoIntegral A`: every entry of `A` has its finite part in `Ô E`. -/
lemma snd_mem_Ô (i : m) (k : n) : (A i k).2 ∈ Ô E := hA.right i k

/-- A product of matrices orthonormal at infinity and integral is again such. -/
lemma mul [Fintype n]
    {B : Matrix n q (𝔸 E)} (hB : IsOrthoIntegral B) : IsOrthoIntegral (A * B) := by
  refine ⟨fun w ↦ ?_, fun i k ↦ ?_⟩
  · -- Evaluation at `w` is multiplicative, and `Bᴴ Aᴴ A B = Bᴴ B = 1`.
    rw [Matrix.map_mul, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (A.map _)ᴴ,
      hA.conjTranspose_map_mul_map w, Matrix.one_mul, hB.conjTranspose_map_mul_map w]
  · -- The finite part of an entry of `A * B` is a sum of products of integral finite parts.
    simp [Matrix.mul_apply, snd_sum, sum_mem, mul_mem, hA.snd_mem_Ô, hB.snd_mem_Ô]

omit [DecidableEq p] in
/-- A block sum of matrices orthonormal at infinity and integral is again such. -/
lemma block_diag {B : Matrix p q (𝔸 E)} (hB : IsOrthoIntegral B) :
    IsOrthoIntegral (fromBlocks A 0 0 B) := by
  refine ⟨fun w ↦ ?_, ?_⟩
  · -- At `w` the matrix is block diagonal with the blocks `A_w` and `B_w`.
    simp [fromBlocks_map, fromBlocks_conjTranspose, fromBlocks_multiply,
      hA.conjTranspose_map_mul_map w, hB.conjTranspose_map_mul_map w]
  · -- Each entry is an entry of `A`, an entry of `B`, or zero.
    simp [Sum.forall, hA.snd_mem_Ô, hB.snd_mem_Ô]

omit [DecidableEq p] in
/-- If `B = A.submatrix id e * C`, that is, the matrix of the columns `e j` of `A` times `C`, where
`e` is injective, and `A` and `C` are orthonormal at infinity and integral, then so is `B`. -/
lemma of_eq_submatrix_mul_of_injective {C : Matrix p q (𝔸 E)} (e : p → n)
    (h_injective : e.Injective) (hC : IsOrthoIntegral C) {B : Matrix m q (𝔸 E)}
    (h_eq : B = A.submatrix id e * C) : IsOrthoIntegral B := by
  classical
  -- Selecting distinct columns of `A` keeps them orthonormal and integral: at `w` the Gram matrix
  -- of the chosen columns is the `(e, e)` block of that of `A`, which is `1` as `e` is injective.
  have h_cols : IsOrthoIntegral (A.submatrix id e) := by
    refine ⟨fun w ↦ ?_, fun i j ↦ hA.snd_mem_Ô i (e j)⟩
    rw [← submatrix_map, conjTranspose_submatrix, ← submatrix_mul _ _ e id e Function.bijective_id,
      hA.conjTranspose_map_mul_map w, submatrix_one e h_injective]
  subst h_eq
  exact h_cols.mul hC

omit [DecidableEq p] in
/-- `of_eq_submatrix_mul_of_injective`, where `simp` proves that `e` is injective when `he` is not
given. -/
lemma of_eq_submatrix_mul {C : Matrix p q (𝔸 E)} (e : p → n) (hC : IsOrthoIntegral C)
    {B : Matrix m q (𝔸 E)} (h_eq : B = A.submatrix id e * C)
    (he : e.Injective := by simp [Function.Injective]) : IsOrthoIntegral B :=
  hA.of_eq_submatrix_mul_of_injective e he hC h_eq

end

end Exchange.IsOrthoIntegral

end UnitaryGroups

end
