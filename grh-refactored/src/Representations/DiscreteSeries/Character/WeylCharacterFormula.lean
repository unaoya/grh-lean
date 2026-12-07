module

public import Representations.DiscreteSeries.UnitaryLieActions.SchurOrthogonality
public import Foundations.LinearAlgebra.General.LinearAlgebra.Eigenvalues
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.SchurMatrix
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.DeterminantTwistedSchur
public import Representations.DiscreteSeries.Character.TorusAlternants

/-!
# Weyl’s character formula for compact types

Orthogonality and the torus alternants compute the character of a compact type.
The diagonalisation of unitary elements relates the torus formula to the group.
-/

open Analysis DiscreteSeries FormalSeries MatrixAlgebra NumberFields SchurModule UnitaryGroups

namespace DiscreteSeries.HCParam
end DiscreteSeries.HCParam
namespace DiscreteSeries.Orbital
end DiscreteSeries.Orbital
namespace DiscreteSeries.Variety
end DiscreteSeries.Variety

@[expose] public section

noncomputable section

namespace DiscreteSeries.Orbital

/-! ## Characters of K-types and Weyl's character formula for K -/

section WeylCharacterK

open Matrix Finset Complex DiscreteSeries Equiv HCParam BlockTriangular

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {l ν : HCParam (n := n) ε}

open DiscreteSeries.HCParam in
/-- The continuous function `g ↦ (∫ y, MatrixAlgebra.weightMinors ν (y⁻¹ g y)) / ∫ k, |MatrixAlgebra.weightMinors ν k|²`
on `K`, for Haar measure of mass one. It is defined for every `ν`. If `l` is injective and `ν` is
dominant for the order of `l`, it is the character of highest weight `ν` on the torus (see
`DiscreteSeries.Orbital.weyl_character_kTypeChar`). -/
noncomputable def _root_.DiscreteSeries.HCParam.kTypeChar (ν : HCParam ε) : C(maxCompactU ε, ℂ) where
  toFun g := (∫ y : maxCompactU ε, weightMinors ν (y⁻¹ * g * y).1 ∂haarK ε) / ν.kTypeNormSq
  continuous_toFun := by
    -- an integral over the compact group `maxCompactU ε` depends continuously on the parameter `g`
    rw [← (haarK ε).restrict_univ]
    exact (continuous_parametric_integral_of_continuous (by fun_prop (disch :=
      simp [GeneralLinearGroup.det_ne_zero]))
        isCompact_univ).div_const _

/-- Given unitary matrices `g τ` on the blocks `{i | ε i = τ}`, there is an element `y` of `K` whose
matrix is the block diagonal matrix of the `g τ`, reindexed by `n`. Its diagonal blocks are the
`g τ`. -/
lemma exists_maxCompactU_of_blocks
    (g : ∀ τ : ℤˣ, Matrix {i : n // ε i = τ} {i : n // ε i = τ} ℂ)
    (h : ∀ τ : ℤˣ, (g τ)ᴴ * g τ = 1) :
    ∃ y : maxCompactU ε,
      (y : Matrix n n ℂ) = reindex (sigmaFiberEquiv ε) (sigmaFiberEquiv ε) (blockDiagonal' g) ∧
        (y : Matrix n n ℂ).toSquareBlock ε = g := by
  let e : (Σ τ : ℤˣ, {i : n // ε i = τ}) ≃ n := sigmaFiberEquiv ε
  let y : Matrix n n ℂ := reindex e e (blockDiagonal' g)
  have h_block : y ∈ blockDiagAlg ε :=
    mem_blockDiagAlg.2 (by simp +contextual [y, e, sigmaFiberEquiv, blockDiagonal'_apply_ne])
  -- `y` is unitary and commutes with `signMatrix ε`, so it preserves the form
  have h_unitary : yᴴ * y = 1 := by simp [y, ← blockDiagonal'_mul, h, ← Pi.one_def]
  have h_form : yᴴ * signMatrix ε * y = signMatrix ε := by
    rw [Commute.right_comm (h_block _ rfl), h_unitary, one_mul]
  refine ⟨⟨U.of IsHermitianInvolution.isUnit y h_form, mem_maxCompactU.2 h_block⟩, rfl, ?_⟩
  change (y.submatrix e e).blockDiag' = g
  simp [y]

omit [DecidableEq n] in
/-- Let `q τ` enumerate the block `{i | ε i = τ}` by increasing `l`, and let `ν` be dominant:
`ν j ≤ ν i` if `ε i = ε j` and `l j < l i`. Then on each block, read by decreasing `l`, the weight
`ν` is a constant `e τ` plus the partition `MatrixAlgebra.diagramWeight` of `κ`: its value at `(τ, k)` is the
sum of `κ τ h` for `k < h < N τ`, where `N τ = rankAt _ τ` is the size of the block. -/
lemma exists_eq_const_add_partition (hν : IsKDominant ε (-l) ν)
    (q : ∀ τ : ℤˣ, Fin (Fintype.card {i : n // ε i = τ}) ≃ {i : n // ε i = τ})
    (hq : ∀ (τ : ℤˣ) (a b : Fin (Fintype.card {i : n // ε i = τ})),
      l (q τ a) < l (q τ b) ↔ a < b) :
    ∃ (κ : ℤˣ → ℕ → ℕ) (e : ℤˣ → ℤ),
      ∀ (τ : ℤˣ) (k : ℕ) (hk : k < Fintype.card {i : n // ε i = τ}),
        ν (q τ (Fin.rev ⟨k, hk⟩)) =
          e τ + diagramWeight (rankAt fun τ : ℤˣ ↦ {i : n // ε i = τ}) κ (τ, k) := by
  -- `g τ` lists the values of `ν` on the block, and `κ τ` their successive differences.
  let g (τ : ℤˣ) (k : ℕ) : ℤ := (List.ofFn fun i ↦ ν (q τ i.rev)).getD k 0
  let κ (τ : ℤˣ) (k : ℕ) : ℕ := (g τ (k - 1) - g τ k).toNat
  let μ : ℤˣ × ℕ →₀ ℕ := diagramWeight (rankAt fun τ : ℤˣ ↦ {i : n // ε i = τ}) κ
  -- `μ (τ, k)` is the sum of the later differences, which telescopes by induction on `k`.
  refine ⟨κ, fun τ ↦ g τ 0 - μ (τ, 0), fun τ k hk ↦ ?_⟩
  have h_value (j : ℕ) (hj : j < Fintype.card {i : n // ε i = τ}) :
      g τ j = ν (q τ (Fin.rev ⟨j, hj⟩)) := by simp [g, hj]
  rw [← h_value k hk]
  induction k with
  | zero => ring
  | succ k ih =>
    have hk' : k < Fintype.card {i : n // ε i = τ} := by omega
    have h_sign : ε (q τ (Fin.rev ⟨k + 1, hk⟩)) = ε (q τ (Fin.rev ⟨k, hk'⟩)) :=
      (q τ _).2.trans (q τ _).2.symm
    have h_lt : l (q τ (Fin.rev ⟨k + 1, hk⟩)) < l (q τ (Fin.rev ⟨k, hk'⟩)) :=
      (hq τ _ _).2 (Fin.rev_lt_rev.2 k.lt_succ_self)
    have h_antitone : g τ (k + 1) ≤ g τ k := by
      simpa [h_value, hk, hk'] using hν _ _ h_sign.symm (neg_lt_neg h_lt)
    have h_succ : μ (τ, k) = μ (τ, k + 1) + κ τ (k + 1) := by
      simp [μ, GL.diagramWeight_eq_succ_add _ τ k, rankAt, hk]
    have h_step : (μ (τ, k) : ℤ) = μ (τ, k + 1) + (g τ k - g τ (k + 1)) := by
      simp [h_succ, κ, h_antitone]
    linarith [ih hk']

/-- On an element `k` of `K`, which is block diagonal for `ε`, the function `MatrixAlgebra.weightMinors ν`
(the product of determinant powers and principal minors with highest weight `ν`) is the product of
the same functions on the diagonal blocks of `k`. -/
lemma prod_weightMinors_toSquareBlock (k : maxCompactU ε) :
    ∏ τ : ℤˣ, weightMinors (fun i : {i : n // ε i = τ} ↦ ν i)
        ((k : Matrix n n ℂ).toSquareBlock ε τ) = weightMinors ν (k : Matrix n n ℂ) := by
  set A : Matrix n n ℂ := (k : Matrix n n ℂ)
  have h_tri : A.BlockTriangular ε :=
    fun i j hij ↦ mem_blockDiagAlg.1 (mem_maxCompactU.1 k.2) i j hij.ne'
  have h_det : A.det = ∏ τ : ℤˣ, (A.toSquareBlock ε τ).det := h_tri.det_fintype
  have h_ne (τ : ℤˣ) : (A.toSquareBlock ε τ).det ≠ 0 :=
    prod_ne_zero_iff.1 (h_det.symm.trans_ne k.1.1.det_ne_zero) τ (mem_univ τ)
  -- each minor of `A` is the product of the corresponding minors of the blocks
  have h_minor (t : ℤ) : principalMinor A (t ≤ ν ·) =
      ∏ τ : ℤˣ, principalMinor (A.toSquareBlock ε τ) (fun i ↦ t ≤ ν i.1) := by
    have h_minor_tri :
        (1 - diagonal (fun i : n ↦ if t ≤ ν i then (1 : ℂ) else 0) * (1 - A)).BlockTriangular ε :=
      blockTriangular_one.sub ((blockTriangular_diagonal _).mul (blockTriangular_one.sub h_tri))
    simp only [principalMinor_eq_det, h_minor_tri.det_fintype]
    congr! 2 with τ
    ext i j
    simp [toSquareBlock_def, Matrix.one_apply, Subtype.ext_iff]
  let N : ℤ := ∑ j : n, |ν j|
  have h_bounds : ∀ i : n, -N ≤ ν i ∧ ν i ≤ N := neg_sum_abs_le_and_le_sum_abs ν
  calc ∏ τ : ℤˣ, weightMinors (fun i : {i : n // ε i = τ} ↦ ν i) (A.toSquareBlock ε τ)
    _ = (∏ τ : ℤˣ, (A.toSquareBlock ε τ).det) ^ (-N) *
          ∏ t ∈ Ioc (-N) N, ∏ τ : ℤˣ,
            principalMinor (A.toSquareBlock ε τ) (fun i ↦ t ≤ ν i.1) := by
      simp_rw [weightMinors_eq_det_zpow_mul_prod (h_ne _) _ _ (h_bounds ·.1), prod_mul_distrib,
        prod_zpow]
      rw [prod_comm]
    _ = A.det ^ (-N) * ∏ t ∈ Ioc (-N) N, principalMinor A (t ≤ ν ·) := by simp_rw [h_det, h_minor]
    _ = weightMinors ν A :=
      (weightMinors_eq_det_zpow_mul_prod k.1.1.det_ne_zero _ _ h_bounds).symm

/-- Suppose that, with respect to numberings `p τ` of the blocks `{i | ε i = τ}`, the weight `ν` is
a constant `e τ` plus the partition `MatrixAlgebra.diagramWeight` of `κ` (whose `k`th part is the sum of the
`κ τ h` with `k < h < #block`). Here `DiscreteSeries.HCParam.kTypeChar ν` is the function `g ↦ (∫ y,
weightMinors ν (y⁻¹ g y)) / ∫ k, |weightMinors ν k|²` on `K = U(diag ε) ∩ U(n)`, for Haar measure of
mass one; for dominant `ν` it is the character of highest weight `ν`. The claim is that at the
diagonal matrix `diagTorusK x` with entries `x`, `kTypeChar ν` is the trace of `SchurModule.schur κ` (the
matrix of the Schur module of `κ`), twisted on each block by the power `e τ` of the determinant. -/
lemma kTypeChar_diagTorusK_eq_trace_schur {κ : ℤˣ → ℕ → ℕ} {e : ℤˣ → ℤ}
    (p : ∀ τ : ℤˣ, {i : n // ε i = τ} ≃ Fin (Fintype.card {i : n // ε i = τ}))
    (hν : ∀ (τ : ℤˣ) (i : {i : n // ε i = τ}),
      ν i = e τ + diagramWeight (rankAt fun τ : ℤˣ ↦ {i : n // ε i = τ}) κ (τ, p τ i))
    (x : n → Circle) :
    ν.kTypeChar (diagTorusK x) = (∏ τ : ℤˣ, ∏ a : {i : n // ε i = τ}, (x a : ℂ) ^ e τ) *
      (schur κ fun τ : ℤˣ ↦ diagonal fun a : {i : n // ε i = τ} ↦ (x a : ℂ)).trace := by
  -- On `K = ∏ U(m τ)`, `weightMinors ν` is a matrix coefficient of the irreducible representation
  -- `R`, a product of twisted Schur modules. By Schur's lemma `kTypeChar` is the trace of `R`.
  let m (τ : ℤˣ) : Type := {i // ε i = τ}
  -- `blocks k` is the family of the diagonal blocks of `k`
  let toParabolic : maxCompactU ε →* parabolic (R := ℂ) ε :=
    .mk' (fun k ↦ ⟨k.1.1, fun i j hij ↦ mem_blockDiagAlg.1 (mem_maxCompactU.1 k.2) i j hij.ne'⟩)
      fun _ _ ↦ rfl
  let blocks : maxCompactU ε →* ∀ τ, GL (m τ) ℂ :=
    .pi fun τ ↦ (blockHom ε τ).comp toParabolic
  let R : maxCompactU ε →* Matrix (WeylIndexFamily m κ) (WeylIndexFamily m κ) ℂ :=
    (weylRep κ e).comp blocks
  obtain ⟨v, w, h_coeff⟩ : ∃ v w : WeylIndexFamily m κ → ℂ,
      ∀ k : maxCompactU ε, w ⬝ᵥ R k *ᵥ v = weightMinors ν k := by
    let u : WeylIndexFamily m κ → ℂ := weylEval m κ (permArray fun τ i ↦ (p τ i : ℕ))
    refine ⟨u, u ᵥ* weylGramOver, fun k ↦ ?_⟩
    rw [← dotProduct_mulVec, ← prod_weightMinors_toSquareBlock k]
    refine (weylRep_coeff_eq_prod_weightMinors p (blocks k)).trans (prod_congr rfl fun τ _ ↦ ?_)
    exact congrArg₂ weightMinors (funext fun i ↦ (hν τ i).symm) rfl
  have h_cont : Continuous fun k : maxCompactU ε ↦ R k := by
    simp [R, blocks, toParabolic, weylRep, Units.smul_def, blockHom, toSquareBlock_def]
    -- `try` is needed as the discharger is run on other side conditions as well
    fun_prop (disch := try exact fun k ↦ .inl (blocks k _).det_ne_zero)
  -- The mean `A` of `R g (v wᵀ) R g⁻¹` over `K` commutes with `R`, hence is a scalar `z`;
  -- `h_mean L` says that `L A` is the mean of `L (R g (v wᵀ) R g⁻¹)` for a linear map `L`.
  let A := intertwiningMean (haarK ε) R R (vecMulVec v w)
  obtain ⟨hA : ∀ y : maxCompactU ε, A * R y = R y * A, h_mean⟩ :=
    intertwiningMean_spec (haarK ε) R R (vecMulVec v w) (by fun_prop)
  obtain ⟨z, h_scalar⟩ : A ∈ Set.range (scalar (WeylIndexFamily m κ)) :=
    mem_range_scalar_of_commute_schur fun g hg ↦ by
      obtain ⟨y, -, rfl⟩ := exists_maxCompactU_of_blocks g hg
      -- the two sides differ from those of `A * R y = R y * A` by a nonzero scalar
      simpa [R, weylRep, Units.smul_def, GeneralLinearGroup.det_ne_zero, zpow_ne_zero] using! hA y
  change ∀ L : Matrix (WeylIndexFamily m κ) (WeylIndexFamily m κ) ℂ →ₗ[ℂ] ℂ,
    (∫ g : maxCompactU ε, L (R g * vecMulVec v w * R g⁻¹) ∂haarK ε) = L A at h_mean
  rw [← h_scalar] at h_mean
  have h_one : w ⬝ᵥ v = 1 := by simpa using h_coeff 1
  -- Apply the functionals `X ↦ tr (X R k)` and `X ↦ wᵀ X v` to the mean; the second takes the
  -- value `z` on the scalar, because `wᵀ v = weightMinors ν 1 = 1`.
  have h_integral (k : maxCompactU ε) :
      ∫ g, weightMinors ν (g⁻¹ * k * g).1 ∂haarK ε = z * (R k).trace := by
    have h_trace_conj (g : maxCompactU ε) :
        (R g * vecMulVec v w * R g⁻¹ * R k).trace = weightMinors ν (g⁻¹ * k * g).1 := by
      rw [← h_coeff]
      simp [mul_vecMulVec, vecMulVec_mul, ← dotProduct_mulVec, dotProduct_comm (_ *ᵥ _)]
    simpa [h_trace_conj, ← smul_one_eq_diagonal] using
      h_mean (traceLinearMap _ ℂ ℂ ∘ₗ .mulRight ℂ (R k))
  have h_norm : ν.kTypeNormSq = z := by
    -- the functional `X ↦ wᵀ X v`
    let coeffMap : Matrix (WeylIndexFamily m κ) (WeylIndexFamily m κ) ℂ →ₗ[ℂ] ℂ :=
      (dotProductBilin ℂ ℂ w).comp ((mulVecBilin ℂ ℂ).flip v)
    have h_normSq (g : maxCompactU ε) :
        coeffMap (R g * vecMulVec v w * R g⁻¹) = (‖weightMinors ν g‖ ^ 2 : ℝ) := by
      simp [coeffMap, mul_vecMulVec, vecMulVec_mul, vecMulVec_mulVec, ← dotProduct_mulVec,
        weightMinors_unitary_inv, conj_mul', h_coeff]
    rw [kTypeNormSq, ← integral_complex_ofReal,
      ← show coeffMap (scalar _ z) = z by simp [coeffMap, ← smul_one_eq_diagonal, h_one],
      ← h_mean coeffMap]
    simp [h_normSq]
  have h_trace (k : maxCompactU ε) : ν.kTypeChar k = (R k).trace := by
    simp [↓h_integral, ← h_norm, ne_of_gt, kTypeChar]
  have h_blocks (τ : ℤˣ) :
      (blocks (diagTorusK x) τ : Matrix (m τ) (m τ) ℂ) = diagonal fun a : m τ ↦ (x a : ℂ) := by
    ext
    simp [m, blocks, toParabolic, blockHom, toSquareBlock_def, diagonal_apply,
      Subtype.val_inj]
  rw [h_trace]
  simp [R, weylRep, Units.smul_def, GeneralLinearGroup.val_det_apply, h_blocks, m, prod_zpow]

omit [DecidableEq n] in
/-- If `q τ` enumerates the block of sign `τ` by increasing `l`, then the indices of this block at
which `l` is below `l (q τ j)` are the `q τ i` with `i < j`. -/
lemma filter_lt_eq_map_Iio
    (q : ∀ τ : ℤˣ, Fin (Fintype.card {i : n // ε i = τ}) ≃ {i : n // ε i = τ})
    (hq : ∀ (τ : ℤˣ) (a b : Fin (Fintype.card {i : n // ε i = τ})),
      l (q τ a) < l (q τ b) ↔ a < b)
    (τ : ℤˣ) (j : Fin (Fintype.card {i : n // ε i = τ})) :
    ({b : n | τ = ε b ∧ l b < l (q τ j)} : Finset n) = (Iio j).map (q τ).asEmbedding := by
  ext b
  simp only [mem_filter, mem_univ, true_and, mem_map]
  constructor
  · rintro ⟨rfl, h_lt⟩
    exact ⟨(q (ε b)).symm ⟨b, rfl⟩, by simpa [← hq] using h_lt, by simp⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(q τ i).2.symm, (hq τ i j).2 (mem_Iio.1 hi)⟩

/-- If `q τ` enumerates the block of sign `τ` by increasing `l`, then on the torus the product over
the compact roots is the product over the blocks of Vandermonde determinants. -/
lemma torusEval_rootProd_eq_prod_vandermonde
    (q : ∀ τ : ℤˣ, Fin (Fintype.card {i : n // ε i = τ}) ≃ {i : n // ε i = τ})
    (hq : ∀ (τ : ℤˣ) (a b : Fin (Fintype.card {i : n // ε i = τ})),
      l (q τ a) < l (q τ b) ↔ a < b)
    (x : n → Circle) :
    torusEval x (l.rootProd Eq) =
      ∏ τ : ℤˣ, (vandermonde ((fun a : {i : n // ε i = τ} ↦ (x a : ℂ)) ∘ q τ)).det := by
  rw [torusEval_rootProd, ← Fintype.prod_fiberwise ε]
  congr with τ
  calc ∏ a : {i : n // ε i = τ}, ∏ b : n with ε a = ε b ∧ l b < l a, (x a - x b : ℂ)
    _ = ∏ j : Fin (Fintype.card {i : n // ε i = τ}), ∏ i ∈ Iio j,
          (x (q τ j) - x (q τ i) : ℂ) := by
      rw [← (q τ).prod_comp]
      simp [(q τ _).2, filter_lt_eq_map_Iio q hq]
    _ = ∏ i : Fin (Fintype.card {i : n // ε i = τ}), ∏ j ∈ Ioi i,
          (x (q τ j) - x (q τ i) : ℂ) := prod_comm' (by simp)
    _ = _ := (det_vandermonde _).symm

/-- Let `l` be injective and `ν` dominant for the order of `l`. Enumerate each block `{i | ε i = τ}`
by increasing `l`, through `q τ`. Then on the block, read by decreasing `l`, the weight `ν` is a
constant `e τ` plus the partition `MatrixAlgebra.diagramWeight` of some `κ` (value at `(τ, k)`: the sum of
`κ τ h` for `k < h < rankAt _ τ`, the block size), and on the torus `DiscreteSeries.HCParam.kTypeChar ν` is the
trace of `SchurModule.schur κ` twisted by the powers `e τ` of the determinants of the blocks. -/
lemma exists_kTypeChar_diagTorusK_eq_trace_schur (hl : l.Injective) (hν : IsKDominant ε (-l) ν) :
    ∃ (q : ∀ τ : ℤˣ, Fin (Fintype.card {i : n // ε i = τ}) ≃ {i : n // ε i = τ})
      (κ : ℤˣ → ℕ → ℕ) (e : ℤˣ → ℤ),
      (∀ (τ : ℤˣ) (a b : Fin (Fintype.card {i : n // ε i = τ})), l (q τ a) < l (q τ b) ↔ a < b) ∧
      (∀ (τ : ℤˣ) (j : Fin (Fintype.card {i : n // ε i = τ})),
        ν (q τ j) = e τ + diagramWeight (rankAt fun τ : ℤˣ ↦ {i : n // ε i = τ}) κ (τ, j.rev)) ∧
      ∀ x : n → Circle, ν.kTypeChar (diagTorusK x) =
        (∏ τ : ℤˣ, ∏ a : {i : n // ε i = τ}, (x a : ℂ) ^ e τ) *
          (schur κ fun τ : ℤˣ ↦ diagonal fun a : {i : n // ε i = τ} ↦ (x a : ℂ)).trace := by
  let m (τ : ℤˣ) : Type := {i // ε i = τ}
  let q (τ : ℤˣ) : Fin (Fintype.card (m τ)) ≃ m τ :=
    increasingIndexEquiv (n := m τ) hl.injOn.injective
  have hq (τ : ℤˣ) (a b : Fin (Fintype.card (m τ))) : l (q τ a).1 < l (q τ b).1 ↔ a < b :=
    increasingIndexEquiv_lt_iff (n := m τ) hl.injOn.injective a b
  obtain ⟨κ, e, h_partition⟩ := exists_eq_const_add_partition hν q hq
  have hν_q (τ : ℤˣ) (j : Fin (Fintype.card (m τ))) :
      ν (q τ j).1 = e τ + diagramWeight (rankAt m) κ (τ, j.rev) := by
    simpa only [Fin.eta, Fin.rev_rev] using h_partition τ j.rev j.rev.2
  -- `(q τ).symm.trans Fin.revPerm` numbers the block by decreasing `l`.
  exact ⟨q, κ, e, hq, hν_q, kTypeChar_diagTorusK_eq_trace_schur
    (fun τ ↦ (q τ).symm.trans Fin.revPerm) fun τ i ↦ by simpa using hν_q τ ((q τ).symm i)⟩

/-- If `l` is injective and `ν` is dominant for the order of `l`, then on the diagonal torus
`DiscreteSeries.HCParam.kTypeChar ν` is given by a Laurent polynomial. -/
lemma exists_kTypeChar_diagTorusK_eq_torusEval (hl : l.Injective) (hν : IsKDominant ε (-l) ν) :
    ∃ P : AddMonoidAlgebra ℂ (n → ℤ), ∀ x : n → Circle,
      ν.kTypeChar (diagTorusK x) = torusEval x P := by
  -- The character is a twisted trace of `schur κ`, which on diagonal matrices is diagonal with
  -- monomial entries.
  obtain ⟨-, κ, e, -, -, h_char⟩ := exists_kTypeChar_diagTorusK_eq_trace_schur hl hν
  let m (τ : ℤˣ) : Type := {i // ε i = τ}
  let P : AddMonoidAlgebra ℂ (n → ℤ) :=
    ∑ i : WeylIndexFamily m κ, ∏ τ, ∏ a : m τ, .single (Pi.single a.1 (e τ + tableauWeight i τ a)) 1
  refine ⟨P, fun x ↦ ?_⟩
  have h_single (a : n) (c : ℤ) : torusEval x (.single (Pi.single a c) 1) = (x a : ℂ) ^ c := by
    simp [torusEval, Pi.single_apply]
  have h_value : torusEval x P =
      ∑ i : WeylIndexFamily m κ, ∏ τ, ∏ a : m τ, (x a.1 : ℂ) ^ (e τ + tableauWeight i τ a) := by
    simp only [P, map_sum, map_prod, h_single]
  rw [h_char, h_value, schur_diagonal, trace_diagonal, mul_sum]
  simp only [zpow_add₀ (Circle.coe_ne_zero _), zpow_natCast, prod_mul_distrib, m]

/-- Weyl's character formula for `K` at a point `x` of the torus. Let `l` be injective and `ν`
dominant for the order of `l`. The product of `x a - x b` over `ε a = ε b`, `l b < l a`, times
`DiscreteSeries.HCParam.kTypeChar ν` at the diagonal matrix with entries `x`, is
`∑ sgn(w) x ^ ((ν + δ) ∘ w)`, where `δ a` is the number of such `b` and `w` runs over the
permutations preserving `ε`. -/
lemma torusEval_rootProd_mul_kTypeChar_eq_alternant (hl : l.Injective)
    (hν : IsKDominant ε (-l) ν) (x : n → Circle) :
    torusEval x (l.rootProd Eq) * ν.kTypeChar (diagTorusK x) =
      torusEval x (alternant ε (ν + l.lowerCount Eq)) := by
  -- The character is a twisted trace of Schur modules, and `weyl_character` (the formula for
  -- Schur modules of `GL`) applies to each block.
  set δ : n → ℤ := l.lowerCount Eq
  obtain ⟨q, κ, e, hq, hν_q, h_char⟩ := exists_kTypeChar_diagTorusK_eq_trace_schur hl hν
  -- The alternant over the Weyl group of `K` is the determinant of a block diagonal matrix `Z`,
  -- and the denominator is a product of Vandermonde determinants.
  let Z : Matrix n n ℂ := of fun a b ↦ if ε a = ε b then (x a : ℂ) ^ (ν + δ) b else 0
  have h_tri : Z.BlockTriangular ε := fun a b hab ↦ ite_eq_right hab.ne'
  have h_alt : torusEval x (alternant ε (ν + δ)) = ∏ τ : ℤˣ, (Z.toSquareBlock ε τ).det :=
    (torusEval_alternant x).trans h_tri.det_fintype
  rw [torusEval_rootProd_eq_prod_vandermonde q hq, h_char, mul_rotate', weyl_character q,
    ← prod_mul_distrib, h_alt]
  -- In each block, move the factor `∏ a, x a ^ e τ` into the determinant and compare entries.
  congr with τ
  rw [← det_submatrix_equiv_self (q τ), ← (q τ).prod_comp, ← det_mul_column]
  have hδ_q (j : Fin (Fintype.card {i : n // ε i = τ})) : δ (q τ j) = (j : ℤ) := by
    simp [δ, lowerCount, (q τ j).2, filter_lt_eq_map_Iio q hq]
  congr with i j
  simp [toSquareBlock_def, Z, (q τ _).2, hν_q, hδ_q, zpow_add₀, pow_add, mul_assoc]

/-- Weyl's character formula for `K`. Let `l` be injective and `ν` dominant for `K` in the order of
`l`: `ν b ≤ ν a` if `ε a = ε b` and `l b < l a` (this is `DiscreteSeries.IsKDominant ε (-l) ν`). Let `χ x` be
`DiscreteSeries.HCParam.kTypeChar ν` at the diagonal matrix with entries `x`. (a) `χ` is given by a Laurent
polynomial in `x`; (b) `∏ (x a - x b) * χ x = ∑ sgn(w) x ^ ((ν + δ) ∘ w)`, the product over
`ε a = ε b`, `l b < l a`, with `δ a` the number of such `b`, the sum over the permutations
preserving `ε`. -/
lemma weyl_character_kTypeChar (hl : l.Injective) (hν : IsKDominant ε (-l) ν) :
    (∃ P : AddMonoidAlgebra ℂ (n → ℤ), ∀ x : n → Circle,
      ν.kTypeChar (diagTorusK x) = torusEval x P) ∧
    ∀ x : n → Circle,
      torusEval x (l.rootProd Eq) * ν.kTypeChar (diagTorusK x) =
        torusEval x (alternant ε (ν + l.lowerCount Eq)) :=
  ⟨exists_kTypeChar_diagTorusK_eq_torusEval hl hν,
    torusEval_rootProd_mul_kTypeChar_eq_alternant hl hν⟩

/-- Weyl's denominator formula for `K`: for injective `l`, the product of `x a - x b` over
`ε a = ε b`, `l b < l a` is `∑ sgn(w) x ^ (δ ∘ w)` over the permutations `w` that preserve
`ε`, where `δ a` is the number of such `b`. -/
lemma weyl_denominator (hl : l.Injective) : l.rootProd Eq = alternant ε (l.lowerCount Eq) := by
  -- the case `ν = 0` of the character formula, where the character is `1`
  refine eq_of_torusEval_eq fun x ↦ ?_
  have h_char : kTypeChar (0 : HCParam ε) (diagTorusK x) = 1 := by
    simp [kTypeNormSq, kTypeChar, GeneralLinearGroup.det_ne_zero, Pi.zero_def]
  simpa [h_char] using
    torusEval_rootProd_mul_kTypeChar_eq_alternant (ν := 0) hl (by simp [IsKDominant]) x

/-- Every element of the compact group `K` is conjugate in `K` to an element of the diagonal
torus. -/
lemma exists_conj_diagTorusK (k : maxCompactU ε) :
    ∃ (y : maxCompactU ε) (x : n → Circle), y * diagTorusK x * y⁻¹ = k := by
  -- Write `k = exp X` with `X` block diagonal, and diagonalise the Hermitian blocks of `-I • X`
  -- by unitary matrices; these assemble to the conjugating element `y`.
  obtain ⟨X, hXk, hX⟩ := exists_expU_eq_maxCompactU k
  set H : Matrix n n ℂ := -Complex.I • X.1 with hH
  have h_herm (t : ℤˣ) : (H.toSquareBlock ε t).IsHermitian := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simpa [hH, hi, hj, signMatrix, add_eq_zero_iff_eq_neg, field, toSquareBlock_def] using
      congrFun (congrFun (X.2 : X.1ᴴ * signMatrix ε + signMatrix ε * X.1 = 0) i) j
  let U (t : ℤˣ) : Matrix {i // ε i = t} {i // ε i = t} ℂ := (h_herm t).eigenvectorUnitary.1
  obtain ⟨y, hy, -⟩ := exists_maxCompactU_of_blocks U
    fun t ↦ Unitary.coe_star_mul_self (h_herm t).eigenvectorUnitary
  -- `θ i` is the eigenvalue with index `i` of the block that contains `i`
  let θ (i : n) : ℝ := (h_herm (ε i)).eigenvalues ⟨i, rfl⟩
  let e : Matrix (Σ t : ℤˣ, {i // ε i = t}) (Σ t : ℤˣ, {i // ε i = t}) ℂ ≃+* Matrix n n ℂ :=
    reindexRingEquiv ℂ (sigmaFiberEquiv ε)
  have h_spectral : H.toSquareBlock ε =
      fun t ↦ U t * diagonal (fun i ↦ ((h_herm t).eigenvalues i : ℂ)) * star (U t) :=
    funext fun t ↦ (h_herm t).spectral_theorem
  -- `H` is block diagonal, as `X` is, so it is recovered from its blocks
  have h_recover : e (blockDiagonal' (H.toSquareBlock ε)) = H := by
    refine e.eq_symm_apply.1 (ext fun ⟨s, i, hi⟩ ⟨t, j, hj⟩ ↦ ?_)
    by_cases hst : s = t
    · subst hst
      simp [e, sigmaFiberEquiv, toSquareBlock_def]
    · have h_off : X.1 i j = 0 := mem_blockDiagAlg.1 hX i j (by rwa [hi, hj])
      simp [e, hH, sigmaFiberEquiv, blockDiagonal'_apply_ne, hst, h_off]
  have h_eigenvalues : e (blockDiagonal' fun t ↦ diagonal fun i ↦ ((h_herm t).eigenvalues i : ℂ)) =
      diagonal fun i ↦ (θ i : ℂ) := by
    simp [e, θ, submatrix_diagonal_equiv, blockDiagonal'_diagonal]
    -- on both sides the index of `i` within its block is `⟨i, rfl⟩`
    exact fun i ↦ rfl
  have hy_eq : e (blockDiagonal' U) = (y : Matrix n n ℂ) := hy.symm
  have hy_star : e (blockDiagonal' fun t ↦ star (U t)) = (y : Matrix n n ℂ)⁻¹ := by
    simp [e, hy, ↓maxCompactU.coe_inv, star_eq_conjTranspose]
  have h_conj : H =
      (y : Matrix n n ℂ) * diagonal (fun i ↦ (θ i : ℂ)) * (y : Matrix n n ℂ)⁻¹ := by
    rw [← h_recover, h_spectral, blockDiagonal'_mul, blockDiagonal'_mul, map_mul, map_mul, hy_eq,
      h_eigenvalues, hy_star]
  have h_diag : (X : Matrix n n ℂ) =
      (y : Matrix n n ℂ) * diagonal (fun i ↦ θ i * Complex.I) * (y : Matrix n n ℂ)⁻¹ := by
    rw [show (X : Matrix n n ℂ) = Complex.I • H by simp [hH, smul_smul], h_conj, ← smul_mul_assoc,
      ← mul_smul_comm, ← diagonal_smul]
    simp [Pi.smul_def, mul_comm Complex.I]
  -- exponentiate: `exp` commutes with conjugation and acts entrywise on a diagonal matrix
  refine ⟨y, fun i ↦ Circle.exp (θ i), (Subtype.ext (Subtype.ext (Units.ext ?_))).symm⟩
  simp [← hXk, h_diag, exp_eq_exp_ℂ, ← Pi.exp_def, ← exp_diagonal, ← Matrix.exp_conj]

end WeylCharacterK

end DiscreteSeries.Orbital

end
