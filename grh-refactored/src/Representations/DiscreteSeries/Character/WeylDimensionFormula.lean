module

public import Foundations.LinearAlgebra.General.LinearAlgebra.Eigenvalues
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.SchurMatrix
public import Representations.SchurModule.General.LinearAlgebra.SchurModule.DeterminantTwistedSchur
public import Representations.DiscreteSeries.Character.TorusAlternants
public import Representations.DiscreteSeries.Character.WeylCharacterFormula

/-!
# Weyl’s dimension formula and regular-element traces

The compact character formula gives the Weyl dimension and the trace at a regular
element in terms of Vandermonde determinants.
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

/-!
## Weyl's dimension formula for U(n)

`DiscreteSeries.weyl_dimension_formula` evaluates `Λ.kTypeNormSq = ∫ |MatrixAlgebra.weightMinors Λ k|² dk` over `U(n)`
(all signs `1`). In the classical theory this is the reciprocal of the dimension of the
representation of highest weight `Λ = λ - ρ`, where `ρ` is half the sum of the positive roots.
-/

section WeylDimension

open Finset Complex Nat Orbital AddCircle HCParam Matrix
/-- For an injective `l` with all signs `1`, the numbers `δ i = l.lowerCount Eq i` of the `j` with
`l j < l i` run through `0, …, n - 1`, so their Vandermonde product, taken in the order of `l`, is
`∏_{i < n} i !`. -/
lemma DiscreteSeries.HCParam.prod_prod_lowerCount_sub {n : Type} [Fintype n]
    {l : HCParam (1 : n → ℤˣ)} (hl : l.Injective) :
    ∏ i : n, ∏ j : n with l j < l i, ((l.lowerCount Eq i : ℂ) - l.lowerCount Eq j) =
      ∏ i ∈ range (Fintype.card n), (i ! : ℂ) := by
  let e := increasingIndexEquiv hl
  have he (a b : Fin (Fintype.card n)) : l (e a) < l (e b) ↔ a < b :=
    increasingIndexEquiv_lt_iff hl a b
  have h_map (a : Fin (Fintype.card n)) :
      ({b | l b < l (e a)} : Finset n) = (Iio a).map e.toEmbedding := by
    ext b
    obtain ⟨c, rfl⟩ := e.surjective b
    simp [he]
  have h_count (a : Fin (Fintype.card n)) : l.lowerCount Eq (e a) = (a : ℤ) := by
    simp [lowerCount, h_map]
  have h_factorial (a : ℕ) : ∏ k ∈ range a, ((a : ℂ) - k) = a ! := by
    rw [prod_range_natCast_sub, ← descFactorial_eq_prod_range, descFactorial_self]
  calc _ = ∏ a : Fin (Fintype.card n), ∏ k ∈ range (a : ℕ), ((a : ℂ) - k) := by
        simp [← e.prod_comp, h_map, h_count, ← Iio_eq_range, ← Fin.map_valEmbedding_Iio]
    _ = _ := by simp only [h_factorial, Fin.prod_univ_eq_prod_range (fun i : ℕ ↦ (i ! : ℂ))]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum Finset.prod Finset.univ in
/-- Weyl's dimension formula for `U(n)`. Let `l = 2λ` be a parameter for all signs `1` (distinct
entries congruent to `n - 1` mod 2; the gap `h` plays no role as all signs are equal) and
`Λ = l.lowestKType = λ - ρ`. The number `Λ.kTypeNormSq` is the integral of `|MatrixAlgebra.weightMinors Λ k|²`
over `U(n)` for Haar measure of mass one, and `DiscreteSeries.weylDimensionPoly l` is the product of `λᵢ - λⱼ`
over `λⱼ < λᵢ`, divided by `∏_{i < n} i !`. The statement says that the inverse of the former is
the latter. By Schur orthogonality the inverse of the former is the dimension of the representation
of highest weight `Λ` (compare `DiscreteSeries.IsHCParam.prod_formalDegree`). -/
lemma DiscreteSeries.weyl_dimension_formula {n : Type} [Fintype n] [DecidableEq n] {l : HCParam (1 : n → ℤˣ)}
    {h : ℕ} (h_gap : l.HasGap h) :
    l.lowestKType.kTypeNormSq⁻¹ = weylDimensionPoly l := by
  -- Compare the denominator formula and the character formula for `Λ` along two one-parameter
  -- subgroups of the torus, divide by a power of `t` and let `t → 0`.
  -- `δ i` counts the `j` with `l j < l i`; `x a t` has entries `exp (I t aᵢ)`; `χ ν` is the
  -- character on the torus; `Δ` is the Vandermonde product in the order of `l`.
  set Λ : HCParam (1 : n → ℤˣ) := l.lowestKType
  let δ : n → ℤ := l.lowerCount Eq
  let x (a : n → ℤ) (t : ℝ) (i : n) : Circle := Circle.exp t ^ a i
  let χ (ν : HCParam (1 : n → ℤˣ)) (y : n → Circle) : ℂ := ν.kTypeChar (diagTorusK y)
  let Δ (a : n → ℂ) : ℂ := ∏ i, ∏ j with l j < l i, (a i - a j)
  have hΔ (y : n → Circle) : Orbital.torusEval y (l.rootProd Eq) = Δ (y ·) := by
    simp [torusEval_rootProd, Δ]
  -- Both sides are the determinant of `exp (I t (Λ + δ)ᵢ δⱼ)`, one of them transposed: the left by
  -- the denominator formula, the right by the character formula.
  have h_swap (t : ℝ) : Δ (x (Λ + δ) t ·) = Δ (x δ t ·) * χ Λ (x δ t) := by
    rw [← hΔ, ← hΔ,
      torusEval_rootProd_mul_kTypeChar_eq_alternant h_gap.injective h_gap.isKDominant_lowestKType,
      weyl_denominator h_gap.injective, torusEval_alternant, torusEval_alternant, ← det_transpose]
    simp [x, δ, Λ, transpose, zpow_comm]
  -- Each factor `exp (I t aᵢ) - exp (I t aⱼ)`, divided by `t`, tends to `I (aᵢ - aⱼ)`.
  have h_lim (a : n → ℤ) : Filter.Tendsto (fun t : ℝ ↦ (∏ i, (t : ℂ) ^ #{j | l j < l i})⁻¹ *
      Δ (x a t ·)) (nhdsWithin 0 {0}ᶜ) (nhds ((∏ i, Complex.I ^ #{j | l j < l i}) * Δ (a ·))) := by
    have h_exp (c : ℂ) : HasDerivAt (fun t : ℝ ↦ cexp (c * (t * Complex.I))) (c * Complex.I) 0 := by
      simpa using (((hasDerivAt_id 0).ofReal_comp.mul_const Complex.I).const_mul c).cexp
    have h_slope (i j : n) : Filter.Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * (x a t i - x a t j))
        (nhdsWithin 0 {0}ᶜ) (nhds (Complex.I * (a i - a j))) := by
      simpa [exp_int_mul, mul_comm _ Complex.I, ← mul_sub, x] using
        ((h_exp (a i)).sub (h_exp (a j))).tendsto_slope_zero
    simpa [Δ, prod_mul_distrib] using
      tendsto_finsetProd univ fun i _ ↦ tendsto_finsetProd {j | l j < l i} fun j _ ↦ h_slope i j
  -- The limits of the two sides of `h_swap` agree, and at the identity `χ Λ 1 = Λ.kTypeNormSq⁻¹`.
  have h_cont : Continuous fun t ↦ χ Λ (x δ t) := by fun_prop
  have h_scaled : Filter.Tendsto
      (fun t : ℝ ↦ (∏ i, (t : ℂ) ^ #{j | l j < l i})⁻¹ * Δ (x δ t ·) * χ Λ (x δ t))
      (nhdsWithin 0 {0}ᶜ) (nhds ((∏ i, Complex.I ^ #{j | l j < l i}) * Δ ((Λ + δ) ·))) :=
    (h_lim (Λ + δ)).congr fun t ↦ by rw [h_swap, mul_assoc]
  have h_limit_eq : Δ (δ ·) * (Λ.kTypeNormSq : ℂ)⁻¹ = Δ ((Λ + δ) ·) := by
    have h_id : χ Λ (x δ 0) = (Λ.kTypeNormSq : ℂ)⁻¹ := by
      simp [χ, kTypeChar, x, diagTorusK]
    -- cancel the powers of `I`
    simpa [h_id, prod_eq_zero_iff, mul_assoc] using
      tendsto_nhds_unique ((h_lim δ).mul h_cont.continuousWithinAt) h_scaled
  -- `Λ + δ` differs from `l / 2` by the constant `(n - 1) / 2`.
  have h_shift (i : n) : (2 * (Λ + δ) i + 1 : ℂ) = l i + Fintype.card n := by
    have h_two : 2 * Λ i = l i - (#{j | l j < l i} - #{j | l i < l j}) := by
      simpa [twoRho] using two_mul_lowestKType h_gap i
    norm_cast
    rw [Pi.add_apply, show δ i = #{j | l j < l i} by simp [δ, lowerCount],
      ← card_lt_add_card_gt_add_one h_gap.injective i]
    omega
  -- `δ` is a permutation of `0, …, n - 1`, so its Vandermonde product is `∏ i !`.
  rw [weylDimensionPoly, eq_div_iff (by positivity), ← ofReal_inj, mul_comm]
  push_cast [← HCParam.prod_prod_lowerCount_sub h_gap.injective]
  refine h_limit_eq.trans (prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ ?_)
  linear_combination (h_shift i - h_shift j) / 2

end WeylDimension

/-!
## Weyl's character formula at regular elements via Vandermonde determinants

* `DiscreteSeries.Variety.det_zpow_add`: a common integer shift of the exponents comes out of a generalised
  Vandermonde determinant in nonzero numbers.
* `DiscreteSeries.Variety.trace_weylRep`: the character formula at elements with distinct eigenvalues.
-/

section WeylTrace

open Matrix Finset

namespace DiscreteSeries.Variety
open MatrixAlgebra.Variety NumberFields.Variety

variable {a : ℕ} {ι : Type} [Fintype ι]

/-- If the `r i` are nonzero, a common integer shift `d` of the exponents comes out of
`det (r i ^ (d + k j))` as the factor `(∏ r i) ^ d`. -/
lemma det_zpow_add {r : Fin a → ℂ} (h_ne : ∀ i : Fin a, r i ≠ 0) (d : ℤ) (k : Fin a → ℤ) :
    (of fun i j : Fin a ↦ r i ^ (d + k j)).det =
      univ.prod r ^ d * (of fun i j : Fin a ↦ r i ^ k j).det := by
  -- Row `i` has the factor `r i ^ d`.
  simp only [zpow_add₀ (h_ne _), ← prod_zpow]
  exact det_mul_column _ _

/-- Weyl's character formula: if each g_v in GL_a(ℂ) has distinct eigenvalues x_{v,i}, the trace of
`SchurModule.weylRep κ e` (the Schur module of κ twisted by the powers e_v of the determinants) at g times
∏_v det(x_{v,i}^j) equals ∏_v det(x_{v,i}^(e_v + λ_{v,a−1−j} + j)), with 0 ≤ i, j < a, λ_{v,k} the
sum of the κ v h for k < h < a (`rankAt fun _ ↦ Fin a` gives every block the size a), and λ the
weight `MatrixAlgebra.diagramWeight` of κ.

Known result: Weyl's character formula for GL_a. -/
lemma trace_weylRep [DecidableEq ι] (κ : ι → ℕ → ℕ) (e : ι → ℤ) {g : ι → GL (Fin a) ℂ}
    {x : ι → Fin a ↪ ℂ} (hg : ∀ (v : ι) (i : Fin a), (g v).val.charpoly.IsRoot (x v i)) :
    (weylRep κ e g).trace * ∏ v : ι, (vandermonde (x v)).det =
      ∏ v : ι, (of fun i j : Fin a ↦
        x v i ^ (e v + ↑(diagramWeight (rankAt fun _ : ι ↦ Fin a) κ (v, j.rev) + j))).det := by
  -- diagonalise each `g v`; the trace is invariant under conjugation
  have h_eigen (v : ι) : ∃ h : GL (Fin a) ℂ, h.1 * diagonal (x v) = (g v).1 * h.1 :=
    isConj_diagonal_of_isRoot_charpoly (hg v)
  choose h h_diag using h_eigen
  have h_trace : (weylRep κ e g).trace =
      (∏ v : ι, (univ.prod (x v)) ^ e v) * (schur κ fun v ↦ diagonal (x v)).trace := by
    have h_conj (v : ι) : ((h⁻¹ * (g * h)) v).1 = diagonal (x v) := by simp [← h_diag]
    rw [← mul_inv_cancel_right g h, map_mul, trace_mul_comm, ← map_mul]
    generalize h⁻¹ * (g * h) = g' at h_conj ⊢
    simp [weylRep, Units.smul_def, h_conj]
  -- the formula for diagonal matrices, and the shift by `e v` in each determinant
  have h_diagonal : (schur κ fun v : ι ↦ diagonal (x v)).trace * ∏ v : ι, (vandermonde (x v)).det =
      ∏ v : ι, (of fun i j : Fin a ↦
        x v i ^ (diagramWeight (rankAt fun _ : ι ↦ Fin a) κ (v, j.rev) + j)).det :=
    weyl_character (fun _ : ι ↦ Equiv.refl (Fin a)) _
  rw [h_trace, mul_assoc, h_diagonal, ← prod_mul_distrib]
  refine prod_congr rfl fun v _ ↦ ?_
  rw [det_zpow_add fun i ↦
    spectrum.ne_zero_of_mem_of_unit (mem_spectrum_of_isRoot_charpoly (hg v i))]
  norm_cast

end DiscreteSeries.Variety

end WeylTrace

end
