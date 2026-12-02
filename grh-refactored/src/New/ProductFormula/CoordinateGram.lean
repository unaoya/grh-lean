module

public import Lib.General.MatrixMinors.GramDeterminant
public import New.ProductFormula.CoordinateMinors

/-! # Gram determinants in coordinates at conjugate finite places -/

@[expose] public section

namespace New

open Matrix InnerProductSpace
open scoped NNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J J' : Type*} [Fintype J] [Fintype J']

omit [DecidableEq I] in
private lemma sum_smul_mem_coordinateLattice {K : Type*} (μ : PrimePadicIso) (d : H →ₗ[ℂ] K → ℂ)
    (w : I → H) (B : Matrix I I ℂ) (hB : ∀ i j, ‖μ.iso ((B * coordinateMatrix d w) i j)‖ ≤ 1)
    (i : I) : ∑ j, B i j • w j ∈ coordinateLattice μ d := by
  refine (coordinateLattice_mem_iff μ d _).2 fun j ↦ ?_
  have h_eq : d (∑ k, B i k • w k) j = (B * coordinateMatrix d w) i j :=
    congrFun (congrFun (coordinateMatrix_sum_smul d B w) i) j
  rw [h_eq]
  exact hB i j

open Finset

private lemma norm_iso_prime_lt_one (ι : PrimePadicIso) :
    ‖ι.iso ((ι.prime : ℕ) : ℂ)‖ < 1 := by
  rw [map_natCast]
  exact norm_p_lt_one

/-- A sufficiently high power of the prime clears all coordinates of one vector. -/
private lemma exists_smul_mem_coordinateLattice (ι : PrimePadicIso)
    (c : H →ₗ[ℂ] J → ℂ) (x : H) :
    ∃ a : ℂ, a ≠ 0 ∧ a • x ∈ coordinateLattice ι c := by
  let q : ℂ := (ι.prime : ℕ)
  let R : ℝ≥0 := univ.sup fun j ↦ ‖ι.iso (c x j)‖₊
  have hR : 0 < (R : ℝ) + 1 := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hR) (norm_iso_prime_lt_one ι)
  refine ⟨q ^ n, pow_ne_zero _ (Nat.cast_ne_zero.2 ι.prime.prop.ne_zero),
    (coordinateLattice_mem_iff ι c _).2 fun j ↦ ?_⟩
  have h_j : ‖ι.iso (c x j)‖₊ ≤ R :=
    Finset.le_sup (f := fun j ↦ ‖ι.iso (c x j)‖₊) (mem_univ j)
  have h_j' : ‖ι.iso (c x j)‖ ≤ (R : ℝ) := h_j
  have h_le : ‖ι.iso (c x j)‖ ≤ (R : ℝ) + 1 := h_j'.trans (le_add_of_nonneg_right zero_le_one)
  rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, map_pow, norm_mul, norm_pow]
  calc _ ≤ ‖ι.iso q‖ ^ n * ((R : ℝ) + 1) := mul_le_mul_of_nonneg_left h_le (by positivity)
    _ ≤ 1 := (mul_lt_mul_of_pos_right hn hR).le.trans_eq (inv_mul_cancel₀ hR.ne')

omit [Fintype J] in
/-- If the pairing is bounded by one on the coordinate lattices, a vector with zero right-hand
coordinates must be zero. Otherwise its inner product with a scaled version of itself can
be made arbitrarily large by rescaling within the kernel. -/
private lemma injective_coordinate_of_integral_pairing (ι : PrimePadicIso)
    (c : H →ₗ[ℂ] J → ℂ) (c' : H →ₗ[ℂ] J' → ℂ)
    (h_inner : ∀ u ∈ coordinateLattice ι.conj c', ∀ v ∈ coordinateLattice ι c,
      ‖ι.iso (inner ℂ u v)‖ ≤ 1) :
    Function.Injective c := by
  refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun x hx ↦ ?_)
  by_contra h_ne
  obtain ⟨a, ha, hu⟩ := exists_smul_mem_coordinateLattice ι.conj c' x
  let z : ℂ := inner ℂ (a • x) x
  have hz : z ≠ 0 := by
    dsimp only [z]
    rw [inner_smul_left, starRingEnd_apply]
    exact mul_ne_zero (star_ne_zero.2 ha) (inner_self_ne_zero.2 h_ne)
  let q : ℂ := (ι.prime : ℕ)
  let b := z⁻¹ * q⁻¹
  have hv : b • x ∈ coordinateLattice ι c :=
    (coordinateLattice_mem_iff ι c _).2 fun j ↦ by simp [map_smul, hx]
  have h_z : inner ℂ (a • x) (b • x) = q⁻¹ := by
    rw [inner_smul_right]
    calc _ = (z⁻¹ * z) * q⁻¹ := by dsimp only [b, z]; ac_rfl
      _ = _ := by rw [inv_mul_cancel₀ hz, one_mul]
  have h := h_inner _ hu _ hv
  rw [h_z, map_inv₀, norm_inv] at h
  have hq : 0 < ‖ι.iso q‖ :=
    norm_pos_iff.2 ((map_ne_zero ι.iso).2 (Nat.cast_ne_zero.2 ι.prime.prop.ne_zero))
  exact (not_lt_of_ge h) (one_lt_inv_iff₀.2 ⟨hq, norm_iso_prime_lt_one ι⟩)

private lemma primePadicIso_conj_conj (ι : PrimePadicIso) : ι.conj.conj = ι := by
  cases ι with
  | mk p f =>
    have h : (⟨p, f⟩ : PrimePadicIso).conj.conj.iso = f := by
      apply RingEquiv.ext
      intro z
      simp [PrimePadicIso.conj, starRingAut_apply]
    exact congrArg (PrimePadicIso.mk p) h

omit [Fintype J'] in
private lemma injective_conjCoordinate_of_integral_pairing (ι : PrimePadicIso)
    (c : H →ₗ[ℂ] J → ℂ) (c' : H →ₗ[ℂ] J' → ℂ)
    (h_inner : ∀ u ∈ coordinateLattice ι.conj c', ∀ v ∈ coordinateLattice ι c,
      ‖ι.iso (inner ℂ u v)‖ ≤ 1) :
    Function.Injective c' := by
  apply injective_coordinate_of_integral_pairing ι.conj c' c
  rw [primePadicIso_conj_conj]
  intro v hv u hu
  rw [ι.conj_snd_apply, inner_conj_symm]
  exact h_inner u hu v hv

/-- The Gram determinant is bounded by the product of the full-family minor norms
in coordinates at an embedding and its conjugate. The local pairing is integral
on the two coordinate lattices. -/
lemma nnnorm_padic_det_gram_le_coordinateMinorNorm_mul (ι : PrimePadicIso)
    (c : H →ₗ[ℂ] J → ℂ) (c' : H →ₗ[ℂ] J' → ℂ)
    (h_inner : ∀ u ∈ coordinateLattice ι.conj c', ∀ v ∈ coordinateLattice ι c,
      ‖ι.iso (inner ℂ u v)‖ ≤ 1) (w : I → H) :
    ‖ι.iso (gram ℂ w).det‖₊ ≤ coordinateMinorNorm ι c w * coordinateMinorNorm ι.conj c' w := by
  by_cases h_zero : (gram ℂ w).det = 0
  · simp [h_zero]
  have hc := injective_coordinate_of_integral_pairing ι c c' h_inner
  have hc' := injective_conjCoordinate_of_integral_pairing ι c c' h_inner
  have h_indep := det_gram_ne_zero_iff_linearIndependent.1 h_zero
  have h_matrix : LinearIndependent ℂ (coordinateMatrix c w).row :=
    h_indep.map_injOn c hc.injOn
  have h_matrix' : LinearIndependent ℂ (coordinateMatrix c' w).row :=
    h_indep.map_injOn c' hc'.injOn
  obtain ⟨U, hU, hU_det⟩ := exists_rows_with_det_mul_maximalMinorNorm_eq_one ι
    (maximalMinorNorm_ne_zero_of_linearIndependent_rows ι h_matrix)
  obtain ⟨U', hU', hU'_det⟩ := exists_rows_with_det_mul_maximalMinorNorm_eq_one ι.conj
    (maximalMinorNorm_ne_zero_of_linearIndependent_rows ι.conj h_matrix')
  have h_gram := norm_det_mul_det_gram_mul_det_le_one (S := I) (φ := w)
    (u := U) (u' := U') ι.iso.toRingHom
    (fun i j ↦ h_inner _ (sum_smul_mem_coordinateLattice ι.conj c' w U' hU' i) _
      (sum_smul_mem_coordinateLattice ι c w U hU j))
  have h_norm : ‖ι.conj.iso U'.det‖₊ * ‖ι.iso (gram ℂ w).det‖₊ * ‖ι.iso U.det‖₊ ≤ 1 := by
    rw [ι.conj_snd_apply]
    exact h_gram
  calc
    _ = ‖ι.iso (gram ℂ w).det‖₊ *
        ((‖ι.iso U.det‖₊ * coordinateMinorNorm ι c w) *
          (‖ι.conj.iso U'.det‖₊ * coordinateMinorNorm ι.conj c' w)) := by
      rw [coordinateMinorNorm, coordinateMinorNorm, hU_det, hU'_det, one_mul, mul_one]
    _ = (‖ι.conj.iso U'.det‖₊ * ‖ι.iso (gram ℂ w).det‖₊ * ‖ι.iso U.det‖₊) *
          (coordinateMinorNorm ι c w * coordinateMinorNorm ι.conj c' w) := by ac_rfl
    _ ≤ _ := mul_le_of_le_one_left zero_le h_norm

end New
