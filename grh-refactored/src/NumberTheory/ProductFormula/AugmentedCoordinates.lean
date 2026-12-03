module

public import NumberTheory.NumberFields.General.NumberTheory.FinitePlaces
public import NumberTheory.ProductFormula.CoordinateMinors
public import NumberTheory.ProductFormula.TruncatedColength

/-!
# Coordinates of an image modulo a scalar lattice

Columns of the augmented matrix `[A, aI]` of largest minor norm form a basis of its integral
span. The basis gives coordinates for the image of an endomorphism plus the precision lattice.

## Relation to the literature

Source: new.
-/

open MatrixAlgebra NumberFields

@[expose] public section

noncomputable section

open scoped NNReal ENNReal Pointwise

namespace ProductFormula

open Finset Matrix Submodule

/-- The product of the operators at the marked primes, iterated through `m` lifts,
has a matrix on the integral lattice. At precision `p^r` its truncated colength
is at most `m` times the sum of the colength bounds for the individual operators. -/
lemma exists_truncatedColengthMatrix_markedProduct_pow
    {E I V : Type} [Field E] [NumberField E] [Fintype I] [DecidableEq I]
    (ι : PrimePadicIso) [AddCommGroup V] [Module ι.integers V]
    (Λ : Finset (FinPlace E)) (M : Submodule ι.integers V)
    (F : (I → ι.integers) →ₗ[ι.integers] V)
    (hF : Function.Injective F) (h_range : F.range = M)
    (Y : Λ → Module.End ι.integers V) (cost : Λ → ℝ) (m r : ℕ)
    (hY : ∀ l, IsOntoUpToColength ((ι.prime : ℕ) : ι.integers) M r (Y l) (cost l)) :
    ∃ A : Matrix I I ι.integers,
      F ∘ₗ A.mulVecLin = ((Λ.attach.toList.map Y).prod ^ m) ∘ₗ F ∧
      truncatedColength ι.prime ι.integerValuation A (((ι.prime : ℕ) : ι.integers) ^ r) ≤
        m * ∑ l ∈ Λ.attach, cost l := by
  let L : List Λ := (List.replicate m Λ.attach.toList).flatten
  have h_prod : (L.map Y).prod = (Λ.attach.toList.map Y).prod ^ m := by
    simp [L]
  have h_cost : (L.map cost).sum = m * ∑ l ∈ Λ.attach, cost l := by
    rw [← sum_map_toList]
    simp [L, List.sum_flatten]
  obtain ⟨A, h_A, h_le⟩ := MatrixAlgebra.exists_matrix_truncatedColength_list_prod_le
    ι.prime.prop.one_lt ι.integerValuation ι.integerValuation_le_one ι.integerValuation_prime
    M F hF h_range Y cost L (fun l _ ↦ hY l)
  exact ⟨A, h_A.trans (congrArg (· ∘ₗ F) h_prod), h_le.trans_eq h_cost⟩

/-- The reciprocal of the maximal minor norm after adjoining precision columns is the
rational prime raised to the truncated colength at that precision. -/
theorem augmented_minor_inv_eq_rpow_truncatedColength
    {I : Type} [Fintype I] [DecidableEq I]
    (ι : PrimePadicIso) (A : Matrix I I ι.integers) (m : ℕ) :
    let a : ι.integers := ((ι.prime : ℕ) : ι.integers) ^ m
    let C := fromCols A (a • (1 : Matrix I I ι.integers))
    (maximalMinorNorm ι.iso.toRingHom (C.map ι.integers.subtype))⁻¹ =
      ((ι.prime : ℕ) : ℝ≥0) ^ truncatedColength ι.prime ι.integerValuation A a := by
  let a : ι.integers := ((ι.prime : ℕ) : ι.integers) ^ m
  let C := fromCols A (a • (1 : Matrix I I ι.integers))
  have h_minor :
      maximalMinorNorm ι.iso.toRingHom (C.map ι.integers.subtype) =
        truncatedMinorNorm ι.integerValuation A a := by
    classical
    unfold maximalMinorNorm truncatedMinorNorm valuedMaximalMinorNorm
    apply congrArg (Finset.univ : Finset (I → I ⊕ I)).sup
    funext e
    have h_sub : (C.map ι.integers.subtype).submatrix id e =
        (C.submatrix id e).map ι.integers.subtype := rfl
    have h_det : ((C.submatrix id e).map ι.integers.subtype).det =
        ι.integers.subtype (C.submatrix id e).det :=
      (RingHom.map_det ι.integers.subtype (C.submatrix id e)).symm
    rw [h_sub, h_det]
    exact NNReal.eq (ι.norm_place ((C.submatrix id e).det : ℂ)).symm
  have hp : (1 : ℝ) < (ι.prime : ℕ) := by exact_mod_cast ι.prime.prop.one_lt
  have ha : 0 < ι.integerValuation a := by
    dsimp only [a]
    rw [map_pow, ι.integerValuation_prime]
    exact pow_pos (inv_pos.2 (by exact_mod_cast ι.prime.prop.pos)) _
  have hpos : 0 < (truncatedMinorNorm ι.integerValuation A a : ℝ) := by
    exact_mod_cast truncatedMinorNorm_pos ι.integerValuation A ha
  dsimp only
  rw [h_minor]
  apply NNReal.eq
  simp only [NNReal.coe_inv, NNReal.coe_rpow, NNReal.coe_natCast]
  rw [truncatedColength, Real.rpow_def_of_pos (zero_lt_one.trans hp)]
  have h_exp :
      Real.log (ι.prime : ℕ) *
        (-Real.log (truncatedMinorNorm ι.integerValuation A a : ℝ) /
          Real.log (ι.prime : ℕ)) =
        -Real.log (truncatedMinorNorm ι.integerValuation A a : ℝ) := by
    field_simp [(Real.log_pos hp).ne']
  rw [h_exp, ← Real.log_inv, Real.exp_log (inv_pos.2 hpos)]

private lemma exists_maximal_augmented_minor
    {J : Type} [Fintype J] [DecidableEq J] (ι : PrimePadicIso)
    (A : Matrix J J ℂ) {a : ℂ} (ha : a ≠ 0) :
    let C := fromCols A (a • (1 : Matrix J J ℂ))
    ∃ e : J → J ⊕ J,
      ‖ι.iso.toRingHom (C.submatrix id e).det‖₊ = maximalMinorNorm ι.iso.toRingHom C ∧
      IsUnit (C.submatrix id e).det ∧
      ∀ i j, ‖ι.iso (((C.submatrix id e)⁻¹ * C) i j)‖ ≤ 1 := by
  let C := fromCols A (a • (1 : Matrix J J ℂ))
  have h_pos : 0 < maximalMinorNorm ι.iso.toRingHom C := by
    have h_col : C.submatrix id Sum.inr = a • (1 : Matrix J J ℂ) := rfl
    have h := nnnorm_det_submatrix_le_maximalMinorNorm ι.iso.toRingHom C Sum.inr
    rw [h_col, det_smul, det_one, mul_one] at h
    have h_ne := (map_ne_zero ι.iso).2 (pow_ne_zero (Fintype.card J) ha)
    exact (pos_iff_ne_zero.2 (nnnorm_ne_zero_iff.2 h_ne)).trans_le h
  obtain ⟨e, -, he⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (J → J ⊕ J)) ⟨Sum.inr, Finset.mem_univ _⟩
    (fun e ↦ ‖ι.iso.toRingHom (C.submatrix id e).det‖₊)
  have he : ‖ι.iso.toRingHom (C.submatrix id e).det‖₊ = maximalMinorNorm ι.iso.toRingHom C := he.symm
  let B := C.submatrix id e
  have h_det : B.det ≠ 0 := fun h ↦ h_pos.ne' (by simpa [B, h] using he.symm)
  refine ⟨e, he, isUnit_iff_ne_zero.2 h_det, fun i j ↦ ?_⟩
  have h_replace : B.updateCol i (C.col j) = C.submatrix id (Function.update e i j) := by
    ext k l
    by_cases h : l = i <;> simp [B, h, Function.update]
  have h_entry : (B⁻¹ * C) i j = (B.updateCol i (C.col j)).det / B.det := by
    calc _ = (B⁻¹ *ᵥ C.col j) i :=
      congrFun (Matrix.col_mul_eq_mulVec_col (M := B⁻¹) (N := C) (i := j)) i
    _ = _ := by
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec,
        ← Matrix.cramer_eq_adjugate_mulVec]
      simp [Matrix.cramer_apply, div_eq_mul_inv, mul_comm]
  rw [h_entry, h_replace, map_div₀, norm_div]
  have h_le := nnnorm_det_submatrix_le_maximalMinorNorm ι.iso.toRingHom C (Function.update e i j)
  rw [← he] at h_le
  exact (div_le_one (norm_pos_iff.mpr ((map_ne_zero ι.iso).2 h_det))).2 h_le

private lemma integral_inverse_minor_allMinorNorm
    {J : Type} [Fintype J] [DecidableEq J] (ι : PrimePadicIso)
    {B : Matrix J J ℂ} (hB : IsUnit B.det) (h_int : ∀ i j, ‖ι.iso (B i j)‖ ≤ 1) :
    allMinorNorm ι.iso.toRingHom (B⁻¹)ᵀ = ‖ι.iso.toRingHom B.det‖₊⁻¹ := by
  have h_inv : Bᵀ * (B⁻¹)ᵀ = 1 := by
    rw [← transpose_mul, nonsing_inv_mul B hB, transpose_one]
  have h_det : ‖ι.iso.toRingHom B.det‖₊ * allMinorNorm ι.iso.toRingHom (B⁻¹)ᵀ = 1 := by
    rw [← det_transpose B, allMinorNorm, ← maximalMinorNorm_mul_left, mul_fromCols, Matrix.mul_one,
      h_inv]
    apply le_antisymm
    · exact maximalMinorNorm_le_one ι.iso.toRingHom fun i j ↦ Sum.recOn j
        (fun k ↦ h_int k i) (fun k ↦ by by_cases h : i = k <;> simp [h])
    · have h : (fromCols Bᵀ (1 : Matrix J J ℂ)).submatrix id Sum.inr = 1 := rfl
      simpa only [h, det_one, map_one, nnnorm_one] using
        nnnorm_det_submatrix_le_maximalMinorNorm ι.iso.toRingHom (fromCols Bᵀ (1 : Matrix J J ℂ)) Sum.inr
  have h_pos : 0 < ‖ι.iso.toRingHom B.det‖₊ := by simpa using hB.ne_zero
  calc allMinorNorm ι.iso.toRingHom (B⁻¹)ᵀ =
      ‖ι.iso.toRingHom B.det‖₊⁻¹ *
        (‖ι.iso.toRingHom B.det‖₊ * allMinorNorm ι.iso.toRingHom (B⁻¹)ᵀ) := by
        rw [← mul_assoc, inv_mul_cancel₀ h_pos.ne', one_mul]
    _ = _ := by rw [h_det, mul_one]

/-- Choose columns of the augmented matrix with maximal full-row minor norm. They form a
basis of its integral column span. A vector lies in this span exactly when its coordinates
after applying the inverse basis matrix `U` have norm at most one. The all-minor norm of
`Uᵀ` is the reciprocal of the augmented matrix's maximal minor norm. -/
private lemma exists_augmentedInverse
    {J : Type} [Fintype J] [DecidableEq J] (ι : PrimePadicIso)
    (A : Matrix J J ι.integers) {a : ι.integers} (ha : (a : ℂ) ≠ 0) :
    let C := fromCols A (a • (1 : Matrix J J ι.integers))
    let B := C.map ι.integers.subtype
    ∃ U : Matrix J J ℂ,
      (∀ z : J → ℂ, (∀ j, ‖ι.iso ((U *ᵥ z) j)‖ ≤ 1) ↔
        ∃ w : J ⊕ J → ι.integers, z = fun i ↦ (C.mulVecLin w i : ℂ)) ∧
      allMinorNorm ι.iso.toRingHom Uᵀ = (maximalMinorNorm ι.iso.toRingHom B)⁻¹ := by
  let C := fromCols A (a • (1 : Matrix J J ι.integers))
  let B := C.map ι.integers.subtype
  have h_B : B = fromCols (A.map ι.integers.subtype) ((a : ℂ) • (1 : Matrix J J ℂ)) := by
    ext i (j | j)
    · simp [B, C]
    · by_cases h : i = j <;> simp [B, C, h]
  obtain ⟨e, he, h_det, h_integral⟩ :=
    exists_maximal_augmented_minor ι (A.map ι.integers.subtype) ha
  rw [← h_B] at he h_det h_integral
  let S := B.submatrix id e
  let M := C.submatrix id e
  let U := S⁻¹
  have hS : IsUnit S.det := h_det
  have hB_int (i j) : ‖ι.iso (B i j)‖ ≤ 1 := by
    rw [← ι.norm_place]
    exact (C i j).prop
  refine ⟨U, fun z ↦ ?_, ?_⟩
  · constructor
    · intro h_int
      let x (i : J) : ι.integers := ⟨(U *ᵥ z) i, (ι.norm_place _).trans_le (h_int i)⟩
      have h_range : M.mulVecLin.range ≤ C.mulVecLin.range := by
        rw [range_mulVecLin]
        refine Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦ ?_)
        exact ⟨Pi.single (e i) 1, by ext j; simp [M]⟩
      obtain ⟨w, hw⟩ := h_range (LinearMap.mem_range_self M.mulVecLin x)
      refine ⟨w, ?_⟩
      ext i
      have h_z : S *ᵥ (U *ᵥ z) = z := by
        rw [mulVec_mulVec, mul_nonsing_inv _ hS, one_mulVec]
      calc z i = (S *ᵥ (U *ᵥ z)) i := congrFun h_z.symm i
        _ = (M.mulVecLin x i : ℂ) := (ι.integers.subtype.map_mulVec M x i).symm
        _ = (C.mulVecLin w i : ℂ) := congrArg (fun u : J → ι.integers ↦ (u i : ℂ)) hw.symm
    · rintro ⟨w, rfl⟩ j
      have h_apply : (fun i ↦ (C.mulVecLin w i : ℂ)) =
          B *ᵥ (fun i ↦ (w i : ℂ)) := by
        funext i
        exact ι.integers.subtype.map_mulVec C w i
      rw [h_apply, mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦ ?_
      rw [norm_mul]
      apply (mul_le_mul (h_integral j i) _ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      rw [← ι.norm_place]
      exact (w i).prop
  · rw [integral_inverse_minor_allMinorNorm ι hS (fun i j ↦ hB_int i (e j)), he]

/-- In coordinates given by `ev` and the integral basis map `F`, augmenting the matrix
of `Y` with `aI` cuts out `Y(M) + aM`. The reciprocal of the largest augmented minor
is the colength norm of `M` in the resulting coordinates. -/
theorem exists_coordinateLattice_map_sup_smul
    {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]
    (ι : PrimePadicIso) (M : Submodule ι.integers V) (ev : V →ₗ[ℂ] I → ℂ)
    (F : (I → ι.integers) →ₗ[ι.integers] V) (h_inj : Function.Injective ev)
    (h_ev : ∀ x, ev (F x) = fun i ↦ (x i : ℂ))
    (hF : Function.Injective F) (h_range : F.range = M)
    (Y : Module.End ι.integers V) (A : Matrix I I ι.integers) (a : ι.integers)
    (ha : (a : ℂ) ≠ 0) (h_comm : F ∘ₗ A.mulVecLin = Y ∘ₗ F) :
    ∃ c : V →ₗ[ℂ] I → ℂ, coordinateLattice ι c = M.map Y ⊔ a • M ∧
      colengthNorm ι c M =
        ((maximalMinorNorm ι.iso.toRingHom
          ((fromCols A (a • (1 : Matrix I I ι.integers))).map ι.integers.subtype))⁻¹ : ℝ≥0) := by
  let O := ι.integers
  let S : Submodule O V := M.map Y ⊔ a • M
  let C := fromCols A (a • (1 : Matrix I I O))
  have h_S : C.mulVecLin.range.map F = S := by
    rw [Matrix.range_fromCols_smul_one, Submodule.map_sup, Submodule.map_pointwise_smul,
      Submodule.map_top, h_range, ← LinearMap.range_comp, h_comm, LinearMap.range_comp, h_range]
  obtain ⟨U, h_inverse, h_norm⟩ := exists_augmentedInverse ι A ha
  let c : V →ₗ[ℂ] I → ℂ := U.mulVecLin ∘ₗ ev
  have hc (φ : V) : φ ∈ coordinateLattice ι c ↔ φ ∈ S := by
    simp only [coordinateLattice_mem_iff, c, LinearMap.comp_apply, mulVecLin_apply]
    rw [h_inverse, ← h_S]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨C.mulVecLin w, ⟨w, rfl⟩, h_inj ?_⟩
      exact (h_ev _).trans hw.symm
    · rintro ⟨x, ⟨w, rfl⟩, rfl⟩
      exact ⟨w, h_ev _⟩
  let e : (I → O) ≃ₗ[O] M := (LinearEquiv.ofInjective F hF).trans (LinearEquiv.ofEq _ _ h_range)
  let b : Module.Basis I O M := (Pi.basisFun O I).map e
  have h_b : coordinateMatrix c (fun i ↦ ((b i : M) : V)) = Uᵀ := by
    ext i j
    have h_basis : ((b i : M) : V) = F (Pi.single i 1) := by
      simp [b, e]
    simp only [coordinateMatrix, of_apply, c, LinearMap.comp_apply, mulVecLin_apply, transpose_apply]
    rw [h_basis, h_ev]
    have h_single : (fun k : I ↦ ((Pi.single i (1 : O) : I → O) k : ℂ)) =
        (Pi.single i (1 : ℂ) : I → ℂ) := by
      ext k
      by_cases h : k = i <;> simp [h]
    rw [h_single]
    simp
  let κ : ℝ≥0∞ := ((maximalMinorNorm ι.iso.toRingHom (C.map ι.integers.subtype))⁻¹ : ℝ≥0)
  have h_κ : colengthNorm ι c M = κ := by
    rw [colengthNorm_eq_coordinateAllMinorNorm_basis ι c M b, coordinateAllMinorNorm, h_b, h_norm]
  exact ⟨c, Submodule.ext hc, h_κ⟩

end ProductFormula
