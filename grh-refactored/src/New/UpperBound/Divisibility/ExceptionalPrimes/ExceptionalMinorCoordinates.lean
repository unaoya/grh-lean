module

public import New.UpperBound.Divisibility.SourceMinorCoordinates
public import NumberTheory.ProductFormula.TruncatedColength
import New.UpperBound.Divisibility.ExceptionalPrimes.MarkOperator

/-! # Coordinates of the marked Hecke image at exceptional primes -/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ProductFormula

open HeckeColength

noncomputable section

open scoped NNReal ENNReal Pointwise

namespace New

open Finset Matrix Submodule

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


/-- An integral coordinate map identifies an image colength with the bound on its
truncated matrix colength. For a single edge, the elementary divisor bound supplies the
divisibility certificate. -/
private lemma exists_matrix_truncatedColength_le_of_isOntoUpToColength
    {O I V : Type*} [CommRing O] [Fintype I] [DecidableEq I] [AddCommGroup V] [Module O V]
    {p m : ℕ} (hp : 1 < p) (v : Valuation O ℝ≥0)
    (h_integral : ∀ z : O, v z ≤ 1) (hv : v (p : O) = (p : ℝ≥0)⁻¹)
    (M : Submodule O V) (F : (I → O) →ₗ[O] V)
    (hF : Function.Injective F) (h_range : F.range = M)
    (Y : Module.End O V) {cost : ℝ} (hY : IsOntoUpToColength (p : O) M m Y cost) :
    ∃ A : Matrix I I O, F ∘ₗ A.mulVecLin = Y ∘ₗ F ∧
      truncatedColength p v A ((p : O) ^ m) ≤ cost := by
  obtain ⟨h_keep, l, hl, h_colength⟩ := hY
  let e : (I → O) ≃ₗ[O] M := (LinearEquiv.ofInjective F hF).trans (LinearEquiv.ofEq _ _ h_range)
  let Y₀ : Module.End O M := (Y.comp M.subtype).codRestrict M
    (fun x ↦ h_keep ⟨x, x.prop, rfl⟩)
  let A := LinearMap.toMatrix' (e.symm.toLinearMap ∘ₗ Y₀ ∘ₗ e.toLinearMap)
  have h_comm : F ∘ₗ A.mulVecLin = Y ∘ₗ F := by
    apply LinearMap.ext
    intro x
    calc
      F (A.mulVecLin x) = ((e (e.symm (Y₀ (e x))) : M) : V) :=
        congrArg F (LinearMap.toMatrix'_mulVec _ x)
      _ = (Y₀ (e x) : V) := by rw [e.apply_symm_apply]
      _ = Y (F x) := rfl
  let N : Submodule O (I → O) := A.mulVecLin.range ⊔ (p : O) ^ m • ⊤
  have h_image : N.map F = M.map Y ⊔ (p : O) ^ m • M := by
    dsimp only [N]
    rw [Submodule.map_sup, Submodule.map_pointwise_smul, Submodule.map_top, h_range,
      ← LinearMap.range_comp, h_comm, LinearMap.range_comp, h_range]
  have h_bound : ColengthDvd ⊤ N ((p : O) ^ l) := by
    refine h_colength.comap F (fun x _ ↦ ?_) fun x _ hx ↦ ?_
    · rw [← h_range]
      exact ⟨x, rfl⟩
    · rw [← h_image] at hx
      obtain ⟨y, hy, h_eq⟩ := hx
      exact (hF h_eq) ▸ hy
  exact ⟨A, h_comm, (truncatedColength_le_of_colengthDvd A hp v h_integral hv h_bound).trans hl⟩

namespace Data

open scoped Classical in
private lemma IsMarked.exists_truncatedColengthMatrix_pow {P : Parameters} {D : Data P}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ)
    (v : Valuation embValRing ℝ≥0) (h_integral : ∀ z : embValRing, v z ≤ 1)
    (hv : v (p : embValRing) = (p : ℝ≥0)⁻¹)
    (F : (D.SourceValueIndex → embValRing) →ₗ[embValRing] D.SourceForm)
    (hF : Function.Injective F) (h_range : F.range = D.IntegralSourceForm) :
    ∃ A : Matrix D.SourceValueIndex D.SourceValueIndex embValRing,
      F ∘ₗ A.mulVecLin = (hΛ.scaledHeckeOperatorProduct ^ D.m) ∘ₗ F ∧
      truncatedColength p v A ((p : embValRing) ^ D.collisionExponent p) ≤
        D.markedColengthLoss Λ * Module.finrank ℂ D.SourceForm := by
  classical
  let m := D.collisionExponent p
  let a : embValRing := (p : embValRing) ^ m
  let cost (l : FinPlace D.E) : ℝ :=
    12 * D.heckeScalingExponent l / (D.m * p) + 1 / (D.m ^ 2 * D.f) * m
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have h_edge (l : Λ) : ∃ A : Matrix D.SourceValueIndex D.SourceValueIndex embValRing,
      F ∘ₗ A.mulVecLin = hΛ.scaledHeckeOperator l ∘ₗ F ∧
      truncatedColength p v A a ≤ cost l * Module.finrank ℂ D.SourceForm :=
    exists_matrix_truncatedColength_le_of_isOntoUpToColength hp v h_integral hv
      _ F hF h_range _ (hΛ.isOntoUpToColength_scaledHeckeOperator m l.prop)
  have h_list (L : List Λ) : ∃ A : Matrix D.SourceValueIndex D.SourceValueIndex embValRing,
      F ∘ₗ A.mulVecLin = (L.map hΛ.scaledHeckeOperator).prod ∘ₗ F ∧
      truncatedColength p v A a ≤ (L.map fun l : Λ ↦ cost l * Module.finrank ℂ D.SourceForm).sum := by
    induction L with
    | nil =>
      have h_one := truncatedMinorNorm_diagonal v h_integral (fun _ : D.SourceValueIndex ↦
        (1 : embValRing)) a
      rw [diagonal_one] at h_one
      simp only [map_one, max_eq_left (h_integral a), Finset.prod_const_one] at h_one
      refine ⟨1, ?_, ?_⟩
      · simp [Module.End.one_eq_id]
      · simp [truncatedColength, h_one]
    | cons l L ih =>
      obtain ⟨A, hA, hA_le⟩ := h_edge l
      obtain ⟨B, hB, hB_le⟩ := ih
      refine ⟨A * B, ?_, ?_⟩
      · simp only [mulVecLin_mul, List.map_cons, List.prod_cons, Module.End.mul_eq_comp]
        rw [← LinearMap.comp_assoc, hA, LinearMap.comp_assoc, hB, LinearMap.comp_assoc]
      · exact (truncatedColength_mul_le hp v h_integral hv m A B).trans
          (by simpa only [List.map_cons, List.sum_cons] using add_le_add hA_le hB_le)
  let L : List Λ := (List.replicate D.m Λ.attach.toList).flatten
  have h_prod :
      (L.map hΛ.scaledHeckeOperator).prod = hΛ.scaledHeckeOperatorProduct ^ D.m := by
    simp [L, IsMarked.scaledHeckeOperatorProduct]
  have h_cost : (L.map fun l : Λ ↦ cost l * Module.finrank ℂ D.SourceForm).sum =
      (D.m * ∑ l ∈ Λ, cost l) * Module.finrank ℂ D.SourceForm := by
    rw [← Λ.sum_attach, mul_assoc, sum_mul, ← sum_map_toList]
    simp [L, List.sum_flatten]
  obtain ⟨A, h_A, h_le⟩ := h_list L
  rw [h_prod] at h_A
  rw [h_cost] at h_le
  exact ⟨A, h_A, h_le⟩

end Data


namespace Data

variable {P : Parameters} (D : Data P)

open Matrix in
/-- At a small exceptional prime, take the maximal minor of the augmentation of the matrix of
the marked Hecke product. Its reciprocal measures the colength on the full integral source,
and bounds the minor norm on the ramified submodule. -/
lemma exists_exceptionalSourceCoordinates (ι : PrimePadicIso)
    (hm : (ι.prime : ℕ) ∈ D.smallNonsplitPrimes) (he : D.IsExceptional ι.prime) :
    ∃ (cs : D.RamifiedSourceForm →ₗ[ℂ] D.SourceValueIndex → ℂ) (κ : ℝ≥0∞),
      (∀ φ : D.RamifiedSourceForm, φ ∈ coordinateLattice ι cs →
        letI := ι.place; φ.val ∈ D.localSourceModule ι.prime) ∧
      colengthNorm ι cs (D.integralRamifiedAt ι) ≤ κ ∧
      κ ≤ ENNReal.ofReal (((ι.prime : ℕ) : ℝ) ^ (D.allowedLoss ι.prime * Module.finrank ℂ D.SourceForm)) := by
  classical
  let : PadicPlace ι.prime := ι.place
  let p : ℕ := ι.prime
  let O := ι.integers
  let I := D.SourceValueIndex
  let M := D.IntegralSourceForm
  let hΛ := D.fullMark_spec (mem_smallNonsplitPrimes_iff_isSmallNonsplit.1 hm).1 he
  let Y : Module.End O D.SourceForm := hΛ.scaledHeckeOperatorProduct ^ D.m
  let a : O := (p : O) ^ D.collisionExponent p
  let S : Submodule O D.SourceForm := M.map Y ⊔ a • M
  have hm' : p ∈ D.smallNonsplitPrimes := hm
  have he' : D.IsExceptional p := he
  have h_local : D.localSourceModule p = S := by
    simp only [localSourceModule, hm', he', dite_true]
    rfl
  obtain ⟨r, hr, h_r⟩ := exists_reps_integralAbove (K := D.levelX 0) p
  let ev := D.sourceValueCoordAt r
  let F : (I → O) →ₗ[O] D.SourceForm :=
    Columns.sourceFormOfValues hr ∘ₗ (LinearEquiv.curry O O _ _).toLinearMap
  have h_ev (x : I → O) : ev (F x) = fun i ↦ (x i : ℂ) := by
    funext j
    exact congrFun (Columns.sourceFormOfValues_apply_rep hr
      ((LinearEquiv.curry O O _ _) x) j.1) j.2
  have h_inj : Function.Injective ev := by
    intro φ ψ h
    apply levelSpace_ext_doubleCosets hr
    intro x
    funext j
    exact congrFun h (x, j)
  have hF : Function.Injective F := by
    intro x y h
    funext i
    apply Subtype.ext
    exact congrFun ((h_ev x).symm.trans ((congrArg ev h).trans (h_ev y))) i
  have h_range : F.range = M := by
    simp only [F]
    rw [LinearMap.range_comp,
      LinearMap.range_eq_top.2 (LinearEquiv.curry O O _ _).surjective, Submodule.map_top]
    exact Columns.range_sourceFormOfValues hr h_r
  let e : (I → O) ≃ₗ[O] M := (LinearEquiv.ofInjective F hF).trans (LinearEquiv.ofEq _ _ h_range)
  obtain ⟨A, h_comm, h_trunc⟩ := hΛ.toIsMarked.exists_truncatedColengthMatrix_pow
    ι.integerValuation ι.integerValuation_le_one ι.integerValuation_prime F hF h_range
  have h_bound : truncatedColength p ι.integerValuation A a ≤
      D.allowedLoss p * Module.finrank ℂ D.SourceForm := by
    refine h_trunc.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    rw [D.allowedLoss_eq_exceptional hm' he']
    exact D.markedColengthLoss_le_exceptionalPrimeLoss hΛ.isSmallNonsplit he'
  let C := fromCols A (a • (1 : Matrix I I O))
  have h_S : C.mulVecLin.range.map F = S := by
    rw [Matrix.range_fromCols_smul_one, Submodule.map_sup, Submodule.map_pointwise_smul,
      Submodule.map_top, h_range, ← LinearMap.range_comp, h_comm, LinearMap.range_comp, h_range]
  have ha : (a : ℂ) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast ι.prime.prop.ne_zero)
  obtain ⟨U, h_inverse, h_norm⟩ := exists_augmentedInverse ι A ha
  let c : D.SourceForm →ₗ[ℂ] I → ℂ := U.mulVecLin ∘ₗ ev
  have hc (φ : D.SourceForm) : φ ∈ coordinateLattice ι c ↔ φ ∈ S := by
    simp only [coordinateLattice_mem_iff, c, LinearMap.comp_apply, mulVecLin_apply]
    rw [h_inverse, ← h_S]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨C.mulVecLin w, ⟨w, rfl⟩, h_inj ?_⟩
      exact (h_ev _).trans hw.symm
    · rintro ⟨x, ⟨w, rfl⟩, rfl⟩
      exact ⟨w, h_ev _⟩
  let b : Module.Basis I O M := (Pi.basisFun O I).map e
  have h_b : coordinateMatrix c (fun i ↦ ((b i : M) : D.SourceForm)) = Uᵀ := by
    ext i j
    have h_basis : ((b i : M) : D.SourceForm) = F (Pi.single i 1) := by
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
  let cs := c.comp D.RamifiedSourceForm.subtype
  have h_restrict : colengthNorm ι cs (D.integralRamifiedAt ι) ≤ colengthNorm ι c M := by
    refine iSup_le fun n ↦ iSup_le fun x ↦ ?_
    exact le_iSup_of_le n (le_iSup_of_le (fun i ↦ (⟨(x i).val.val, (x i).prop⟩ : M)) le_rfl)
  refine ⟨cs, κ, fun φ hφ ↦ ?_, h_restrict.trans_eq h_κ, ?_⟩
  · rw [h_local]
    exact (hc φ.val).1 hφ
  · have h_κ_power : κ =
        (((p : ℝ≥0) ^ truncatedColength p ι.integerValuation A a : ℝ≥0) : ℝ≥0∞) :=
      congrArg ((↑) : ℝ≥0 → ℝ≥0∞)
        (augmented_minor_inv_eq_rpow_truncatedColength ι A (D.collisionExponent p))
    rw [h_κ_power, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_rpow, NNReal.coe_natCast]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ι.prime.prop.one_le) h_bound)


end Data

end New

end
