module

public import NumberTheory.ProductFormula.MinorNorm
public import NumberTheory.ProductFormula.PrimePadicIso

/-! # Coordinate lattices and minor norms of families

## Relation to the literature

Source: new. Definitions and estimates set up for this proof.
-/

open Analysis MatrixAlgebra NumberFields

@[expose] public section


open scoped NNReal ENNReal

namespace ProductFormula

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {I J : Type*}

/-- The lattice cut out by the condition that every coordinate lies in the valuation ring. -/
noncomputable def coordinateLattice (ι : PrimePadicIso) (c : V →ₗ[ℂ] J → ℂ) :
    Submodule ι.integers V :=
  (Submodule.pi Set.univ fun _ : J ↦
    (⊤ : Submodule ι.integers ι.integers).map (Algebra.linearMap ι.integers ℂ)).comap
      (c.restrictScalars ι.integers)

lemma coordinateLattice_mem_iff (ι : PrimePadicIso) (c : V →ₗ[ℂ] J → ℂ) (v : V) :
    v ∈ coordinateLattice ι c ↔ ∀ j, ‖ι.iso (c v j)‖ ≤ 1 := by
  have h_mem (z : ℂ) : z ∈ ι.integers ↔ ‖ι.iso z‖ ≤ 1 := by
    rw [← ι.norm_place]
    rfl
  simp only [coordinateLattice, Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, true_implies,
    LinearMap.restrictScalars_apply, Submodule.mem_map, Submodule.mem_top, true_and]
  constructor
  · intro h j
    obtain ⟨x, hx⟩ := h j
    exact (h_mem _).1 (hx ▸ x.property)
  · intro h j
    exact ⟨⟨_, (h_mem _).2 (h j)⟩, rfl⟩

/-- Rows are vectors of the family, with the coordinates of each vector in the columns. -/
def coordinateMatrix (c : V →ₗ[ℂ] J → ℂ) (x : I → V) : Matrix I J ℂ :=
  Matrix.of fun i j ↦ c (x i) j

variable [Fintype I] [DecidableEq I] [Fintype J]

/-- The norm of the largest minor using the full family. -/
noncomputable def coordinateMinorNorm (ι : PrimePadicIso) (c : V →ₗ[ℂ] J → ℂ)
    (x : I → V) : ℝ≥0 :=
  Matrix.maximalMinorNorm ι.iso.toRingHom (coordinateMatrix c x)

/-- The largest minor norm among all subfamilies, including the empty family. -/
noncomputable def coordinateAllMinorNorm (ι : PrimePadicIso) (c : V →ₗ[ℂ] J → ℂ)
    (x : I → V) : ℝ≥0 :=
  Matrix.allMinorNorm ι.iso.toRingHom (coordinateMatrix c x)

/-- The supremum of the full-family minor norms of finite families in the module. -/
noncomputable def colengthNorm (ι : PrimePadicIso) (c : V →ₗ[ℂ] J → ℂ)
    (M : Submodule ι.integers V) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (x : Fin n → M),
    (coordinateMinorNorm ι c (fun i ↦ (x i : V)) : ℝ≥0∞)

omit [DecidableEq I] [Fintype J] in
/-- In coordinates, row combinations of a family are given by left matrix multiplication. -/
lemma coordinateMatrix_sum_smul (c : V →ₗ[ℂ] J → ℂ) {I' : Type*}
    (U : Matrix I' I ℂ) (x : I → V) :
    coordinateMatrix c (fun i ↦ ∑ j, U i j • x j) = U * coordinateMatrix c x := by
  ext i j
  simp [coordinateMatrix, Matrix.mul_apply, map_sum, map_smul]

/-- On the supplied subspace, a linear map preserving integral vectors cannot increase the
all-minor norm of a family. Apply one integral row operation to the whole family. -/
lemma coordinateAllMinorNorm_map_le
    {W : Type} [AddCommGroup W] [Module ℂ W] {K : Type*} [Fintype K]
    (ι : PrimePadicIso) {c : V →ₗ[ℂ] J → ℂ} {c' : W →ₗ[ℂ] K → ℂ}
    (f : V →ₗ[ℂ] W) (U : Submodule ℂ V)
    (hf : ∀ x ∈ U, x ∈ coordinateLattice ι c → f x ∈ coordinateLattice ι c')
    (x : I → V) (hx : ∀ i, x i ∈ U) :
    coordinateAllMinorNorm ι c' (f ∘ x) ≤ coordinateAllMinorNorm ι c x := by
  obtain ⟨B, hB, hBx, h_det⟩ := Matrix.exists_integral_rows_with_det_mul_allMinorNorm_eq_one
    ι.iso.toRingHom (coordinateMatrix c x)
  let y (i : I) := ∑ j, B i j • x j
  have hy (i : I) : y i ∈ U := U.sum_mem fun j _ ↦ U.smul_mem _ (hx j)
  have hy_int (i : I) : y i ∈ coordinateLattice ι c :=
    (coordinateLattice_mem_iff ι c _).2 fun j ↦ by
      have h_eq : c (y i) j = (B * coordinateMatrix c x) i j :=
        congrFun (congrFun (coordinateMatrix_sum_smul c B x) i) j
      rw [h_eq]
      exact hBx i j
  have hf_int (i : I) : f (y i) ∈ coordinateLattice ι c' := hf _ (hy i) (hy_int i)
  have h_image : coordinateMatrix c' (fun i ↦ f (y i)) =
      B * coordinateMatrix c' (f ∘ x) := by
    simpa only [y, map_sum, map_smul, Function.comp_apply] using coordinateMatrix_sum_smul c' B (f ∘ x)
  have h_le : ‖ι.iso.toRingHom B.det‖₊ * coordinateAllMinorNorm ι c' (f ∘ x) ≤ 1 := by
    apply Matrix.nnnorm_det_mul_allMinorNorm_le_one ι.iso.toRingHom hB
    rw [← h_image]
    exact fun i j ↦ (coordinateLattice_mem_iff ι c' _).1 (hf_int i) j
  have h_pos : 0 < ‖ι.iso.toRingHom B.det‖₊ := by
    by_contra! h
    rw [le_antisymm h zero_le, zero_mul] at h_det
    exact zero_ne_one h_det
  exact (mul_le_mul_iff_right₀ h_pos).mp (h_le.trans_eq h_det.symm)

/-- The empty family has norm one and is among the families defining the colength. -/
lemma one_le_colengthNorm (ι : PrimePadicIso) (c : V →ₗ[ℂ] J → ℂ)
    (M : Submodule ι.integers V) : 1 ≤ colengthNorm ι c M := by
  let x : Fin 0 → M := fun i ↦ Fin.elim0 i
  have h : (coordinateMinorNorm ι c (fun i ↦ (x i : V)) : ℝ≥0∞) ≤ colengthNorm ι c M :=
    le_iSup_of_le (0 : ℕ) (le_iSup_of_le x le_rfl)
  simpa only [coordinateMinorNorm, Matrix.maximalMinorNorm_of_isEmpty, ENNReal.coe_one] using h

/-- The all-minor norm of a finite family in the module is at most the colength norm:
the subfamily realizing its largest minor is one of the families in the supremum. -/
lemma coordinateAllMinorNorm_le_colengthNorm (ι : PrimePadicIso) (c : V →ₗ[ℂ] J → ℂ)
    (M : Submodule ι.integers V) (x : I → M) :
    (coordinateAllMinorNorm ι c (fun i ↦ (x i : V)) : ℝ≥0∞) ≤ colengthNorm ι c M := by
  obtain ⟨n, r, f, h⟩ := Matrix.exists_submatrix_norm_eq_allMinorNorm ι.iso.toRingHom
    (coordinateMatrix c (fun i ↦ (x i : V)))
  let y : Fin n → M := x ∘ r
  have h_bound := Matrix.nnnorm_det_submatrix_le_maximalMinorNorm ι.iso.toRingHom
    (coordinateMatrix c (fun i ↦ (y i : V))) f
  have h' : coordinateAllMinorNorm ι c (fun i ↦ (x i : V)) ≤
      coordinateMinorNorm ι c (fun i ↦ (y i : V)) :=
    h.ge.trans h_bound
  exact (ENNReal.coe_le_coe.2 h').trans (le_iSup_of_le n (le_iSup_of_le y le_rfl))

/-- A basis realizes the colength norm. The other finite families are produced from
the basis by integral rectangular row operations. -/
lemma colengthNorm_eq_coordinateAllMinorNorm_basis (ι : PrimePadicIso)
    (c : V →ₗ[ℂ] J → ℂ) (M : Submodule ι.integers V) (b : Module.Basis I ι.integers M) :
    colengthNorm ι c M = (coordinateAllMinorNorm ι c (fun i ↦ (b i : V)) : ℝ≥0∞) := by
  refine le_antisymm ?_ (coordinateAllMinorNorm_le_colengthNorm ι c M b)
  refine iSup_le fun n ↦ iSup_le fun x ↦ ENNReal.coe_le_coe.2 ?_
  let A : Matrix (Fin n) I ℂ := Matrix.of fun i j ↦ ((b.repr (x i) j : ι.integers) : ℂ)
  have h_int (i j) : ‖ι.iso (A i j)‖ ≤ 1 := by
    rw [← ι.norm_place]
    exact (b.repr (x i) j).property
  have h_row (i : Fin n) : (x i : V) = ∑ j, A i j • (b j : V) := by
    calc (x i : V) = ((∑ j, b.repr (x i) j • b j : M) : V) :=
          congrArg (fun v : M ↦ (v : V)) (b.sum_repr (x i)).symm
      _ = _ := by
        rw [Submodule.coe_sum]
        rfl
  have h_mat : coordinateMatrix c (fun i ↦ (x i : V)) = A * coordinateMatrix c (fun j ↦ (b j : V)) := by
    rw [← coordinateMatrix_sum_smul]
    exact congrArg (coordinateMatrix c) (funext h_row)
  unfold coordinateMinorNorm coordinateAllMinorNorm
  rw [h_mat]
  exact Matrix.maximalMinorNorm_mul_left_le_allMinorNorm ι.iso.toRingHom h_int _

end ProductFormula
