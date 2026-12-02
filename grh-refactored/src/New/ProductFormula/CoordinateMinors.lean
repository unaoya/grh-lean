module

public import New.LinearAlgebra.MinorNorm

/-! # Coordinate lattices and minor norms of families -/

@[expose] public section

open scoped NNReal ENNReal

namespace New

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
  Matrix.maximalMinorNorm ι (coordinateMatrix c x)

/-- The largest minor norm among all subfamilies, including the empty family. -/
noncomputable def coordinateAllMinorNorm (ι : PrimePadicIso) (c : V →ₗ[ℂ] J → ℂ)
    (x : I → V) : ℝ≥0 :=
  Matrix.allMinorNorm ι (coordinateMatrix c x)

/-- The supremum of the full-family minor norms of finite families in the module. -/
noncomputable def colengthNorm (ι : PrimePadicIso) (c : V →ₗ[ℂ] J → ℂ)
    (M : Submodule ι.integers V) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (x : Fin n → M),
    (coordinateMinorNorm ι c (fun i ↦ (x i : V)) : ℝ≥0∞)

end New
