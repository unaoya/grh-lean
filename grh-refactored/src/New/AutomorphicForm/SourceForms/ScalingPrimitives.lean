module

public import New.AutomorphicForm.SourceForms.RamificationProjection

/-!
# Cyclic primitives for the scaling action

On the kernel of the cyclic sum, the explicit primitive writes the form as a
difference of a form and its translate by the scaling generator.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

namespace New

open Finset

/-- Sum of the first `r` geometric sums in the operator. -/
noncomputable def orbitPartialSums {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (r : ℕ) : Module.End ℂ V :=
  ∑ i ∈ range r, ∑ k ∈ range i, T ^ k

/-- A primitive for the cyclic difference `1 - T` on mean-zero vectors. -/
noncomputable def orbitPrimitive {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (r : ℕ) (φ : V) : V := (r : ℂ)⁻¹ • orbitPartialSums T r φ

/-- Let `T` be an endomorphism of a complex vector space with `T ^ r = 1`, where `r ≠ 0`. The
vectors `T ^ i φ`, `0 ≤ i < r`, have sum `0` if and only if `φ = ψ - T ψ` for the explicit
primitive `ψ`. -/
lemma orbitPrimitive_spec {V : Type*} [AddCommGroup V] [Module ℂ V]
    {T : Module.End ℂ V} {r : ℕ} (hr : (r : ℂ) ≠ 0) (hT : T ^ r = 1) (φ : V) :
    ∑ i ∈ range r, (T ^ i) φ = 0 ↔ φ = orbitPrimitive T r φ - T (orbitPrimitive T r φ) := by
  rw [← LinearMap.sum_apply]
  constructor
  · intro h_sum
    -- The operator `r - ∑ T ^ i` is the scalar `r` on `φ`, and `1 - T` divides it.
    let S := orbitPartialSums T r
    have hS : ∑ i ∈ range r, (1 - T ^ i) = (1 - T) * S := by
      unfold S orbitPartialSums
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (mul_neg_geom_sum T i).symm
    have h_scalar : (r : ℂ) • φ = S φ - T (S φ) :=
      calc
        (r : ℂ) • φ = (∑ i ∈ range r, (1 - T ^ i)) φ := by simp [h_sum, Nat.cast_smul_eq_nsmul]
        _ = S φ - T (S φ) := by simp [hS]
    change φ = (r : ℂ)⁻¹ • S φ - T ((r : ℂ)⁻¹ • S φ)
    rw [map_smul, ← smul_sub, ← h_scalar, inv_smul_smul₀ hr]
  · intro heq
    let ψ := orbitPrimitive T r φ
    calc
      (∑ i ∈ range r, T ^ i) φ = (∑ i ∈ range r, T ^ i) (ψ - T ψ) := congrArg _ heq
      _ = ((∑ i ∈ range r, T ^ i) * (1 - T)) ψ := by simp
      _ = 0 := by rw [geom_sum_mul_neg, hT, sub_self, LinearMap.zero_apply]

namespace Data

open Module

/-- Cyclic primitive of a form at the chosen scaling generator. -/
noncomputable def scalingPrimitive {P : Parameters} (D : Data P) {j : ℕ} (w : D.piNPlaces)
    (φ : D.LevelFormX j) :
    D.LevelFormX j :=
  orbitPrimitive (algFormCentralRep (D.scalingGenerator w)) (D.N - 1) φ

/-- Let `D` be admissible data for the parameters `P`, with CM field `E = D.E`, prime `N = D.N` and
integer `π = D.piN` of `E` with `π π̄ = N`, and let `w` be a prime dividing `π`. The finite adelic
unitary group of `X_j` acts by right translation (`algFormRep`) on the algebraic forms whose weight
at each infinite place `τ` has `D.columnCount τ h` columns of height `h` and last entry
`D.lastEntry j τ`. Let `φ` lie in the subspace (`levelSpace`) fixed by the level `D.levelX j`. The
finite idele `z_w = D.scalingGenerator w` is `1` off `w` and its conjugate, has order `N - 1` modulo
`w`, and acts through its scalar matrix (`scalarFin`). The translates of `φ` by `z_w ^ i`,
`0 ≤ i < N - 1`, have sum `0` if and only if `φ = ψ - z_w ψ` for a form `ψ` of the same weight and
level. -/
theorem scalingPrimitive_iff {P : Parameters} (D : Data P) {j : ℕ}
    (w : D.piNPlaces) (φ : D.LevelFormX j) :
    ∑ i ∈ range (D.N - 1), algFormRep D.columnCount (D.lastEntry j)
        (scalarFin (D.X j) (D.scalingGenerator w) ^ i) φ.val = 0 ↔
      φ.val = (D.scalingPrimitive w φ).val - algFormRep D.columnCount (D.lastEntry j)
          (scalarFin (D.X j) (D.scalingGenerator w)) (D.scalingPrimitive w φ).val := by
  -- The operator `T` of `z_w` on the forms of this level has `T ^ (N - 1) = 1`.
  let T : End ℂ (D.LevelFormX j) :=
    algFormCentralRep (D.scalingGenerator w)
  have h_iff := orbitPrimitive_spec (T := T) D.cast_N_sub_one_ne_zero
    (D.algFormCentralRep_scalingGenerator_pow w) φ
  simpa only [scalingPrimitive, T, Subtype.ext_iff, Submodule.coe_sum, Submodule.coe_sub,
    Submodule.coe_zero, ← map_pow, coe_algFormCentralRep_apply] using h_iff

/-- For admissible data `D`, let `π = D.piN` be the integer of `E` with `π π̄ = N`, the prime `D.N`.
The source forms `D.SourceForm` are the algebraic forms on the unitary group of `X_0`, of the weight
of `X_0`, fixed by the level `D.levelX 0`. For a prime `u` dividing `π` the chosen scaling
`z_u = D.scalingGenerator u` acts on them by right translation by its scalar matrix. Let `φ` be a
ramified source form: for each `u` its translates by `z_u ^ i`, `0 ≤ i < N - 1`, have sum `0`. Then
for each prime `w` dividing `π` there is a source form `ψ` with `φ = ψ - z_w ψ`. -/
lemma scalingPrimitive_spec {P : Parameters} (D : Data P) (w : D.piNPlaces)
    {φ : D.SourceForm} (hφ : φ ∈ D.RamifiedSourceForm) :
    φ.val = (D.scalingPrimitive w φ).val - algFormRep D.columnCount (D.lastEntry 0)
        (scalarFin (D.X 0) (D.scalingGenerator w)) (D.scalingPrimitive w φ).val := by
  have h_sum : (∑ i ∈ range (D.N - 1), D.centralRep (D.scalingGenerator w) ^ i) φ = 0 :=
    (Submodule.mem_iInf _).1 (D.ramifiedSourceForm_eq_iInf_ker ▸ hφ) w
  refine (D.scalingPrimitive_iff w φ).1 ?_
  simpa only [Subtype.ext_iff, LinearMap.sum_apply, Submodule.coe_sum, Submodule.coe_zero,
    ← map_pow, coe_centralRep_apply] using h_sum

end Data

end New
