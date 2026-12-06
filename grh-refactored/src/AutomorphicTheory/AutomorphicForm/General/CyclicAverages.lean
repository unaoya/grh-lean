module

public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.HeckeEigenforms

/-!
# Cyclic averages and kernels
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section


noncomputable section

namespace AutomorphicForm

open Finset Fintype Module Submodule

/-- The average `m⁻¹ • ∑ i < m, T ^ i` of the first `m` powers of `T`. -/
noncomputable def cyclicAverage {A : Type*} [Ring A] [Algebra ℂ A]
    (T : A) (m : ℕ) : A :=
  (m : ℂ)⁻¹ • ∑ i ∈ range m, T ^ i

/-- An algebra homomorphism sends the average of the powers of `T` to that of the powers of `ρ T`. -/
lemma map_cyclicAverage {A B : Type*} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    (ρ : A →ₐ[ℂ] B) (T : A) (m : ℕ) :
    ρ (cyclicAverage T m) = cyclicAverage (ρ T) m := by
  simp only [cyclicAverage, map_smul, map_sum, map_pow]

/-- If `T ^ m = 1` and `m ≠ 0`, the cyclic average squares to itself. -/
lemma cyclicAverage_isIdempotentElem {A : Type*} [Ring A] [Algebra ℂ A]
    {T : A} {m : ℕ} (hm : (m : ℂ) ≠ 0) (hT : T ^ m = 1) :
    IsIdempotentElem (cyclicAverage T m) := by
  let S : A := ∑ i ∈ range m, T ^ i
  have h_step : S * T = S := by
    have h := geom_sum_mul_neg T m
    rw [hT, sub_self, mul_sub, mul_one, sub_eq_zero] at h
    exact h.symm
  have h_pow (i : ℕ) : S * T ^ i = S := by
    induction i with
    | zero => rw [pow_zero, mul_one]
    | succ i ih => rw [pow_succ, ← mul_assoc, ih, h_step]
  have h_sq : S * S = (m : ℂ) • S := calc
    S * S = ∑ i ∈ range m, S * T ^ i := Finset.mul_sum _ _ _
    _ = (m : ℂ) • S := by
      simp only [h_pow, sum_const, card_range, Nat.cast_smul_eq_nsmul]
  calc
    cyclicAverage T m * cyclicAverage T m = ((m : ℂ)⁻¹ * (m : ℂ)⁻¹) • (S * S) :=
      smul_mul_smul_comm _ _ _ _
    _ = cyclicAverage T m := by
      rw [h_sq, smul_smul, mul_assoc, inv_mul_cancel₀ hm, mul_one, cyclicAverage]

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
    unfold orbitPrimitive
    rw [map_smul, ← smul_sub, ← h_scalar, inv_smul_smul₀ hr]
  · intro heq
    let ψ := orbitPrimitive T r φ
    calc
      (∑ i ∈ range r, T ^ i) φ = (∑ i ∈ range r, T ^ i) (ψ - T ψ) := congrArg _ heq
      _ = ((∑ i ∈ range r, T ^ i) * (1 - T)) ψ := by simp
      _ = 0 := by rw [geom_sum_mul_neg, hT, sub_self, LinearMap.zero_apply]

/-- In a representation of a commutative algebra, suppose each `y w` acts with period `r w`
and each `r w` is nonzero in the field. The common kernel of the geometric sums is the range of
the action of `∏ w, (1 - y w)`. -/
lemma iInf_ker_sum_pow_eq_range_of_algHom {𝕜 A V ι : Type*} [Field 𝕜] [CommRing A] [Algebra 𝕜 A]
    [AddCommGroup V] [Module 𝕜 V] [Fintype ι] (ρ : A →ₐ[𝕜] Module.End 𝕜 V)
    (y : ι → A) (r : ι → ℕ) (hr : ∀ w, (r w : 𝕜) ≠ 0)
    (hy : ∀ w, ρ (y w) ^ r w = 1) :
    ⨅ w : ι, LinearMap.ker (∑ i ∈ range (r w), ρ (y w) ^ i) =
      (ρ (∏ w : ι, (1 - y w))).range := by
  classical
  let σ (w : ι) : A := ∑ i ∈ range (r w), y w ^ i
  have h_mem (φ : V) :
      φ ∈ ⨅ w : ι, LinearMap.ker (∑ i ∈ range (r w), ρ (y w) ^ i) ↔ ∀ w, ρ (σ w) φ = 0 := by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, σ, map_sum, map_pow]
  refine le_antisymm (fun φ hφ ↦ ?_) ?_
  · -- On the common kernel, `r w - σ w` acts as multiplication by `r w`.
    have h_scalar (s : Finset ι) :
        ρ (∏ w ∈ s, ((r w : A) - σ w)) φ = (∏ w ∈ s, (r w : 𝕜)) • φ := by
      induction s using cons_induction with
      | empty => simp
      | cons w s hw ih =>
        have h_factor : ρ ((r w : A) - σ w) φ = (r w : 𝕜) • φ := by
          simp [(h_mem φ).1 hφ w, Nat.cast_smul_eq_nsmul]
        simp only [prod_cons, map_mul, Module.End.mul_apply, ih, map_smul, h_factor, ← mul_smul]
        rw [mul_comm]
    have h_dvd (w : ι) : 1 - y w ∣ (r w : A) - σ w := by
      have h_sum : (r w : A) - σ w = ∑ i ∈ range (r w), (1 - y w ^ i) := by simp [σ]
      rw [h_sum]
      exact dvd_sum fun i _ ↦ one_sub_dvd_one_sub_pow (y w) i
    obtain ⟨q, hq⟩ : ∏ w, (1 - y w) ∣ ∏ w, ((r w : A) - σ w) :=
      prod_dvd_prod_of_dvd _ _ fun w _ ↦ h_dvd w
    have h_nonzero : (∏ w, (r w : 𝕜)) ≠ 0 := prod_ne_zero_iff.2 fun w _ ↦ hr w
    rw [← smul_mem_iff _ h_nonzero, ← h_scalar univ, hq, map_mul]
    exact ⟨ρ q φ, (Module.End.mul_apply _ _ φ).symm⟩
  · rintro _ ⟨ψ, rfl⟩
    refine (h_mem _).2 fun w ↦ ?_
    have h_zero : ρ (σ w * (1 - y w)) = 0 := by
      rw [geom_sum_mul_neg, map_sub, map_one, map_pow, hy, sub_self]
    rw [← Module.End.mul_apply, ← map_mul, prod_eq_mul_prod_compl w, ← mul_assoc, map_mul, h_zero,
      zero_mul, LinearMap.zero_apply]

/-- Let `π` be a complex representation of a commutative group and `z w` a finite family of
elements with `π (z w) ^ r = 1`, where `r ≠ 0`. The vectors whose translates by `z w ^ i`,
`0 ≤ i < r`, have sum `0` for each `w` are the image of the product of the operators `1 - z w`. -/
lemma iInf_ker_sum_pow_eq_range {G V ι : Type*} [CommGroup G] [AddCommGroup V] [Module ℂ V]
    [Fintype ι] (π : Representation ℂ G V) (z : ι → G) {r : ℕ} (hr : (r : ℂ) ≠ 0)
    (hz : ∀ w : ι, π (z w) ^ r = 1) :
    ⨅ w : ι, LinearMap.ker (∑ i ∈ range r, π (z w) ^ i) =
      (π.asAlgebraHom (∏ w : ι, (1 - .of ℂ G (z w)))).range := by
  simpa only [Representation.asAlgebraHom_of] using
    iInf_ker_sum_pow_eq_range_of_algHom π.asAlgebraHom (fun w ↦ MonoidAlgebra.of ℂ G (z w))
      (fun _ ↦ r) (fun _ ↦ hr) (by simpa only [Representation.asAlgebraHom_of] using hz)

/-- The kernel of a product of two endomorphisms of a finite-dimensional space has dimension at most
the sum `finrank ℂ f.ker + finrank ℂ g.ker`. -/
lemma finrank_ker_mul_le {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (f g : End ℂ V) : finrank ℂ (f * g).ker ≤ finrank ℂ f.ker + finrank ℂ g.ker := by
  have h_rank : Module.rank ℂ (f.ker.comap g) ≤ Module.rank ℂ f.ker + Module.rank ℂ g.ker := by
    simpa only [Cardinal.lift_id] using g.lift_rank_comap_le f.ker
  simp only [← finrank_eq_rank] at h_rank
  rw [End.mul_eq_comp, LinearMap.ker_comp]
  exact_mod_cast h_rank

section CyclicAverageComplementProduct

variable {A V I : Type*} [CommRing A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V] [Fintype I]
  (ρ : A →ₐ[ℂ] Module.End ℂ V) (z : I → A) (r : I → ℕ)

/-- The action of the product of the complements of the cyclic averages of `z w`
for the periods `r w`. -/
def cyclicAverageComplementProduct : Module.End ℂ V :=
  ρ (∏ w, (1 - cyclicAverage (z w) (r w)))

/-- If each `z w` acts with period `r w` and `r w` is nonzero, the product of the
complements of the cyclic averages projects onto the common kernel of the cyclic sums. -/
lemma isProj_cyclicAverageComplementProduct
    (hr : ∀ w, (r w : ℂ) ≠ 0) (hz : ∀ w, ρ (z w) ^ r w = 1) :
    LinearMap.IsProj (⨅ w : I, LinearMap.ker (∑ i ∈ range (r w), ρ (z w) ^ i))
      (cyclicAverageComplementProduct ρ z r) := by
  classical
  let factor (w : I) : A := 1 - cyclicAverage (z w) (r w)
  let q (w : I) : Module.End ℂ V := cyclicAverage (ρ (z w)) (r w)
  have h_factor (w : I) : ρ (factor w) = 1 - q w := by
    simp only [factor, q, map_sub, map_one, map_cyclicAverage]
  have h_ker (w : I) (φ : V) :
      q w φ = 0 ↔ (∑ i ∈ range (r w), ρ (z w) ^ i) φ = 0 := by
    simp only [q, cyclicAverage, LinearMap.smul_apply, smul_eq_zero, inv_ne_zero (hr w), false_or]
  constructor
  · intro ψ
    refine (Submodule.mem_iInf _).2 fun w ↦ LinearMap.mem_ker.mpr ((h_ker w _).1 ?_)
    have hq : IsIdempotentElem (q w) := cyclicAverage_isIdempotentElem (hr w) (hz w)
    rw [cyclicAverageComplementProduct, prod_eq_mul_prod_compl w, map_mul, h_factor,
      ← Module.End.mul_apply, ← mul_assoc, hq.mul_one_sub_self, zero_mul, LinearMap.zero_apply]
  · intro φ hφ
    have h_fixed (s : Finset I) : ρ (∏ w ∈ s, factor w) φ = φ := by
      induction s using cons_induction with
      | empty => simp only [Finset.prod_empty, map_one, Module.End.one_apply]
      | cons w s hw ih =>
        have h_zero : q w φ = 0 := (h_ker w φ).2 ((Submodule.mem_iInf _).1 hφ w)
        simp only [prod_cons, map_mul, Module.End.mul_apply, ih, h_factor,
          LinearMap.sub_apply, Module.End.one_apply, h_zero, sub_zero]
    exact h_fixed univ

end CyclicAverageComplementProduct

end AutomorphicForm

end
