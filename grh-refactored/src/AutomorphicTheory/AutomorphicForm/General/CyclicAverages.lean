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

end AutomorphicForm

end
