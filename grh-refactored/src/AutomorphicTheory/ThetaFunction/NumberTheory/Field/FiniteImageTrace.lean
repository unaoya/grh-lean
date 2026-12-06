module

public import AutomorphicTheory.ThetaFunction.Weil.Construction.TightFrames
public import NumberTheory.CyclotomicTower.NumberTheory.Field.WeilData

/-!
# Finite images and relative traces in the cyclotomic field

The finite image of `x` is `α⁻¹ x`. The relative trace to the imaginary quadratic field
is the sum over embeddings of the CM type, and it sends the inverse different to the
integers. These descriptions make the Hermitian products of vectors with integral
finite images integral in the base field.
-/

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section


open Finset ComplexConjugate NumberField

namespace ThetaFunction
end ThetaFunction
namespace CyclotomicTower.Parameters
open ThetaFunction

variable {P : Parameters} {s : ℕ}

/-- The trace of `z` from `E` to `K`, as a complex number, is the sum of its images under the
embeddings of the CM type. -/
lemma coe_trace_eq_sum (z : P.E s) :
    Algebra.trace P.K (P.E s) z = ∑ τ : InfinitePlace (P.E s), Φ τ z := by
  -- Apply `Φ 1`, which fixes `K`, to the trace as a sum over the Galois group.
  rw [← P.phi_algebraMap s 1, trace_eq_sum_automorphisms, map_sum,
    ← (P.galOfPlace s).toEquiv.sum_comp]
  simp [← phi_mul]

/-- The finite image of `x` in `E` is the adele `α⁻¹ x`, with `α = P.α s` the idele of `𝔞₀`. -/
lemma finiteImage_id_eq_inv_alpha_mul (x : P.E s) :
    finiteImage id x = (P.α s)⁻¹.val * algebraMap (P.E s) (𝔸f (P.E s)) x := rfl

/-- If `z P'(ζ)` is integral, where `P'(ζ) = relDifferentGen` generates the different of `E / K`,
then the trace of `z` from `E` to `K` is an integer of `K`. -/
lemma isIntegral_relativeTrace {z : P.E s}
    (hz : IsIntegral ℤ (z * (P.relDifferentGen s).val)) :
    IsIntegral ℤ (Algebra.trace P.K (P.E s) z) := by
  obtain ⟨-, h_span, -⟩ := relDifferent_spec (isPrimitiveRoot_zetaInt (P := P) (s := s))
  have h_le : differentIdeal (𝓞 P.K) (𝓞 (P.E s)) ≤ Ideal.span {P.relDifferentGen s} := h_span.ge
  have h_bot : Ideal.span {P.relDifferentGen s} ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.2 (mod_cast P.relDifferentGen_ne_zero s)
  have h_mem : z ∈ ((Ideal.span {P.relDifferentGen s} : Ideal (𝓞 (P.E s))) :
      FractionalIdeal (nonZeroDivisors (𝓞 (P.E s))) (P.E s))⁻¹ := by
    rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_inv,
      FractionalIdeal.mem_spanSingleton]
    exact ⟨⟨_, hz⟩, mul_inv_cancel_right₀ (P.relDifferentGen_ne_zero s) z⟩
  -- The trace maps the inverse different into `𝓞 K`.
  obtain ⟨c, hc⟩ := Submodule.mem_one.1
    ((differentialIdeal_le_iff (K := P.K) (L := P.E s) h_bot).1 h_le ⟨z, h_mem, rfl⟩)
  exact hc ▸ c.isIntegral_coe

/-- The element of `𝓞 P.K` whose image in `P.K` is `Algebra.trace P.K (P.E s) z`.
The element `z` has integral product with the generator of the relative different. -/
noncomputable def integralRelativeTrace {z : P.E s} (hz : IsIntegral ℤ (z * (P.relDifferentGen s).val)) :
    𝓞 P.K := ⟨Algebra.trace P.K (P.E s) z, isIntegral_relativeTrace hz⟩

/-- Let `x`, `y` in the CM field `E = P.E s` lie in `𝔞₀ = E ∩ α Ô`: the finite adeles
`finiteImage id x = α⁻¹ x` and `finiteImage id y = α⁻¹ y`, with `α = P.α s`, lie in the ring `Ô E`
of integral adeles. Then the hermitian product `∑ τ, Φ τ x * conj (Φ τ y)` lies in `quadInt d`, the
ring of integers of `K` inside `ℂ`. -/
lemma sum_mul_conj_mem_quadInt {x y : P.E s} (hx : finiteImage id x ∈ Ô (P.E s))
    (hy : finiteImage id y ∈ Ô (P.E s)) :
    ∑ τ : InfinitePlace (P.E s), Φ τ x * conj (Φ τ y) ∈ quadInt P.d := by
  -- The number `x ȳ P'(ζ)` is integral: it is `α ᾱ P'(ζ)`, a unit at every finite place, times
  -- `α⁻¹ x` and the conjugate of `α⁻¹ y`.
  have h_gen : (P.α s).val * star (P.α s).val * (P.relDifferentGen s).val ∈ Ô (P.E s) :=
    mem_Ô.2 fun w ↦ (v_alpha_mul_star_mul_relDifferentGen w).le
  have h_factor : algebraMap (P.E s) (𝔸f (P.E s)) (x * star y * (P.relDifferentGen s).val) =
      (P.α s).val * star (P.α s).val * (P.relDifferentGen s).val *
        (finiteImage id x * star (finiteImage id y)) := by
    have h_one : (P.α s).val * (P.α s)⁻¹.val * (star (P.α s).val * star (P.α s)⁻¹.val) = 1 := by
      simp [← star_mul']
    have h_conj : star (algebraMap (P.E s) (𝔸f (P.E s)) y) =
        algebraMap (P.E s) (𝔸f (P.E s)) (star y) := by simp
    simp only [finiteImage_id_eq_inv_alpha_mul, map_mul, star_mul', h_conj]
    linear_combination -(algebraMap (P.E s) (𝔸f (P.E s)) x *
      algebraMap (P.E s) (𝔸f (P.E s)) (star y) * (P.relDifferentGen s).val) * h_one
  have h_int : IsIntegral ℤ (x * star y * (P.relDifferentGen s).val) := by
    rw [← algebraMap_mem_Ô, h_factor]
    exact mul_mem h_gen (mul_mem hx (star_mem_Ô hy))
  let c := integralRelativeTrace h_int
  have hc : (c : P.K) = Algebra.trace P.K (P.E s) (x * star y) := rfl
  exact ⟨c, show ((c : P.K) : ℂ) = _ by simp [hc, coe_trace_eq_sum]⟩

end CyclotomicTower.Parameters
namespace ThetaFunction
end ThetaFunction
