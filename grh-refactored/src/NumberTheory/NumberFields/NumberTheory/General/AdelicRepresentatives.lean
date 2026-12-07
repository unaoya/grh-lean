module

public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleCompletions
public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleTopology

/-! # Rational representatives for finite adelic congruences -/

open Analysis MatrixAlgebra NumberFields

@[expose] public section

open NumberField Set Filter
open scoped Topology

namespace NumberFields

variable {E : Type*} [Field E] [NumberField E]

/-- To prove `Q`, it suffices to prove it from any `Fin k`-indexed integral basis.
Mathlib's integral basis supplies such a basis after reindexing inside the proof. -/
lemma withNumberedIntegralBasis {Q : Prop}
    (h : ∀ k, Module.Basis (Fin k) ℤ (𝓞 E) → Q) : Q := by
  classical
  let I := Module.Free.ChooseBasisIndex ℤ (𝓞 E)
  let : Fintype I := Fintype.ofFinite I
  exact Trunc.induction_on (Fintype.truncEquivFin I) fun order ↦
    h _ ((RingOfIntegers.basis E).reindex order)

/-- The representative modulo `N` is `N * a`, where `a` represents `N⁻¹ * x` modulo `Ô E`. -/
noncomputable def finAdeleRepresentativeModulo {k : ℕ} (basis : Module.Basis (Fin k) ℤ (𝓞 E))
    (N : ℕ) (x : 𝔸f E) : E :=
  N * finAdeleResidueRepresentative basis (algebraMap E (𝔸f E) ((N : E)⁻¹) * x)

/-- The error is `a - N⁻¹ * x`, where `a` represents `N⁻¹ * x` modulo `Ô E`. -/
noncomputable def finAdeleRepresentativeError {k : ℕ} (basis : Module.Basis (Fin k) ℤ (𝓞 E))
    (N : ℕ) (x : 𝔸f E) : 𝔸f E :=
  let z := algebraMap E (𝔸f E) ((N : E)⁻¹) * x
  algebraMap E (𝔸f E) (finAdeleResidueRepresentative basis z) - z

/-- The error `a - N⁻¹ * x` is integral. Multiplying it by the nonzero modulus `N` gives
the difference between the scaled representative and `x`. -/
lemma finAdeleRepresentativeModulo_spec {k N : ℕ} (basis : Module.Basis (Fin k) ℤ (𝓞 E))
    (hN : N ≠ 0) (x : 𝔸f E) :
    finAdeleRepresentativeError basis N x ∈ Ô E ∧
      algebraMap E (𝔸f E) (finAdeleRepresentativeModulo basis N x) - x =
        (N : 𝔸f E) * finAdeleRepresentativeError basis N x := by
  have h_scale : (N : 𝔸f E) * (algebraMap E (𝔸f E) ((N : E)⁻¹) * x) = x := by
    rw [← mul_assoc, ← map_natCast (algebraMap E (𝔸f E)) N, ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 hN), map_one, one_mul]
  constructor
  · unfold finAdeleRepresentativeError
    rw [← neg_sub]
    exact neg_mem (finAdeleResidueRepresentative_spec basis _)
  · simp only [finAdeleRepresentativeError, finAdeleRepresentativeModulo,
      map_mul, map_natCast, mul_sub, h_scale]

/-- If the translated integral multiples modulo `N` lie in `U`, then the coordinatewise
representative modulo `N`, embedded into the finite adeles, lies in `U`. -/
lemma finAdeleVectorRepresentativeModulo_mem {E : Type*} [Field E] [NumberField E]
    {k : ℕ} {n : Type*} (basis : Module.Basis (Fin k) ℤ (𝓞 E)) (x : n → 𝔸f E)
    {U : Set (n → 𝔸f E)} {N : ℕ} (hN : N ≠ 0)
    (hU : ∀ z ∈ Set.univ.pi (fun _ : n ↦ (Ô E : Set (𝔸f E))),
      x + (N : 𝔸f E) • z ∈ U) :
    (fun i ↦ algebraMap E (𝔸f E) (finAdeleRepresentativeModulo basis N (x i))) ∈ U := by
  let z (i : n) := finAdeleRepresentativeError basis N (x i)
  have h_mod (i : n) := finAdeleRepresentativeModulo_spec basis hN (x i)
  have h_repr : (fun i ↦ algebraMap E (𝔸f E) (finAdeleRepresentativeModulo basis N (x i))) =
      x + (N : 𝔸f E) • z := by
    funext i
    exact sub_eq_iff_eq_add'.mp (h_mod i).2
  rw [h_repr]
  exact hU z (mem_univ_pi.2 fun i ↦ (h_mod i).1)

/-- Use the least integer modulus whose translated integral multiples stay in the neighborhood. -/
noncomputable def finAdeleVectorRepresentative {k : ℕ} {n : Type*}
    (basis : Module.Basis (Fin k) ℤ (𝓞 E)) (x : n → 𝔸f E) {U : Set (n → 𝔸f E)}
    (hU : U ∈ nhds x) : n → E :=
  let h_zero := (show Continuous (fun y : n → 𝔸f E ↦ x + y) by fun_prop).tendsto' 0 x (add_zero x) hU
  let N := minimumCompactMultiplier E (isCompact_univ_pi fun _ : n ↦ isCompact_Ô) h_zero
  fun i ↦ finAdeleRepresentativeModulo basis N (x i)

/-- The coordinatewise congruence representative lies in the given neighborhood. -/
lemma finAdeleVectorRepresentative_spec {k : ℕ} {n : Type*}
    (basis : Module.Basis (Fin k) ℤ (𝓞 E)) (x : n → 𝔸f E) {U : Set (n → 𝔸f E)}
    (hU : U ∈ nhds x) :
    (fun i ↦ algebraMap E (𝔸f E) (finAdeleVectorRepresentative basis x hU i)) ∈ U := by
  let h_zero := (show Continuous (fun y : n → 𝔸f E ↦ x + y) by fun_prop).tendsto' 0 x (add_zero x) hU
  let hK := isCompact_univ_pi fun _ : n ↦ (isCompact_Ô (E := E))
  obtain ⟨hN, h_small⟩ := minimumCompactMultiplier_spec E hK h_zero
  exact finAdeleVectorRepresentativeModulo_mem basis x hN h_small

end NumberFields
