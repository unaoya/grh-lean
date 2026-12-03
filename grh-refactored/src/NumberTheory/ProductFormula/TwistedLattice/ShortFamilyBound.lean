module

public import NumberTheory.ProductFormula.TwistedLattice.NormalizedGramProductFormula

/-!
# Bounding a remainder from a short family in a twisted lattice

## Relation to the literature

Source: undetermined. Hadamard's inequality and the product formula bound
the remainder after completing the short family by auxiliary vectors.
-/

@[expose] public section

namespace ProductFormula.TwistedLattice

open Finset Module Real

variable {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Module.Finite ℂ V] [One T]

/-- Bound the remainder using a short independent family and an auxiliary
spanning set. The index bound is supplied at every allowed twist and is
evaluated at the twists used to bound the normalized reciprocal. -/
theorem mul_remainder_le_of_short_family
    (L : TwistedLattice V T) (h_inj : Function.Injective (L.lift 1))
    {n : ℕ} {y : Fin n → V} (hy : LinearIndependent ℂ y)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {R M G Ghat ε E δ β A C : ℝ} {a c e : ℕ → ℝ} {F γ : T → ℂ}
    (hF : ∀ ξ, F ξ * L.volume ξ = F 1 * L.volume 1)
    (hF_ne : F 1 ≠ 0)
    (hF_arch : ∀ σ : ℂ ≃+* ℂ, ‖σ (F 1)‖ ≤ exp (-(finrank ℂ V * M) + E))
    (θ : PrimePadicIso → T)
    (hF_padic : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι) ∧
      ‖ι.iso (F (θ ι))‖ ≤ ((ι.prime : ℕ) : ℝ) ^ a ι.prime)
    (ha_sum : ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime) → S ⊆ U →
      ∑ p ∈ U, a p * log p ≤ A)
    (hy_short : ∀ i σ, L.normSqAt (y i) σ ≤ exp (M - R + 2 * G + ε))
    {J : T → Nat.Primes → Type} [∀ ξ p, Fintype (J ξ p)]
    (coords : ∀ ξ p, L.Space ξ →ₗ[ℂ] J ξ p → ℂ)
    (h_coords : ∀ (ι : PrimePadicIso) (ξ : T), L.IsAllowed ι.prime ξ →
      coordinateLattice ι (coords ξ ι.prime) = L.lattice ξ ι)
    (he : ∀ (ι : PrimePadicIso) (ξ : T), L.IsAllowed ι.prime ξ →
      (coordinateMinorNorm ι ((coords ξ ι.prime).comp (L.lift ξ)) y : ℝ) ≤
        ((ι.prime : ℕ) : ℝ) ^ e ι.prime)
    (he_sum : ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime) → S ⊆ U →
      ∑ p ∈ U, e p * log p ≤ -(n * Ghat) + δ)
    {Z : Set V} (h_span : Submodule.span ℂ Z = ⊤)
    (hz_short : ∀ z ∈ Z, ∀ σ, L.normSqAt z σ ≤ exp β)
    (hz_int : ∀ z ∈ Z, ∀ (ι : PrimePadicIso) (ξ : T), L.IsAllowed ι.prime ξ →
      γ ξ • L.lift ξ z ∈ L.lattice ξ ι)
    (hγ_ne : ∀ ι, γ (θ ι) ≠ 0)
    (hγ_padic : ∀ ι : PrimePadicIso, ‖ι.iso ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹‖ ≤ ((ι.prime : ℕ) : ℝ) ^ c ι.prime)
    (hc_sum : ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime) → S ⊆ U →
      ∑ p ∈ U, c p * log p ≤ C)
    (hM : 0 ≤ M) :
    n * R ≤ n * ε + 2 * n * (G - Ghat) + 2 * δ + E + A +
      ((finrank ℂ V : ℝ) - n) * (β + C) := by
  obtain ⟨n', z, hz, h_indep, h_card⟩ := MatrixAlgebra.exists_extend_basis_of_span_eq_top hy h_span
  have h_bound := L.neg_le_covolume_add_index_of_product_formula (B := -(finrank ℂ V * M) + E + A)
    h_inj h_indep h_card S hS θ
    (fun ι ↦ (hF_padic ι).1) hF hF_ne hF_arch (fun ι ↦ (hF_padic ι).2)
    (L.covolumeLe_of_normSqAt_le hy_short) (fun i ↦ hz_short _ (hz i))
    (fun ι ↦ coords (θ ι) ι.prime) (fun ι ↦ coords (θ ι) ι.prime)
    (fun ι ↦ h_coords ι (θ ι) (hF_padic ι).1)
    (fun ι ↦ h_coords ι.conj (θ ι) (hF_padic ι).1)
    (fun ι ↦ he ι (θ ι) (hF_padic ι).1)
    (fun ι ↦ he ι.conj (θ ι) (hF_padic ι).1)
    hγ_ne (fun i ι ↦ hz_int _ (hz i) ι (θ ι) (hF_padic ι).1)
    (fun i ι ↦ hz_int _ (hz i) ι.conj (θ ι) (hF_padic ι).1)
    hγ_padic he_sum hc_sum (fun U hU hSU ↦ add_le_add_right (ha_sum U hU hSU) _)
  have h_dim : (finrank ℂ V : ℝ) = n + n' := by exact_mod_cast h_card
  have h_missing : (finrank ℂ V : ℝ) - n = n' := by linarith
  have h_codim_main : 0 ≤ (n' : ℝ) * M := mul_nonneg (Nat.cast_nonneg n') hM
  rw [h_missing]
  rw [h_dim] at h_bound
  nlinarith only [h_bound, h_codim_main]

end ProductFormula.TwistedLattice
