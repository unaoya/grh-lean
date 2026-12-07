module

public import NumberTheory.ProductFormula.TwistedLattice.NormalizedGramProductFormula

/-!
# Covolume bounds for independent families in a twisted lattice

## Relation to the literature

Source: undetermined. The product formula bounds the covolume and index
after completing the independent family by auxiliary vectors.
-/

@[expose] public section

namespace ProductFormula.TwistedLattice

open Finset Module Real

variable {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Module.Finite ℂ V] [One T]

/-- Bound the covolume and index of an independent family using a spanning set
of auxiliary vectors. Complete the family and apply the product formula. -/
theorem neg_le_covolume_add_index_of_span_eq_top
    (L : TwistedLattice V T) (h_inj : Function.Injective (L.lift 1))
    {n : ℕ} {y : Fin n → V} (hy : LinearIndependent ℂ y)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {B A covolume δ β C : ℝ} {a g e : ℕ → ℝ} {F γ : T → ℂ}
    (hF : ∀ ξ, F ξ * L.volume ξ = F 1 * L.volume 1)
    (hF_ne : F 1 ≠ 0)
    (hF_arch : ∀ σ : ℂ ≃+* ℂ, ‖σ (F 1)‖ ≤ exp B)
    (θ : PrimePadicIso → T)
    (hF_padic : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι) ∧
      ‖ι.iso (F (θ ι))‖ ≤ ((ι.prime : ℕ) : ℝ) ^ a ι.prime)
    (ha_sum : ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime) → S ⊆ U →
      ∑ p ∈ U, a p * log p ≤ A)
    (hy_covolume : L.CovolumeLe y covolume)
    {J : T → Nat.Primes → Type} [∀ ξ p, Fintype (J ξ p)]
    (coords : ∀ ξ p, L.Space ξ →ₗ[ℂ] J ξ p → ℂ)
    (h_coords : ∀ (ι : PrimePadicIso) (ξ : T), L.IsAllowed ι.prime ξ →
      coordinateLattice ι (coords ξ ι.prime) = L.lattice ξ ι)
    (he : ∀ (ι : PrimePadicIso) (ξ : T), L.IsAllowed ι.prime ξ →
      (coordinateMinorNorm ι ((coords ξ ι.prime).comp (L.lift ξ)) y : ℝ) ≤
        ((ι.prime : ℕ) : ℝ) ^ e ι.prime)
    (he_sum : ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime) → S ⊆ U →
      ∑ p ∈ U, e p * log p ≤ δ)
    {Z : Set V} (h_span : Submodule.span ℂ Z = ⊤)
    (hz_short : ∀ z ∈ Z, ∀ σ, L.normSqAt z σ ≤ exp β)
    (hz_int : ∀ z ∈ Z, ∀ (ι : PrimePadicIso) (ξ : T), L.IsAllowed ι.prime ξ →
      γ ξ • L.lift ξ z ∈ L.lattice ξ ι)
    (hγ_ne : ∀ ι, γ (θ ι) ≠ 0)
    (hγ_padic : ∀ ι : PrimePadicIso, ‖ι.iso ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹‖ ≤ ((ι.prime : ℕ) : ℝ) ^ g ι.prime)
    (hc_sum : ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime) → S ⊆ U →
      ∑ p ∈ U, g p * log p ≤ C) :
    -(B + A) ≤ covolume + 2 * δ + ((finrank ℂ V : ℝ) - n) * (β + C) := by
  obtain ⟨n', z, hz, h_indep, h_card⟩ := MatrixAlgebra.exists_extend_basis_of_span_eq_top hy h_span
  have h_bound := L.neg_le_covolume_add_index_of_product_formula (B := B + A)
    h_inj h_indep h_card S hS θ
    (fun ι ↦ (hF_padic ι).1) hF hF_ne hF_arch (fun ι ↦ (hF_padic ι).2)
    hy_covolume (fun i ↦ hz_short _ (hz i))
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
  simpa only [h_missing] using h_bound

/-- Adding the six archimedean and finite-place bounds cancels the short-row terms that
occur with opposite signs for the independent family and the chain reciprocal. -/
lemma mul_sub_le_of_placewise_logBounds
    {n dim : ℝ} (hn : n ≤ dim)
    {March Mfin Larch Lfin Yarch Yfin Zarch Zfin Farch Ffin EYarch EYfin EZarch EZfin EFarch EFfin : ℝ}
    (h_y_arch : Yarch ≤ n * (March + Larch) + EYarch)
    (h_y_fin : Yfin ≤ -n * (Mfin + Lfin) + EYfin)
    (h_z_arch : Zarch ≤ EZarch)
    (h_z_fin : Zfin ≤ EZfin)
    (h_F_arch : Farch ≤ -dim * March + EFarch)
    (h_F_fin : Ffin ≤ dim * Mfin + EFfin)
    (h_product : 0 ≤ (Yarch + Yfin) + (dim - n) * (Zarch + Zfin) + (Farch + Ffin)) :
    n * (Lfin - Larch) ≤ (n - dim) * (March - Mfin) +
      (EYarch + EYfin + (dim - n) * (EZarch + EZfin) + (EFarch + EFfin)) := by
  have h := h_product.trans (add_le_add
    (add_le_add (add_le_add h_y_arch h_y_fin)
      (mul_le_mul_of_nonneg_left (add_le_add h_z_arch h_z_fin) (sub_nonneg.mpr hn)))
    (add_le_add h_F_arch h_F_fin))
  linarith only [h]

end ProductFormula.TwistedLattice
