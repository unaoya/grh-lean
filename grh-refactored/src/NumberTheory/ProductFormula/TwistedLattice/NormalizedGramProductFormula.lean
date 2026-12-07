module

public import NumberTheory.ProductFormula.ProductFormula
public import NumberTheory.ProductFormula.RationalProductFormula
public import NumberTheory.ProductFormula.TwistedLattice.Covolume

/-!
# Product formula for a normalized Gram determinant

## Relation to the literature

Source: undetermined. The estimates for the archimedean Gram determinant and
finite-place minors are combined by the product formula.
-/

open MatrixAlgebra

@[expose] public section

namespace ProductFormula.TwistedLattice

open Finset Matrix Module Real

variable {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [Module.Finite ℂ V] [One T]

/-- Apply the product formula to the Gram determinant of a completed family,
multiplied by the normalized reciprocal at the trivial twist. The primewise
upper bounds are powers of the corresponding prime. -/
lemma neg_le_covolume_add_index_of_product_formula
    (L : TwistedLattice V T) (h_inj : Function.Injective (L.lift 1))
    {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    (h_indep : LinearIndependent ℂ (Sum.elim y z))
    (h_card : finrank ℂ V = n + n')
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (θ : PrimePadicIso → T) (hθ : ∀ ι, L.IsAllowed ι.prime (θ ι))
    {F γ : T → ℂ} {α c h δ' C B : ℝ} {a e g : ℕ → ℝ}
    (hF : ∀ ξ, F ξ * L.volume ξ = F 1 * L.volume 1)
    (hF_ne : F 1 ≠ 0)
    (hF_arch : ∀ σ : ℂ ≃+* ℂ, ‖σ (F 1)‖ ≤ exp α)
    (hF_loc : ∀ ι : PrimePadicIso, ‖ι.iso (F (θ ι))‖ ≤ ((ι.prime : ℕ) : ℝ) ^ a ι.prime)
    (hc : L.CovolumeLe y c)
    (hz_short : ∀ i σ, L.normSqAt (z i) σ ≤ exp h)
    {J J' : PrimePadicIso → Type}
    [∀ ι, Fintype (J ι)] [∀ ι, Fintype (J' ι)]
    (coords : ∀ ι, L.Space (θ ι) →ₗ[ℂ] J ι → ℂ)
    (coords_conj : ∀ ι, L.Space (θ ι) →ₗ[ℂ] J' ι → ℂ)
    (h_coords : ∀ ι, coordinateLattice ι (coords ι) = L.lattice (θ ι) ι)
    (h_coords_conj : ∀ ι, coordinateLattice ι.conj (coords_conj ι) = L.lattice (θ ι) ι.conj)
    (he : ∀ ι, (coordinateMinorNorm ι ((coords ι).comp (L.lift (θ ι))) y : ℝ) ≤
      ((ι.prime : ℕ) : ℝ) ^ e ι.prime)
    (he_conj : ∀ ι,
      (coordinateMinorNorm ι.conj ((coords_conj ι).comp (L.lift (θ ι))) y : ℝ) ≤
        ((ι.prime : ℕ) : ℝ) ^ e ι.prime)
    (hγ_ne : ∀ ι, γ (θ ι) ≠ 0)
    (hz_int : ∀ i ι, γ (θ ι) • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι)
    (hz_int_conj : ∀ i ι, γ (θ ι) • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι.conj)
    (hγ_loc : ∀ ι : PrimePadicIso, ‖ι.iso ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹‖ ≤ ((ι.prime : ℕ) : ℝ) ^ g ι.prime)
    (he_sum : ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime) → S ⊆ U →
      ∑ p ∈ U, e p * log p ≤ δ')
    (hg_sum : ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime) → S ⊆ U →
      ∑ p ∈ U, g p * log p ≤ C)
    (ha_sum : ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime) → S ⊆ U →
      α + ∑ p ∈ U, a p * log p ≤ B) :
    -B ≤ c + 2 * δ' + n' * (h + C) := by
  let W := F 1 * (gram ℂ (L.lift 1 ∘ Sum.elim y z)).det
  have hW : W ≠ 0 := mul_ne_zero hF_ne
    (det_gram_ne_zero_iff_linearIndependent.2 (h_indep.map_injOn _ h_inj.injOn))
  have h_arch (σ : ℂ ≃+* ℂ) : ‖σ W‖ ≤ exp ((c + n' * h) + α) := by
    dsimp only [W]
    rw [map_mul, norm_mul, exp_add, mul_comm ‖σ (F 1)‖]
    exact mul_le_mul_of_nonneg ((hc.sumElim hz_short).norm_map_det_gram_le σ) (hF_arch σ)
      (norm_nonneg _) (exp_nonneg _)
  let b (p : ℕ) : ℝ := 2 * e p + n' * g p + a p
  have h_loc (ι : PrimePadicIso) : ‖ι.iso W‖ ≤ ((ι.prime : ℕ) : ℝ) ^ b ι.prime := by
    have hp : 0 < ((ι.prime : ℕ) : ℝ) := by exact_mod_cast ι.prime.prop.pos
    have hF_exp : ‖ι.iso (F (θ ι))‖ ≤ exp (a ι.prime * log ι.prime) := by
      simpa only [rpow_def_of_pos hp, mul_comm (log _)] using hF_loc ι
    have hγ_exp : ‖ι.iso ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹‖ ≤ exp (g ι.prime * log ι.prime) := by
      simpa only [rpow_def_of_pos hp, mul_comm (log _)] using hγ_loc ι
    have h_bound := L.norm_padic_mul_det_gram_one_le_of_volume_mul_eq h_card ι (θ ι) (hθ ι)
      (hF (θ ι)) (coords ι) (coords_conj ι) (h_coords ι) (h_coords_conj ι)
      (he ι) (he_conj ι) (hγ_ne ι) (fun i ↦ hz_int i ι) (fun i ↦ hz_int_conj i ι) hF_exp hγ_exp
    rw [rpow_def_of_pos hp]
    refine h_bound.trans_eq ?_
    congr 1
    dsimp only [b]
    ring
  have h_nonneg : 0 ≤ c + 2 * δ' + n' * (h + C) + B := by
    refine nonneg_of_norm_le_of_sum_mul_log_le S hS hW h_arch h_loc fun U hU hSU ↦ ?_
    simp only [b, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
    have h_index := mul_le_mul_of_nonneg_left (he_sum U hU hSU) zero_le_two
    have h_scalar := mul_le_mul_of_nonneg_left (hg_sum U hU hSU) (Nat.cast_nonneg n')
    linarith [ha_sum U hU hSU]
  linarith

end ProductFormula.TwistedLattice
