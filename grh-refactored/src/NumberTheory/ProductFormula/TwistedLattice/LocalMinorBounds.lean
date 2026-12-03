module

public import NumberTheory.ProductFormula.PrimeColength
public import NumberTheory.ProductFormula.TwistedLattice.Basic

/-!
# Local minor bounds of translated lifts

## Relation to the literature

Source: new.
-/

@[expose] public section

open scoped ENNReal

namespace ProductFormula.TwistedLattice

/-- A primewise source colength bound and the local integrality of normalized block maps
give the minor bound in the chosen coordinates for every allowed twist. The coordinates
are indexed by the rational prime, so the same coordinates work at all its embeddings. -/
theorem exists_primeSourceColength_and_coordinateMinor_le
    {U V T G Jsrc : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [One T]
    [Fintype Jsrc] {J : T → Type} [∀ ξ, Fintype (J ξ)]
    (L : TwistedLattice V T) (I A : (ι : PrimePadicIso) → Submodule ι.integers U)
    (b : Nat.Primes → ℝ) (gain : Nat.Primes → ℤ)
    (t : Finset G) (F : G → U →ₗ[ℂ] V) {n : ℕ} {y : Fin n → V}
    (hy : ∀ (ι : PrimePadicIso) i, ∃ s ∈ t, y i ∈ F s '' (I ι : Set U))
    (h_source : ∀ ι : PrimePadicIso, ∃ cs : U →ₗ[ℂ] Jsrc → ℂ,
      coordinateLattice ι cs ≤ A ι ∧
      colengthNorm ι cs (I ι) ≤ ENNReal.ofReal (((ι.prime : ℕ) : ℝ) ^ b ι.prime))
    (c : ∀ (ξ : T) (_ : Nat.Primes), L.Space ξ →ₗ[ℂ] J ξ → ℂ)
    (h_coords : ∀ ι ξ, coordinateLattice ι (c ξ ι.prime) = L.lattice ξ ι)
    (h_integral : ∀ (ι : PrimePadicIso) (ξ : T), L.IsAllowed ι.prime ξ →
      ∀ s ∈ t, ∀ φ ∈ A ι, ((ι.prime : ℕ) : ℂ) ^ (-gain ι.prime) • L.lift ξ (F s φ) ∈ L.lattice ξ ι) :
    ∃ κ : PrimePadicIso → ℝ≥0∞,
      (∀ p, primeSourceColength κ p ≤ b p) ∧
      ∀ (ι : PrimePadicIso) (ξ : T), L.IsAllowed ι.prime ξ →
        (coordinateMinorNorm ι ((c ξ ι.prime).comp (L.lift ξ)) y : ℝ) ≤
          ((ι.prime : ℕ) : ℝ) ^ (t.card * primeSourceColength κ ι.prime - n * (gain ι.prime : ℝ)) := by
  classical
  choose cs h_lattice h_bound using h_source
  let κ (ι : PrimePadicIso) := colengthNorm ι (cs ι) (I ι)
  have h_prime := primeSourceColength_bounds_of_colengthNorm_le cs I b h_bound
  refine ⟨κ, fun p ↦ (h_prime p).2, fun ι ξ hξ ↦ ?_⟩
  change (coordinateMinorNorm ι (c ξ ι.prime) (fun i ↦ L.lift ξ (y i)) : ℝ) ≤ _
  refine coordinateMinorNorm_le_of_colengthNorm ι (c ξ ι.prime) (cs ι) (I ι) κ t
    (fun s ↦ (L.lift ξ).comp (F s)) (gain ι.prime) ?_ ?_ le_rfl (h_prime ι.prime).1
  · intro i
    obtain ⟨s, hs, φ, hφ, h_eq⟩ := hy ι i
    exact ⟨s, hs, φ, hφ, congrArg (L.lift ξ) h_eq⟩
  · intro s hs φ hφ
    rw [h_coords ι ξ]
    exact h_integral ι ξ hξ s hs φ (h_lattice ι hφ)

end ProductFormula.TwistedLattice

end
