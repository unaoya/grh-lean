module

public import NumberTheory.NumberFields.ClassField.Places.ValuationSubrings
public import NumberTheory.CyclotomicTower.NumberTheory.Field.PrimeDecomposition

/-! # Finite places induced by infinite places and a p-adic embedding -/

open AutomorphicForm ClassField NumberFields

@[expose] public section


noncomputable section

namespace CyclotomicTower

open Finset Parameters Real Nat

section Definition

variable {P : Parameters} {s p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- The prime of `E` above `p` induced by the embedding `ι ∘ σ` of `E` into `ℂ_p`, where the
infinite place `σ` is read as the embedding of `E` into `ℂ` that the CM type selects. -/
def inducedPlace (σ : P.Φ s) : FinPlace (P.E s) := placeOfEmb (ιₚ.comp (Φ σ))

end Definition

open scoped Classical in
/-- The conjugates of the finite places above `p` induced by the fixed p-adic embedding. -/
def Parameters.conjugateInducedPlaces (P : Parameters) (s p : ℕ) [Fact p.Prime] [PadicPlace p] :
    Finset (FinPlace (P.E s)) :=
  Finset.univ.image fun τ : P.Φ s ↦ star (inducedPlace (p := p) τ)

section Multiplication

variable {P : Parameters} {s p : ℕ} [hq : Fact p.Prime]

variable [PadicPlace p]

/-- The prime induced by an infinite place lies above `p`. -/
lemma p_mem_inducedPlace (σ : P.Φ s) : ↑p ∈ (inducedPlace σ).asIdeal := natCast_mem_placeOfEmb _

/-- Multiplying `σ` by `τ` pulls the induced prime back along `τ` in `Gal(E/K)`, that is, moves it
by `τ⁻¹`. The action `•` of infinite places on primes is this pullback. -/
lemma inducedPlace_mul (σ τ : P.Φ s) : inducedPlace (σ * τ) = τ • inducedPlace σ := by
  ext
  simp [inducedPlace, phi_mul]

/-- Let `p` be a prime with `(p/d) = -1`. Two places induce the same prime or conjugate primes
exactly when they differ by a power of `P.placeOfInt s (-p)`, the place of the class of `-p` modulo
`q₁`. -/
lemma inducedPlace_eq_or_star_iff (h_inert : chiK P.d p = -1) (σ τ : P.Φ s) :
    inducedPlace σ = inducedPlace τ ∨ inducedPlace σ = star (inducedPlace τ) ↔
      ∃ i : ℕ, σ = P.placeOfInt s (-p) ^ i * τ := by
  -- Even powers of `-p` fix a prime above `p` (`smul_eq_self_iff_of_inert`), odd powers conjugate
  -- it.
  have h_div : inducedPlace σ = (σ / τ) • inducedPlace τ := by
    rw [← inducedPlace_mul, mul_div_cancel]
  rw [h_div, smul_eq_self_iff_of_inert (p_mem_inducedPlace τ) h_inert,
    smul_eq_star_iff_of_inert (p_mem_inducedPlace τ) h_inert]
  grind [Nat.even_or_odd, div_eq_iff_eq_mul]

end Multiplication

namespace Parameters

/-- Multiplication by the tower class of an odd power of `-p` conjugates the
induced finite place at an inert prime. -/
lemma inducedPlace_neg_pow_mul_of_odd {P : Parameters} {s p : ℕ} [Fact p.Prime] [PadicPlace p]
    (h_inert : chiK P.d p = -1) {e : ℕ} (he : Odd e) (σ : P.Φ s) :
    inducedPlace (P.placeOfInt s (-p ^ e) * σ) = star (inducedPlace σ) := by
  rw [mul_comm, inducedPlace_mul]
  exact (smul_eq_star_iff_of_inert (p_mem_inducedPlace σ) h_inert).2
    ⟨e, by rw [placeOfInt_pow, he.neg_pow], he⟩

end Parameters

section Embedding

open Finset ZMod Nat Parameters RingHom Module Real IsLocalization AtPrime NumberField
  ComplexConjugate

variable {P : Parameters} {s p : ℕ} [Fact p.Prime] [PadicPlace p] {l : FinPlace (P.E s)}

open scoped Classical in
/-- The embedding at the infinite place `σ`, composed with conjugation if `σ` does not induce the
prime `l`. -/
noncomputable def embeddingToward (l : FinPlace (P.E s)) (σ : P.Φ s) : P.E s →+* ℂ :=
  if inducedPlace σ = l then Φ σ else (Φ σ).comp conj

/-- If `σ` induces `l` or its conjugate, then `embeddingToward l σ` induces `l`. -/
lemma placeOfEmb_embeddingToward {σ : P.Φ s} (hσ : inducedPlace σ = l ∨ inducedPlace σ = star l) :
    placeOfEmb (ιₚ.comp (embeddingToward l σ)) = l := by
  rw [embeddingToward]
  split_ifs with h
  · exact h
  · rw [← comp_assoc, placeOfEmb_comp_star]
    exact star_eq_iff_star_eq.1 (hσ.resolve_left h).symm

/-- If `σ` induces `l` or its conjugate, then `embeddingToward l σ` maps the valuation ring of `l`
into `embValRing`. -/
lemma embeddingToward_mem_embValRing {σ : P.Φ s} (hσ : inducedPlace σ = l ∨ inducedPlace σ = star l)
    {x : P.E s} (hx : x ∈ l.valuationSubringAtPrime (P.E s)) : embeddingToward l σ x ∈ embValRing := by
  rw [l.valuationSubringAtPrime_eq_valuationSubring, Valuation.mem_valuationSubring_iff,
    ← placeOfEmb_embeddingToward hσ] at hx
  exact (isEquiv_placeOfEmb (ιₚ.comp (embeddingToward l σ))).le_one_iff_le_one.2 hx

end Embedding

end CyclotomicTower

end
