module

public import NumberTheory.NumberFields.General.NumberTheory.ImaginaryQuadraticField
public import NumberTheory.NumberFields.General.NumberTheory.FinitePlaces
public import NumberTheory.NumberFields.General.NumberTheory.NumberFieldEmbeddings

/-! # CM types over a base field and splitting in imaginary quadratic subfields -/

open MatrixAlgebra NumberFields

namespace ClassField.Variety
end ClassField.Variety

@[expose] public section


namespace ClassField.Variety
open NumberFields.Variety

open NumberField Fintype Matrix Multiset Ideal ComplexOrder AddMonoidHom Rat RingHom Module Algebra

variable {E : Type} [Field.{0} E] [NumberField E] [IsCMField E]

/-- A CM field that contains a primitive `5040`-th root of unity has degree at least `3` over `ℚ`,
hence at least two infinite places. -/
instance [h : HasPrimitiveRoot5040 E] : Nontrivial (InfinitePlace E) := by
  -- A primitive root of unity of order `5040` makes the degree of `E` at least `3`, and the
  -- degree is twice the number of infinite places.
  obtain ⟨ζ, hζ⟩ := h.exists_primitive_root
  have h_deg : 3 ≤ Module.finrank ℚ E :=
    (show 3 ≤ Nat.totient 5040 * Nat.totient 1 by decide +kernel).trans
      (totient_mul_totient_le_finrank _ 1 rfl .one hζ)
  have h_finrank : Module.finrank ℚ E = 2 * Fintype.card (InfinitePlace E) :=
    finrank_eq_two_mul_card_infinitePlace E
  exact one_lt_card_iff_nontrivial.1 (by omega)

end ClassField.Variety

namespace ClassField.GaloisRep

open NumberField Filter Ideal IsCyclotomicExtension.Rat Set Finset

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- For a finite set S of finite places of the CM field E and a nonzero natural number ℓ, almost all
finite places w satisfy three conditions. Neither w nor its complex conjugate lies in S, and ℓ does
not lie in the prime ideal of w. -/
lemma eventually_notMem_star_notMem (ℓ : ℕ) [NeZero ℓ] (S : Finset (FinPlace E)) :
    ∀ᶠ w : FinPlace E in cofinite, w ∉ S ∧ star w ∉ S ∧ ↑ℓ ∉ w.asIdeal := by
  filter_upwards [S.eventually_cofinite_notMem, S.finite_toSet.star.eventually_cofinite_notMem,
    (finite_natCast_mem (K := E) ℓ).eventually_cofinite_notMem] with w h h_star h_ℓ
  exact ⟨h, by simpa using h_star, h_ℓ⟩

end ClassField.GaloisRep

section


/-- The number d is 3 mod 4, and the field E is an algebra over the imaginary quadratic field
ℚ(i√d). -/
class ClassField.HasQuadSubfield (d : outParam ℕ) (E : semiOutParam Type)
    [semiOutParam (Field E)] extends Fact (d % 4 = 3), Algebra (QuadField d) E

end

section

open NumberField

variable {d : ℕ} [Fact (d % 4 = 3)]

/-- The prime u of ℚ(√−d) contains an element x = (1 + √−d)/2 − b, b ∈ ℤ, that is coprime to its
conjugate x̄; here `QuadField.betaK d` is (1 + √−d)/2. -/
def ClassField.GaloisRep.IsSplitPrimeToDisc (u : FinPlace (QuadField d)) : Prop :=
  ∃ b : ℤ,
    let x : 𝓞 (QuadField d) := QuadField.betaK d - b
    x ∈ u.asIdeal ∧ IsCoprime x (star x)

end

namespace ClassField

open NumberField

/-- A CM type of `L` that restricts to the given CM type of `K`: the embedding chosen at a place
extends the one chosen at the place below. -/
class CMTypeOver (K L : Type*) [Field K] [Field L] [Algebra K L]
    [PlaceEmbedding K] extends CMType L where
  /-- An embedding of `L` is the one chosen at its place exactly when its restriction to `K` is the
  embedding chosen at the place below. -/
  eq_chosen_iff (σ : L →+* ℂ) :
      σ = Φ (InfinitePlace.mk σ) ↔
        σ.comp (algebraMap K L) = NumberFields.Φ (InfinitePlace.comap (InfinitePlace.mk σ) (algebraMap K L))

end ClassField
