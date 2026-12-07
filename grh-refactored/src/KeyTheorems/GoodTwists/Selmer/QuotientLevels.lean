module

public import NumberTheory.NumberFields.General.Algebra.FittingIdealsAndLengths

/-!
# Multiplication between quotient levels

Multiplication by `c` identifies `O / a` with the `a`-torsion of `O / (a * c)` when
`a` and `c` are nonzero. At two consecutive powers of a uniformizer, a class left
nonzero by the smaller power is a unit at the larger level.

## Relation to the literature

Source: undetermined. General facts on multiplication between quotients O/a and O/(ac); no reference
is recorded here.
-/

open MatrixAlgebra NumberFields

namespace GoodTwists.Selmer
end GoodTwists.Selmer

@[expose] public section




namespace GoodTwists.Selmer
open NumberFields.Selmer

open IsLocalRing LinearMap

open Submodule Ideal

variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- Multiplication by `c` sends multiples of `a` to zero modulo `a * c`. -/
lemma span_le_ker_quotSpanMul (a c : O) :
    Ideal.span {a} ≤ ker ((Ideal.span {a * c}).mkQ ∘ₗ (c • 1 : O →ₗ[O] O)) := by
  intro x hx
  change Ideal.Quotient.mk (Ideal.span {a * c}) (c * x) = 0
  exact (Ideal.Quotient.eq_zero_iff_dvd _ _).2
    (by simpa [mul_comm c x] using mul_dvd_mul_right (Ideal.mem_span_singleton.1 hx) c)

/-- Multiplication by `c` between the two quotients. -/
def quotSpanMul (a c : O) : QuotSpan a →ₗ[O] QuotSpan (a * c) :=
  (Ideal.span {a}).liftQ _ (span_le_ker_quotSpanMul a c)

/-- Multiplication by `c` when the target modulus is given by an equality. -/
def quotSpanMulOfEq {a b c : O} (hb : b = a * c) : QuotSpan a →ₗ[O] QuotSpan b :=
  hb.symm ▸ quotSpanMul a c

omit [IsDiscreteValuationRing O] in
/-- For nonzero `a` and `c`, the map identifies `O / a` with the `a`-torsion of `O / (a * c)`. -/
lemma quotSpanMul_spec {a b c : O} (ha : a ≠ 0) (hc : c ≠ 0) (hb : b = a * c) :
    Function.Injective (quotSpanMulOfEq hb) ∧
      ∀ y : QuotSpan b, a • y = 0 → y ∈ (quotSpanMulOfEq hb).range := by
  subst hb
  change Function.Injective (quotSpanMul a c) ∧
    ∀ y : QuotSpan (a * c), a • y = 0 → y ∈ (quotSpanMul a c).range
  have h_ker : Ideal.span {a} = ker ((Ideal.span {a * c}).mkQ ∘ₗ (c • 1 : O →ₗ[O] O)) :=
    Ideal.ext (by simp [ker_comp, Ideal.mem_span_singleton, mul_comm c, mul_dvd_mul_iff_right hc])
  refine ⟨?_, fun y hy ↦ ?_⟩
  · unfold quotSpanMul
    exact ker_eq_bot.1 ((Ideal.span {a}).ker_liftQ_eq_bot' _ h_ker)
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h_dvd : a * c ∣ a * s := (Ideal.Quotient.eq_zero_iff_dvd _ _).1 hy
  obtain ⟨t, rfl⟩ : c ∣ s := (mul_dvd_mul_iff_left ha).1 h_dvd
  exact ⟨Ideal.Quotient.mk _ t, by unfold quotSpanMul; rfl⟩

/-- Let `ϖ` be a uniformizer of `O`. An element of `O / ϖ ^ (i + 1)` that `ϖ ^ i` does not kill is a
unit. -/
lemma isUnit_of_pow_smul_ne_zero {ϖ : O} (hϖ : Irreducible ϖ) {i : ℕ}
    {y : QuotSpan (ϖ ^ (i + 1))} (hy : ϖ ^ i • y ≠ 0) : IsUnit y := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  by_contra h_nonunit
  have h_mem : s ∈ maximalIdeal O := fun h ↦ h_nonunit (h.map _)
  rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at h_mem
  have h_dvd : ϖ ^ (i + 1) ∣ ϖ ^ i * s := by simpa [pow_succ] using mul_dvd_mul_left (ϖ ^ i) h_mem
  exact hy ((Ideal.Quotient.eq_zero_iff_dvd _ _).2 h_dvd)

end GoodTwists.Selmer
