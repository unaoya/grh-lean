module

public import AutomorphicTheory.Weil.DualPair.Flip
public import NumberTheory.NumberFields.ClassField.Places.ValuationSubrings

/-!
# Denominators of the scalar in the Weil flip

For an adelic modulus, a multiple of its generator and a denominator for the Weil scale idele
control the p-adic size of the determinant of the flip, including negative powers.
-/

open Matrix MatrixAlgebra NumberField NumberFields UnitaryGroups Weil

@[expose] public section


namespace NumberFields.Modulus

variable {E : Type} [Field E] [CMType E] [WeilData E]

/-- Suppose the modulus contains `q * d` and `a` clears the Weil scale idele `α`, whose inverse is
integral. At a prime not dividing `q`, the power `l` of the determinant of the `m`-th power of
the rank-one flip scalar has denominator bounded by `(d * a) ^ (m * |l|)`. -/
lemma norm_mul_det_flipScalar_zpow_le_one (𝔪 : Modulus E) {p q d a : ℕ} [Fact p.Prime]
    (ι : ℂ →+* ℂ_[p]) (hp : p.Coprime q) (h_modulus : (↑(q * d) : RingOfIntegers E) ∈ 𝔪.ideal)
    (hα : (a : 𝔸f E) * (WeilData.α (E := E)).val ∈ Ô E)
    (hα_inv : (WeilData.α (E := E))⁻¹.val ∈ Ô E) (m : ℕ) (τ : InfinitePlace E) (l : ℤ) :
    ‖((d * a) ^ (m * l.natAbs) : ℕ) *
      (((((𝔪.flipScalar Unit).val ^ m)⁻¹.map (adeleExtension (weightEmbedding ι τ))).det ^ l)⁻¹).val‖ ≤ 1 := by
  let b : 𝔸f E := 𝔪.generator⁻¹.val *
      algebraMap (RingOfIntegers E) (Ô E) ↑(q * d) *
    (star (𝔪.generator.val * (a * (WeilData.α (E := E)).val)) * (WeilData.α (E := E))⁻¹.val)
  have h_red : 𝔪.reduction (algebraMap (RingOfIntegers E) (Ô E) ↑(q * d)) = 0 :=
    𝔪.reduction_eq_zero_iff.2 (Ideal.mem_map_of_mem _ h_modulus)
  rw [𝔪.reduction_eq_zero_iff_generator_inv_mul_mem] at h_red
  have hb : b ∈ Ô E := mul_mem h_red (mul_mem (star_mem_Ô (mul_mem 𝔪.generator_mem hα)) hα_inv)
  obtain ⟨k, c, hc, hlc⟩ : ∃ k : ℕ, ∃ c ∈ Ô E, (l = k ∧ c = b) ∨ (l = -k ∧ c = star b) := by
    obtain ⟨k, h | h⟩ := l.eq_nat_or_neg
    exacts [⟨k, b, hb, .inl ⟨h, rfl⟩⟩, ⟨k, star b, star_mem_Ô hb, .inr ⟨h, rfl⟩⟩]
  calc
    _ = ‖adeleExtension (weightEmbedding ι τ) (c ^ (m * k))‖ := by
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hlc <;>
        · simp [b, Modulus.flipScalar, weightEmbedding, scalarFin, ClassField.coe_divStar,
            ← inv_pow, adeleExtension_star, hp.norm_natCast_eq_one, -Nat.cast_prod]
          ring
    _ ≤ 1 := norm_adeleExtension_le_one _ (pow_mem hc _)

end NumberFields.Modulus

end
