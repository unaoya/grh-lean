module

public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleCombinations

/-!
# Integral measures evaluated at tame characters

Conjugation combined with inversion in the norm-one ideles gives the integral measure whose
values are the squared norms of those of the original measure.

## Relation to the literature

Source: undetermined.
-/

open NumberFields NumberField

@[expose] public section


open Exchange

namespace ClassField.TameChar

open Complex Circle Finset Fintype

variable {E : Type} [Field E] [CMType E] {M : ℕ} (ϑ : TameChar E M)

/-- `F` is an integral measure at the modulus `Q` of `ϑ`, that is, evaluation on a group ring
element that is integral away from `Q`: there are finitely many points `u a` of `U(1)(𝔸)` and
complex numbers `c a` such that (a) `‖j (c a)‖ ≤ 1` for every prime `p` prime to the norms of the
places in `Q` and every ring map `j : ℂ →+* ℂ_[p]`, and (b) `F ϑ' = ∑ a, c a * ϑ' (u a)` for all
tame `ϑ'` of modulus `Q`. The name `AdmissibleData.TameChar.IsIntegralMeasure` denoted this condition
for the characters whose modulus is prime to the product of the two levels. -/
def IsIntegralMeasure (F : TameChar E M → ℂ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (u : α → unitary (𝔸 E)) (c : α → ℂ),
    -- (a) the coefficients are integral at every prime that does not divide the norm `ϑ.normQ`
    (∀ a : α, c a ∈ ThetaLift.Seesaw.integralAway ϑ.normQ) ∧
    -- (b) on characters of the same modulus, `F` is evaluation on `∑ a, c a [u a]`
    ∀ ϑ' : TameChar E M, ϑ'.Q = ϑ.Q → F ϑ' = ∑ a : α, c a * ϑ'.toAutChar.1 (u a)

/-- If `F` is an integral measure at the modulus `Q` of the tame character `ϑ`, that is, given on
the characters of modulus `Q` by an element of the group ring of `U(1)(𝔸)` that is integral away
from `Q`, then so is `ϑ' ↦ ‖F ϑ'‖ ^ 2`. Its element is the product of that of `F` and the image of
it under the conjugate-linear map with `[u] ↦ [u⁻¹]`. -/
lemma IsIntegralMeasure.norm_sq {F : TameChar E M → ℂ} (hF : ϑ.IsIntegralMeasure F) :
    ϑ.IsIntegralMeasure fun ϑ' : TameChar E M ↦ (‖F ϑ'‖ : ℂ) ^ 2 := by
  obtain ⟨α, _, u, c, h_int, eq_sum⟩ := hF
  -- `‖F ϑ'‖² = F ϑ' * conj (F ϑ')` is a double sum.
  -- Inverting `u` conjugates the value of `ϑ'.toAutChar` at `u`.
  -- The conjugate of `c y` is integral at `j` since `c y` is integral at `j ∘ conj`.
  refine ⟨α × α, inferInstance, fun (x, y) ↦ u x * (u y)⁻¹, fun (x, y) ↦ c x * star (c y),
    fun (x, y) ↦ mul_mem (h_int x) fun p _ hp j ↦ h_int y p hp (j.comp (starRingEnd ℂ)),
    fun ϑ' hQ ↦ ?_⟩
  calc (‖F ϑ'‖ : ℂ) ^ 2 = F ϑ' * starRingEnd ℂ (F ϑ') := (mul_conj' _).symm
    _ = ∑ x : α, ∑ y : α, c x * ϑ'.toAutChar.1 (u x) *
          starRingEnd ℂ (c y * ϑ'.toAutChar.1 (u y)) := by
      rw [eq_sum ϑ' hQ, map_sum, univ.sum_mul_sum]
    _ = _ := by
      simp only [sum_prod_type, map_mul, map_inv, Circle.coe_mul, coe_inv_eq_conj,
        mul_mul_mul_comm, RCLike.star_def]

end ClassField.TameChar
