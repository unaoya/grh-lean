module

public import New.NumberTheory.Twists.TameCharacters
public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations

/-! # Integral measures evaluated at tame characters -/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

namespace New.Data

open Complex Circle Finset Fintype

variable {P : Parameters} {D : Data P} (ϑ : D.TameChar)

/-- `F` is an integral measure at the modulus `Q` of `ϑ`, that is, evaluation on a group ring
element that is integral away from `Q`: there are finitely many points `u a` of `U(1)(𝔸)` and
complex numbers `c a` such that (a) `‖j (c a)‖ ≤ 1` for every prime `p` prime to the norms of the
places in `Q` and every ring map `j : ℂ →+* ℂ_[p]`, and (b) `F ϑ' = ∑ a, c a * ϑ' (u a)` for all
tame `ϑ'` of modulus `Q`. -/
def TameChar.IsIntegralMeasure (F : D.TameChar → ℂ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (u : α → unitary (𝔸 D.E)) (c : α → ℂ),
    -- (a) the coefficients are integral at every prime that does not divide the norm `ϑ.normQ`
    (∀ a : α, c a ∈ Seesaw.integralAway ϑ.normQ) ∧
    -- (b) on characters of the same modulus, `F` is evaluation on `∑ a, c a [u a]`
    ∀ ϑ' : D.TameChar, ϑ'.Q = ϑ.Q → F ϑ' = ∑ a : α, c a * ϑ'.toAutChar.1 (u a)

/-- If `F` is an integral measure at the modulus `Q` of the tame character `ϑ`, that is, given on
the characters of modulus `Q` by an element of the group ring of `U(1)(𝔸)` that is integral away
from `Q`, then so is `ϑ' ↦ ‖F ϑ'‖ ^ 2`. Its element is the product of that of `F` and the image of
it under the conjugate-linear map with `[u] ↦ [u⁻¹]`. -/
lemma TameChar.IsIntegralMeasure.norm_sq {F : D.TameChar → ℂ} (hF : ϑ.IsIntegralMeasure F) :
    ϑ.IsIntegralMeasure fun ϑ' : D.TameChar ↦ (‖F ϑ'‖ : ℂ) ^ 2 := by
  obtain ⟨α, _, u, c, h_int, eq_sum⟩ := hF
  -- `‖F ϑ'‖² = F ϑ' * conj (F ϑ')` is a double sum, and `conj (ϑ'.toAutChar u) = ϑ'.toAutChar u⁻¹`
  -- the conjugate of `c y` is integral at `j` since `c y` is integral at `j ∘ conj`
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

end New.Data
