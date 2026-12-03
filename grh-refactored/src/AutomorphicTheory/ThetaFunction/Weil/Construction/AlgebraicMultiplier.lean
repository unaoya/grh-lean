module

public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import AutomorphicTheory.Weil.Construction.FiniteMultiplier

/-!
# Algebraic values of the finite Weil multiplier

The multiplier `χ_f(x) = υ(x)|x| ^ (-1 / 2)` has exponents `0` on the CM type and
`-1` on its conjugate. Its algebraic character gives its values and their p-adic norms.
-/

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace ThetaFunction

/-! ## The character `υ |·| ^ (-1 / 2)` on finite ideles -/

end ThetaFunction
namespace Weil.WeilData
open ThetaFunction

open NumberField Finset Variety

variable {E : Type} [Field E] [CMType E] [WeilData E]

open scoped Classical in
/-- The character `υ |·| ^ (-1 / 2)` of the finite ideles, with `υ` the splitting character, as an
algebraic Hecke character: its exponents are `0` on the CM type and `-1` on its conjugate. -/
def chiFinAlgebraic : AlgHeckeChar E :=
  IsHeckeOfType.toAlgebraic (k := -1)
    (m := fun σ : E →+* ℂ ↦ if σ = Φ (InfinitePlace.mk σ) then 0 else -1)
    (by simp)
    ((υ : HeckeChar E).isHeckeOfType_finPart fun z ↦ by
      simpa using υ_unit (z.map (MonoidHom.inl (InfinitePlace E → ℂ) (𝔸f E)))
        ⟨one_mem _, one_mem _⟩)

/-- Let `E` be a CM field with a chosen CM type and Weil data, and let `υ` be the splitting
character. For every finite idele `x`, the finite-idele character underlying the algebraic Hecke
character `chiFinAlgebraic`, evaluated at `x` and read in `ℂ`, equals
`chiFin x = υ(x)|x|^(-1/2)`. -/
lemma chiFinAlgebraic_apply (x : (𝔸f E)ˣ) :
    (chiFinAlgebraic.val.fst x : ℂ) = chiFin x := by
  simp [chiFinAlgebraic, IsHeckeOfType.toAlgebraic, HeckeChar.finPart, chiFin, chiAdelic,
    finIdeleAbs]

/-- The algebraic Hecke character `υ |·| ^ (-1 / 2)` has the exponent `0` at the embedding `Φ w` of
the CM type and `-1` at its conjugate. -/
lemma chiFinAlgebraic_exponent (w : InfinitePlace E) :
    chiFinAlgebraic.val.snd.toAdd (Φ w) = 0 ∧
    chiFinAlgebraic.val.snd.toAdd (star (Φ w)) = -1 := by
  simp [chiFinAlgebraic, IsHeckeOfType.toAlgebraic]

/-- Specialize the product formula to the CM type and the specified principal factor. -/
lemma chiFin_pow_eq_prod_of_principalFactor (x : (𝔸f E)ˣ) (y : Eˣ)
    (h_y : x ^ (chiFinAlgebraic (E := E)).principalUnitExponent / principalIdele y ∈
      (chiFinAlgebraic (E := E)).val.fst.ker ⊓ idelesUnitOff ∅) :
    let n := (chiFinAlgebraic (E := E)).principalUnitExponent
    (∀ w : FinPlace E, Valued.v ((x ^ n).val w) = Valued.v ((principalIdele y).val w)) ∧
      chiFin x ^ n = ∏ v : InfinitePlace E, Φ v (starRingEnd E y) := by
  intro n
  have h_unit := h_y.2
  have h_pow := chiFinAlgebraic.pow_eq_prod_of_principalFactor x y h_y
  refine ⟨fun w ↦ ?_, ?_⟩
  · have h_one : Valued.v ((x ^ n / principalIdele y).val w) = 1 :=
      mem_idelesUnitOff.1 h_unit w id
    rw [← div_mul_cancel (x ^ n) (principalIdele y), Units.val_mul]
    simp [h_one]
  · -- The exponents are `0` on the CM type and `-1` on its conjugate.
    rw [← chiFinAlgebraic_apply, h_pow, prod_embeddings_eq_prod_pairs]
    refine prod_congr rfl fun v _ ↦ ?_
    simp [chiFinAlgebraic_exponent v, starRingEnd_apply (R := E), map_star_complex]

/-- For Weil data on `E` and a finite idele `x`, there are `n > 0` and `y` in `Eˣ` such that `x ^ n`
and `y` have the same valuation at every finite place and
`(υ(x) |x| ^ (-1 / 2)) ^ n = ∏ v, Φ v ȳ`, over the embeddings `Φ v` of the CM type. -/
lemma exists_chiFin_pow_eq_prod (x : (𝔸f E)ˣ) :
    ∃ n > (0 : ℕ), ∃ y : Eˣ,
      (∀ w : FinPlace E, Valued.v ((x ^ n).val w) = Valued.v ((principalIdele y).val w)) ∧
      chiFin x ^ n = ∏ v : InfinitePlace E, Φ v (starRingEnd E y) := by
  obtain ⟨y, hy⟩ := (chiFinAlgebraic (E := E)).exists_principalUnitFactor x
  exact ⟨(chiFinAlgebraic (E := E)).principalUnitExponent,
    chiFinAlgebraic.principalUnitExponent_pos, y, chiFin_pow_eq_prod_of_principalFactor x y hy⟩

/-- For an embedding `ι` of `ℂ` into `ℂ_[p]`, the `p`-adic absolute value of
`υ(x) |x| ^ (-1 / 2)` is the product over the infinite places `v` of the absolute values of `x`
under the extension to the finite adeles of `y ↦ ι (Φ v ȳ)`, the embedding `weightEmbedding ι v`. -/
lemma norm_map_chiFin {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (x : (𝔸f E)ˣ) :
    ‖ι (chiFin x)‖ = ∏ v : InfinitePlace E, ‖adeleExtension (weightEmbedding ι v) x.val‖ := by
  rw [← chiFinAlgebraic_apply, chiFinAlgebraic.norm_padic_eq_prod, prod_embeddings_eq_prod_pairs]
  refine prod_congr rfl fun v _ ↦ ?_
  -- The exponents are `0` on the CM type and `-1` on its conjugate.
  have h_emb : ι.comp (star (Φ v)) = weightEmbedding ι v := by
    ext y
    simp [starRingEnd_apply (R := E), map_star_complex]
  simp [chiFinAlgebraic_exponent v, h_emb]

end Weil.WeilData
namespace ThetaFunction

end ThetaFunction

end
