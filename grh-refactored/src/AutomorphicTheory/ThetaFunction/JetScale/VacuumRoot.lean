module

public import NumberTheory.CyclotomicTower.NumberTheory.Field.WeilData

/-! # The principal scalar of the Weil vacuum -/

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section


namespace ThetaFunction
end ThetaFunction
namespace CyclotomicTower.Parameters
open ThetaFunction

open NumberField Finset Circle InfinitePlace

/-- The principal f-th root of the complex number (chiFin α)⁻¹ = υ(α)⁻¹|α|^(1/2), where
α = `CyclotomicTower.Parameters.α`, υ is the splitting character of the Weil data of E, |α| is the idele norm
and f is the number of infinite places of E. -/
noncomputable def vacuumRoot (P : Parameters) (s : ℕ) : ℂ :=
  (chiFin (α P s))⁻¹ ^ (Core.numInfPlaces (P.E s) : ℂ)⁻¹

/-- The power of `s₀ = vacuumRoot P s` by the number of infinite places of `E` is `(chiFin α)⁻¹`,
where `chiFin α = υ(α) |α|^(-1/2)` for the idele `α` and the splitting character `υ` of `E`. -/
lemma vacuumRoot_pow_numInfPlaces (P : Parameters) (s : ℕ) :
    vacuumRoot P s ^ Core.numInfPlaces (P.E s) = (chiFin (P.α s))⁻¹ := by
  rw [vacuumRoot, Complex.cpow_nat_inv_pow _ Fintype.card_ne_zero]

/-- Let `E = K(ζ)` with `K = ℚ(√-d)`, and let `f` be the number of infinite places of `E`. Let
`α = P.α s` be the finite idele of `E` with component `1 / P'(ζ)` at the places dividing
`(1 + √-d) / 2` and `1` elsewhere. The number `s₀ = vacuumRoot P s` is the principal `f`-th root of
`υ(α)⁻¹ |α|^(1/2)`, with `|α|` the idele norm. For every automorphism `σ` of `ℂ` over `K`, the
square `‖σ s₀‖ ^ 2` is the root discriminant of `E` divided by `√d`. -/
lemma norm_gal_vacuumRoot (P : Parameters) (s : ℕ) (σ : Gal(ℂ/K P)) :
    ‖σ (vacuumRoot P s)‖ ^ 2 = rootDiscr (P.E s) / √P.d := by
  have h_sum (τ : P.E s →+* ℂ) : (WeilData.chiFinAlgebraic (E := P.E s)).val.snd.toAdd τ +
      (WeilData.chiFinAlgebraic (E := P.E s)).val.snd.toAdd (star τ) = -1 := by
    obtain ⟨h_pos, h_neg⟩ := WeilData.chiFinAlgebraic_exponent (InfinitePlace.mk τ)
    obtain h_eq | h_eq := Φ_mk_eq_or_star_eq τ
    · rw [← h_eq, h_pos, h_neg, zero_add]
    · rw [← h_eq, star_star, h_neg, h_pos, add_zero]
  have h_chi (ρ : ℂ →+* ℂ) : ‖ρ (chiFin (P.α s))‖ = (√(finIdeleAbs (P.α s)))⁻¹ := by
    simpa [WeilData.chiFinAlgebraic_apply] using
      (WeilData.chiFinAlgebraic (E := P.E s)).norm_map_eq_sqrt_finIdeleAbs_zpow (P.α s) h_sum ρ
  have h_chi_id : ‖chiFin (P.α s)‖ = (√(finIdeleAbs (P.α s)))⁻¹ := h_chi (RingHom.id ℂ)
  have h_norm : ‖σ (vacuumRoot P s)‖ = ‖vacuumRoot P s‖ := by
    rw [← pow_left_inj₀ (n := Core.numInfPlaces (P.E s)) (norm_nonneg _) (norm_nonneg _)
      Fintype.card_ne_zero]
    simp only [← norm_pow, ← map_pow, vacuumRoot_pow_numInfPlaces, map_inv₀, norm_inv]
    exact congrArg (fun x : ℝ ↦ x⁻¹) ((h_chi (σ : ℂ →+* ℂ)).trans h_chi_id.symm)
  -- Raise both sides to the number `f` of infinite places. As `vacuumRoot ^ f = (chiFin α)⁻¹`, the
  -- left side becomes the idele norm of `α`; as `rootDiscr ^ f = ∏ v, v deltaE` and
  -- `v deltaE = v relDifferentGen * √d`, the right side becomes `∏ v, v relDifferentGen`.
  set f : ℕ := Core.numInfPlaces (P.E s) with hf
  have h_sqrt_pos : 0 < √(P.d : ℝ) := by simpa using NeZero.pos P.d
  have h_disc_pos : 0 < rootDiscr (P.E s) := rootDiscr_pos _
  rw [h_norm, ← pow_left_inj₀ (n := f) (by positivity) (by positivity) Fintype.card_ne_zero]
  calc (‖vacuumRoot P s‖ ^ 2) ^ f = (‖chiFin (P.α s)‖ ^ 2)⁻¹ := by
        rw [pow_right_comm, ← norm_pow, vacuumRoot_pow_numInfPlaces, norm_inv, inv_pow]
    _ = ideleAbs (finIdeleIncl (P.α s)) := by
        simp [chiFin, chiAdelic, norm_coe, ideleAbs_nonneg_and_ne_zero]
    _ = (∏ v : P.Φ s, v (P.deltaE s).val) / √P.d ^ f := by
        simp [ideleAbs_alpha_eq_prod, infinitePlace_apply_deltaE, prod_mul_distrib, hf,
          h_sqrt_pos.ne']
    _ = (rootDiscr (P.E s) / √P.d) ^ f := by rw [prod_deltaE_eq_rootDiscr_pow, div_pow]

end CyclotomicTower.Parameters
namespace ThetaFunction
end ThetaFunction
