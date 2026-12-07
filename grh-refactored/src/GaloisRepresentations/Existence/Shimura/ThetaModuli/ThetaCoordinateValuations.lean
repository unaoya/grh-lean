module

public import GaloisRepresentations.Existence.Shimura.AbelianScheme.Basic
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.FlatClosure
public import GaloisRepresentations.Existence.Shimura.ThetaNormality.NormalGeneration
public import GaloisRepresentations.Existence.Shimura.Uniformisation.AdelicFrames
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.PELThetaTori
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.TorsionLattices
public import GaloisRepresentations.Existence.Shimura.ThetaModuli.PELPeriodData

/-!
# Valuations of theta coordinates at good places

Valuations give norm balls on the theta space with an explicit description in theta coordinates.

## Relation to the literature

Source: variant of known. G. Shimura, *On analytic families of polarized abelian varieties and automorphic functions* (1963). The PEL objects here are described by their complex uniformisations.
-/

open Analysis Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

namespace Existence.ThetaTori
end Existence.ThetaTori

@[expose] public section

noncomputable section

namespace Existence

open AddSubgroup Submodule Variety Complex Function NumberField AddChar Set thetaSpace
  IsAppellHumbert PEL

namespace ThetaTori
open ThetaFunction.ThetaTori

variable {E : Type} [Field E] [CMBase E] {D : PEL E} {g : GL D.Index (𝔸f E)}
  {ℓ : Matrix D.Index D.Index ℂ} {y z : D.Index → E} {V : Type} [FinComplexSpace V]
  (x : PeriodMap D g ℓ V) {s t : D.dualTorsion} {u : V} {S : AddSubgroup (AdelicTorsion E D.Index)}
  {S' : AddSubgroup (AdelicTorsion E D.Index)}

namespace PeriodMap

/-- Let `v` be a valuation on `ℂ`, let `u` lie in the lattice over `T` and let `t ∈ T`. The product
`χ(u) · c_u(t)` of the multiplier and of the character `x.bicharacter` attached to `u` has
valuation `1`: both factors are roots of unity. -/
lemma valuation_multiplier_mul_bicharacter_eq_one (v : Valuation ℂ NNReal)
    (hu : u ∈ x.latticeOver D.dualTorsion) :
    v (x.multiplier u * x.bicharacter hu t) = 1 := by
  -- Both factors are roots of unity by `exp_riemannForm_pow_eq_one`, as `#T` multiplies the lattice
  -- over `T` into `x.periodLattice`.
  have h_beta_card : Nat.card D.dualTorsion • x.intAction D.rescaledBeta u ∈ x.periodLattice :=
    x.card_nsmul_mem_periodLattice (x.intAction_rescaledBeta_mem_latticeOver le_rfl hu)
  -- `v (exp (π i e(β₁ u, w))) = 1` whenever `#T • w` lies in the period lattice.
  have h_val_exp : ∀ w : V, Nat.card D.dualTorsion • w ∈ x.periodLattice →
      v (cexp (Real.pi * I * x.automorphyForm.riemannForm (x.intAction D.rescaledBeta u) w)) = 1 :=
    fun w hw ↦ valuation_eq_one_of_pow_eq_one (by simp [Nat.card_pos.ne'])
      (x.isAppellHumbert_periodLattice.exp_riemannForm_pow_eq_one h_beta_card hw)
  have h_mult : v (x.multiplier u) = 1 := by
    simpa [canonicalMultiplier] using h_val_exp u (x.card_nsmul_mem_periodLattice hu)
  -- The character value is the square of `exp (π i e(β₁ u, a_t))`, `a_t` the lift of `t`.
  have h_char_eq : x.bicharacter hu t =
      cexp (Real.pi * I *
        x.automorphyForm.riemannForm (x.intAction D.rescaledBeta u) (x.torsionLift t)) ^ 2 := by
    simp [bicharacter, RealComplexForm.riemannPhase, two_mul, add_mul, exp_add, sq]
  rw [map_mul, h_mult, h_char_eq, map_pow,
    h_val_exp _ (x.card_nsmul_mem_periodLattice (x.torsionLift_mem_latticeOver t)), one_pow,
      mul_one]

/-- At the trivial valuation `1` on ℂ, the form `x.automorphyForm` of the polarised period map `x`
and its multiplier `x.multiplier` satisfy `HasGoodReduction` of level `D.paddedNorm`. This means the
conditions of `IsAmpleType` hold, some natural `N` with `v(N) = 1` maps the dual lattice into the
lattice, the level `D.paddedNorm > 1` has `v(D.paddedNorm) = 1`, and the sup norm is
multiplicative. -/
lemma hasGoodReduction_one :
    HasGoodReduction x.automorphyForm x.multiplier (1 : Valuation ℂ NNReal) D.paddedNorm := by
  -- The multiplier takes the values `±1` on `x.periodLattice`; the exponent is the `2 * n * m` of
  -- `exp_riemannForm_pow_eq_one` with `n = m = 1`.
  have h_sign : ∀ l ∈ x.periodLattice, x.multiplier l ^ (2 * 1 * 1) = 1 := by
    intro l hl
    exact x.isAppellHumbert_periodLattice.exp_riemannForm_pow_eq_one (n := 1) (m := 1)
      (by simp [intAction_mem_periodLattice, hl]) (by simpa using hl)
  have h_dual : ∃ N : ℕ, (1 : Valuation ℂ NNReal) (N : ℂ) = 1 ∧
      ∀ a ∈ x.automorphyForm.dualLattice, N • a ∈ x.periodLattice := by
    simp [x.isAppellHumbert_periodLattice.exists_nsmul_mem_of_mem_dualLattice]
  have h_ample : IsAmpleType x.automorphyForm x.multiplier :=
    { finite_order := ⟨2 * 1 * 1, by simp, h_sign⟩ }
  have h_val_r : (1 : Valuation ℂ NNReal) (D.paddedNorm : ℂ) = 1 := by
    simp [D.three_le_paddedNorm.trans_lt', ne_of_gt]
  have h_one_lt : 1 < D.paddedNorm := by linarith [D.three_le_paddedNorm]
  refine ⟨h_ample, h_dual, h_val_r, h_one_lt, ?_⟩
  -- For the trivial valuation a size takes the values 0 and 1, so the sup norm of a theta function
  -- is 1 unless the function is zero; a product of nonzero entire functions is nonzero.
  -- `@` names the theta functions, which are implicit arguments of `LatticeForm.sizes`.
  rintro B C _ _ @⟨_, f, -, hf, -⟩ @⟨_, f', -, hf', -⟩
  -- A nonzero entire function has theta norm `1`: a norm other than `1` means every size is `0`,
  -- so the function vanishes on the torsion points, hence everywhere.
  have h_norm_one : ∀ (B : LatticeForm x.periodLattice) (f : V → ℂ), Differentiable ℂ f →
      f ≠ 0 → B.thetaNorm 1 f = 1 := by
    intro B f hf hf_ne
    by_contra h_nm
    have h_not_greatest : ¬IsGreatest (range (B.sizeAt 1 f)) 1 := mt IsGreatest.csSup_eq h_nm
    have h_torsion_zero : ∀ y : torsionPoints x.periodLattice, f y = 0 := by
      -- `-map_mul` keeps the valuation of each product in one piece.
      simpa [IsGreatest, LatticeForm.sizeAt, upperBounds, -map_mul,
        Valuation.one_apply_le_one, thetaShift_apply] using h_not_greatest
    exact hf_ne (eq_zero_of_torsionPoints hf h_torsion_zero)
  -- The three sup norms are `0` or `1`.
  rw [← sizeAt_mul]
  show (B + C).thetaNorm 1 (f * f') = B.thetaNorm 1 f * C.thetaNorm 1 f'
  by_cases hf_zero : f = 0
  · simp [hf_zero, thetaNorm_zero]
  by_cases hf'_zero : f' = 0
  · simp [hf'_zero, thetaNorm_zero]
  have h_prod_ne : f * f' ≠ 0 := fun h_prod ↦
    hf'_zero (eq_zero_of_differentiable_of_mul_eq_zero hf hf' h_prod hf_zero)
  rw [h_norm_one (B + C) (f * f') (hf.mul hf') h_prod_ne, h_norm_one B f hf hf_zero,
    h_norm_one C f' hf' hf'_zero, mul_one]

/-- For a valuation `v` on `ℂ`, every theta coordinate `θ_i` has the theta norm of `θ_0`. The theta
norm of f is the supremum, over torsion points a, of the size v(exp(-B(a, a)/2)·f(a)). -/
lemma thetaNorm_thetaCoord (v : Valuation ℂ NNReal) (i : D.dualTorsion) :
    x.automorphyForm.thetaNorm v (x.thetaCoord i) = x.automorphyForm.thetaNorm v
      (x.thetaCoord 0) := by
  -- `x.thetaCoord i` is the translate of `x.thetaCoord 0` by `x.torsionLift i` up to a factor of
  -- valuation `1`.
  calc
    _ = x.automorphyForm.thetaNorm v (x.automorphyForm.thetaShift (x.torsionLift i)
      (x.thetaCoord 0)) := by
      rw [torsionLift, x.thetaShift_thetaCoord (frameTorsionClass_ratLift _) 0,
        thetaNorm_smul, x.valuation_multiplier_mul_bicharacter_eq_one, one_mul, add_zero]
    _ = _ := x.hasGoodReduction_one.thetaNorm_thetaShift
        (x.dualLattice_periodLattice.ge (x.torsionLift_mem_latticeOver i))

/-- Normal generation: let `v` be a valuation of good reduction for `x.automorphyForm`,
`x.multiplier` and the level `r = D.paddedNorm`, and let `θ_t = x.thetaCoord t` be the theta
coordinates. Then, for any `c ∈ T`, the forms of degree `r^j` in the `θ_t` with coefficients in the
valuation ring are exactly the theta functions of type `(r^j B, χ^(r^j))` in the ball of
`θ_c^(r^j)`. This ball consists of those theta functions `f` whose size
`v(exp(-r^j B(a, a) / 2) · f(a))` at every torsion point `a` (a vector of finite order modulo the
period lattice) is at most the supremum of the sizes of `θ_c^(r^j)`. -/
lemma formSpan_eq_normBall (v : Valuation ℂ NNReal)
    (hG : HasGoodReduction x.automorphyForm x.multiplier v D.paddedNorm)
    (c : D.dualTorsion) (j : ℕ) :
    formSpan v.valuationSubring x.thetaCoord (D.paddedNorm ^ j) =
    (hG.pow j).normBall (x.thetaCoord c ^ D.paddedNorm ^ j) := by
  -- The span of the `x.thetaCoord t` holds the translates of `x.thetaCoord c` by the dual lattice,
  -- by `thetaShift_thetaCoord`.
  have h_shift :
      ∀ u ∈ x.automorphyForm.dualLattice,
        x.automorphyForm.thetaShift u (x.thetaCoord c) ∈ span v.valuationSubring
          (range x.thetaCoord) := by
    rw [x.dualLattice_periodLattice]
    intro u hu
    obtain ⟨y, hy, rfl⟩ := mem_classLattice.mp hu
    rw [x.thetaShift_thetaCoord (s := ⟨frameTorsionClass g y, hy⟩) rfl c]
    exact smul_mem _ (⟨_, (x.valuation_multiplier_mul_bicharacter_eq_one v _).le⟩ : v.integer)
      (subset_span ⟨_, rfl⟩)
  -- So it holds the ball of `x.thetaCoord c`; conversely all `x.thetaCoord t` have the same norm.
  have h_range : range x.thetaCoord ⊆ hG.normBall (x.thetaCoord c) := by
    simp [hG.mem_normBall, thetaNorm_thetaCoord, range_subset_iff]
  have h_lattice (u : V) (hu : D.paddedNorm • u ∈ x.periodLattice) :
    u ∈ x.latticeOver D.lagrangian :=
    x.latticeOver_mono D.torsion_mem_lagrangian ((x.nsmul_mem_latticeOver hG.one_lt.ne_bot).mp hu)
  have h_span : span v.valuationSubring (range x.thetaCoord) = hG.normBall (x.thetaCoord c) :=
    span_eq_of_le _ h_range fun f hf ↦
      hG.mem_of_mem_normBall (x.thetaCoord_mem_thetaSpace c) le_rfl hG.isAppellHumbert
        (x.thetaCoord_mem_thetaSpace c) hf.left h_shift hf
  -- Normal generation, since `x.thetaCoord c` is a theta function for
  -- `x.latticeOver D.lagrangian ⊇ r⁻¹ x.periodLattice`.
  rw [formSpan, h_span]
  exact hG.normBall_pow_pow (x.thetaCoord_mem_thetaSpace c)
    (x.isAppellHumbert_latticeOver_lagrangian.mul_riemannPhase _)
      (x.thetaCoord_mem_thetaSpace_lagrangian c)
    h_lattice j

/-- The theta functions θ_t, t in T, have no common zero: for every z in V the vector (θ_t(z))_t
is non-zero. -/
lemma thetaCoord_vector_ne_zero (z : V) : (x.thetaCoord · z) ≠ 0 := by
  -- Some theta function of degree `D.paddedNorm` does not vanish at `z`. By `formSpan_eq_normBall`
  -- for the trivial valuation it is a multiple of a form of degree `D.paddedNorm` in the
  -- `x.thetaCoord t`, so these cannot all vanish at `z`.
  intro h_zero
  obtain ⟨f, hf, hfz⟩ : ∃ f ∈ thetaSpace (x.multiplier ^ D.paddedNorm)
    (D.paddedNorm • x.automorphyForm), f z ≠ 0 :=
    x.isAppellHumbert_periodLattice.exists_mem_thetaSpace_nsmul_apply_ne_zero z D.paddedNorm
      x.hasGoodReduction_one.one_lt
  -- This is the case `j = 1` of `formSpan_eq_normBall`, whose powers are `D.paddedNorm ^ j`; so
  -- `hf` is restated with the exponent `D.paddedNorm ^ 1`.
  have h_pow_mem :
      x.thetaCoord 0 ^ D.paddedNorm ^ 1 ∈ thetaSpace (x.multiplier ^ D.paddedNorm ^ 1)
        (D.paddedNorm ^ 1 • x.automorphyForm) :=
    pow (x.thetaCoord_mem_thetaSpace 0) (D.paddedNorm ^ 1)
  have h_pow_ne : x.thetaCoord 0 ^ D.paddedNorm ^ 1 ≠ 0 := by simp [thetaCoord_ne_zero]
  obtain ⟨c, f₀, h_ball, rfl, -⟩ := (x.hasGoodReduction_one.pow 1).exists_eq_smul_normBall
    h_pow_mem h_pow_ne (g := f) (by simpa using hf)
  rw [← x.formSpan_eq_normBall 1 x.hasGoodReduction_one] at h_ball
  -- Evaluation at `z` sends `f₀` into a positive power of the zero module.
  set ev := mapHom (Pi.evalAlgHom (1 : Valuation ℂ NNReal).valuationSubring (fun _ : V ↦ ℂ) z)
  set M := span (1 : Valuation ℂ NNReal).valuationSubring (range x.thetaCoord)
  have h_eval : f₀ z ∈ ev M ^ D.paddedNorm ^ 1 := by
    rw [← map_pow]
    exact ⟨f₀, h_ball, rfl⟩
  have h_eval_zero : ev M = ⊥ := by simp [ev, M, map_span, ← range_comp', h_zero]
  rw [h_eval_zero, pow_one, bot_pow x.hasGoodReduction_one.one_lt.ne_bot, Submodule.mem_bot]
    at h_eval
  have h_smul_zero : (c • f₀) z = 0 := by simp [h_eval]
  exact hfz h_smul_zero

end PeriodMap

end ThetaTori

end Existence

end
