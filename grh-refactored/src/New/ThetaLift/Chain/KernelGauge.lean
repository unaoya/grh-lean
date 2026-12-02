module

public import Lib.Weil.CompactLift.ThetaKernelDefs
public import Lib.Adelic.AutomorphicForms.PAdicGauge
public import Lib.Weil.DualPair.KernelLaws
public import New.NumberTheory.Fields.WeilData

/-!
# Kernel data with a given p-adic gauge bound

Finite translations change the base points of a bound, and scalar multiplication changes its
factor by the p-adic absolute value of the scalar.
-/

@[expose] public section

section OneLift

open New G Matrix Function Kernel Fintype NeZero Parameters IsUltrametricDist

variable {P : Parameters} {s : ℕ}
  {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {κ : NumberField.InfinitePlace (P.E s) → ℕ → ℕ} {e ea eb : NumberField.InfinitePlace (P.E s) → ℤ}

section Raises

variable {c : ℝ} {K : Subgroup (Gf (P.E s) n)} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {S : Type*} [AddCommGroup S] [Module ℂ S] (k : Kernel n n' κ e ea K S)

/-- The `p`-adic gauge `New.weylGauge` is ultrametric in the vector. -/
lemma New.weylGauge_add_le_max (g : Gf (P.E s) n) (ξ η : WeylIndex n κ → ℂ) :
    weylGauge κ e g (ξ + η) ≤ max (weylGauge κ e g ξ) (weylGauge κ e g η) := by
  have h_add : ιₚ ∘ (ξ + η) = ιₚ ∘ ξ + ιₚ ∘ η := funext fun i ↦ map_add ιₚ (ξ i) (η i)
  simpa only [weylGauge, h_add, mulVec_add] using norm_add_le_max _ _

/-- The data `Φ` whose kernel multiplies the `p`-adic gauge by at most `c`: for all `g`, `h` and
`ξ`, the gauge at `h * d'` of `jetMap (ω (g, h) Φ) ξ` is at most `max c 0` times the gauge at
`g * d` of `ξ`. The factor is `max c 0` so that `0` is a member for every real `c`; sums stay inside
because the gauge is ultrametric. -/
def New.Kernel.raises (d : Gf (E P s) n) (d' : Gf (E P s) n') (c : ℝ) : AddSubmonoid S where
  carrier :=
    {Φ : S | ∀ (g : Gf (P.E s) n) (h : Gf (P.E s) n') (ξ : WeylIndex n κ → ℂ),
      weylGauge κ ea (h * d') (k.jetMap (k.ω (g, h) Φ) ξ) ≤ max c 0 * weylGauge κ e (g * d) ξ}
  add_mem' hΦ hΨ g h ξ := by
    simp only [map_add, LinearMap.add_apply]
    exact (weylGauge_add_le_max _ _ _).trans (max_le (hΦ g h ξ) (hΨ g h ξ))
  zero_mem' := by simp [weylGauge, mul_nonneg]

/-- Let `k` be a theta kernel with data in `S`: the pairs of finite adelic points of rank `n`, `n'`
over the CM field `P.E s` act on `S` by `k.ω`, and `k.jetMap` sends a datum to a linear map from
vectors of weight `(κ, e)` in rank `n` to vectors of weight `(κ, ea)` in rank `n'`. Thus
`Φ ∈ k.raises d d' B` says that for all points `g`, `h` and vectors `ξ` the gauge at `h * d'` of
`jetMap (ω (g, h) Φ) ξ` is at most `max B 0` times the gauge at `g * d` of `ξ`. If this holds and
`‖ιₚ z‖ * B ≤ B'` for a complex number `z`, then it holds for `z • Φ` with `B'` in place of `B`. -/
lemma New.Kernel.smul_mem_raises {B : ℝ} {K : Subgroup (Gf (P.E s) n)}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {S : Type*} [AddCommGroup S] [Module ℂ S]
    (k : Kernel n n' κ e ea K S) {B' : ℝ} {Φ : S} {d : Gf (P.E s) n} {d' : Gf (P.E s) n'} {z : ℂ}
    (hΦ : Φ ∈ k.raises (p := p) d d' B) (hz : ‖(ιₚ z : ℂ_[p])‖ * B ≤ B') :
    z • Φ ∈ k.raises (p := p) d d' B' := by
  intro g g' ξ
  have h_nonneg : 0 ≤ weylGauge κ e (g * d) ξ := by simp [weylGauge]
  -- The kernel is linear in `Φ`, and `z` scales the gauge by `‖ιₚ z‖`.
  calc
    _ = ‖ιₚ z‖ * weylGauge κ ea (g' * d') (k.jetMap (k.ω (g, g') Φ) ξ) := by simp [weylGauge_smul]
    _ ≤ ‖ιₚ z‖ * (max B 0 * weylGauge κ e (g * d) ξ) := by grw [hΦ g g' ξ]
    _ = max (‖ιₚ z‖ * B) 0 * weylGauge κ e (g * d) ξ := by simp [← mul_assoc, mul_max_of_nonneg]
    _ ≤ _ := by grw [hz]

/-- Translating the datum by `(g₀, h₀)` amounts to translating the two base points: the translate
`k.ω (g₀, h₀) Φ` is in `k.raises (g₀ * d) (h₀ * d') B` exactly when `Φ` is in `k.raises d d' B`. -/
lemma New.Kernel.omega_mem_raises_iff {K : Subgroup (Gf (P.E s) n)}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {S : Type*} [AddCommGroup S] [Module ℂ S]
    (k : Kernel n n' κ e ea K S) {B : ℝ} {Φ : S} {d g₀ : Gf (P.E s) n} {d' h₀ : Gf (P.E s) n'} :
    k.ω (g₀, h₀) Φ ∈ k.raises (p := p) (g₀ * d) (h₀ * d') B ↔ Φ ∈ k.raises (p := p) d d' B := by
  -- `ω(g, h) ω(g₀, h₀) = ω(g g₀, h h₀)`, and `(g, h) ↦ (g g₀, h h₀)` is a bijection.
  refine ⟨fun hΦ g h ξ ↦ ?_, fun hΦ g h ξ ↦ ?_⟩
  · simpa only [k.omega_omega, Prod.mk_mul_mk, mul_assoc, inv_mul_cancel_left, inv_mul_cancel,
    mul_one]
      using hΦ (g * g₀⁻¹) (h * h₀⁻¹) ξ
  · simpa only [k.omega_omega, Prod.mk_mul_mk, mul_assoc] using hΦ (g * g₀) (h * h₀) ξ

end Raises

end OneLift
