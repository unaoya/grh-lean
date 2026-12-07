module

public import Foundations.Analysis.General.Analysis.LaplaceResidues
public import NumberTheory.DirichletL.QuadraticTwist
public import NumberTheory.DirichletL.LegendrePrimeSum

/-!
# The one-sided criterion for a zero-free half-plane

`DirichletCharacter.LFunction_ne_zero_of_eventually_remainder_le`: an eventual upper bound `R_q(x) ≤ x ^ (β - 1)` for the
remainder of a sum over prime powers `≡ 1` mod `q` with weights depending on a prime `d`, for all
`d` of a suitable class, excludes zeros `s ≠ 1` of the `L(s, ψ)`, `ψ` mod `q`, in `re s > β`.

Notions from other files:
* `LegendrePrimeSum.primeRemainder d q x`: the remainder `R_q(x) = ∑_{n ≤ x} λ(n) (1/n - 1/x) - log x / φ(q) - c_q`,
  where `λ(n) = Λ(n) (1 - (n/d))` for `n ≡ 1` mod `q` and `0` otherwise, and `c_q` is a constant.
* `DirichletCharacter.entireL ψ`: the entire function `L(s, ψ)`, times `s - 1` if `ψ` is principal.
* `DirichletCharacter.quadTwist ψ d`: the product of `ψ` and the Legendre symbol `(·/d)`.
* `HasLaplaceResidues E r`: the transform `∫₀^∞ E(v) e^{(1-s)v} dv` continues meromorphically, with at most
  simple poles in `re s > 0` and residues `r`.

## Relation to the literature

The hypotheses concern only the remainders, for all primes `d` of the class, and not the real zeros
of the `L(s, ψ)`. In the literature: a one-sided bound for a weighted sum over primes `≡ 1` modulo
`q` gives a zero-free half-plane if there are no real zeros. Related work: M. Suzuki, On variants of
Chebyshev's conjecture, arXiv 2411.07436, 2024; Montgomery–Vaughan, Multiplicative Number Theory I,
§15.1–15.2, 2007; Landau, Über einen Satz von Tschebyschef, 1905.
-/

open ClassField MatrixAlgebra NumberFields

@[expose] public section


open Complex Filter Nat Real Set MeasureTheory Topology

/-- **One-sided criterion.** Let `q₀` be a positive even integer, let `d₀` be prime to `q₀`, and let `β > 1/2`. Suppose that for each prime `d ≡ d₀` mod `q₀` the remainder
`LegendrePrimeSum.primeRemainder d q₀ x = ∑_{n ≤ x} λ(n) (1/n - 1/x) - log x / φ(q₀) - c` is at most `x ^ (β - 1)`
for all large `x`; here `λ(n) = Λ(n) (1 - (n/d))` for `n ≡ 1` mod `q₀` and `0` otherwise, and
`c = re (LegendrePrimeSum.logDerivMean d q₀ 1)`. Then `L(s₀, ψ) ≠ 0` for every character `ψ` modulo `q₀` and every
`s₀ ≠ 1` with `re s₀ > β`. -/
theorem DirichletCharacter.LFunction_ne_zero_of_eventually_remainder_le {q₀ : ℕ} [NeZero q₀] (hq₀ : 2 ∣ q₀) {d₀ : ℕ}
    (hd₀_cop : d₀.Coprime q₀) {β : ℝ} (hβ : 1 / 2 < β)
    (h_bound : ∀ d : Primes, (d : ℕ) ≡ d₀ [MOD q₀] →
      ∀ᶠ x : ℝ in atTop, LegendrePrimeSum.primeRemainder d q₀ x ≤ x ^ (β - 1))
    (ψ : DirichletCharacter ℂ q₀) {s₀ : ℂ} (hs₀_ne : s₀ ≠ 1) (hs₀_re : β < s₀.re) :
    ψ.LFunction s₀ ≠ 0 := by
  -- Choose `d` with no twisted zero in `β ≤ re s`, `|im s| ≤ |im s₀|`. There the residue `r s` of
  -- the transform of the remainder (`HasLaplaceResidues`) is `n(s) / (φ(q₀) s (1 - s))`, with `n(s)` the sum
  -- of the orders at `s` of the `DirichletCharacter.entireL χ` (`L(s, χ)`, times `s - 1` for principal `χ`), `χ` mod
  -- `q₀`. It is `≥ 0` at real `x > β`, so `0` at `s₀` by Landau's lemma.
  have h_mod (d : Primes) (hd : ((d : ℕ) : ZMod q₀) = d₀) : (d : ℕ) ≡ d₀ [MOD q₀] :=
    (ZMod.natCast_eq_natCast_iff d d₀ q₀).1 hd
  obtain ⟨d, hd, h_twist⟩ : ∃ d : Primes, ((d : ℕ) : ZMod q₀) = d₀ ∧
      ∀ (χ : DirichletCharacter ℂ q₀) (s : ℂ),
        β ≤ re s → |im s| ≤ |s₀.im| → DirichletCharacter.entireL (DirichletCharacter.quadTwist χ d) s ≠ 0 :=
    DirichletCharacter.exists_prime_entireL_quadTwist_ne_zero |s₀.im| hβ ((ZMod.isUnit_iff_coprime d₀ q₀).2 hd₀_cop)
      hq₀
  have hd_cop : q₀.Coprime d := Coprime.symm ((h_mod d hd).gcd_eq.trans hd₀_cop)
  have hd_odd := (hd_cop.of_dvd_left hq₀).odd_of_left
  have hd_two : (d : ℕ) ≠ 2 := by have := odd_iff.mp hd_odd; omega
  let n (s : ℂ) : ℕ := ∑ χ : DirichletCharacter ℂ q₀, analyticOrderNatAt (DirichletCharacter.entireL χ) s
  let r (s : ℂ) : ℂ :=
    (∑ χ : DirichletCharacter ℂ q₀,
      (analyticOrderNatAt (DirichletCharacter.entireL χ) s - analyticOrderNatAt (DirichletCharacter.entireL (DirichletCharacter.quadTwist χ d)) s : ℂ)) /
      φ q₀ / (s * (1 - s))
  have h_polar : HasLaplaceResidues (fun v : ℝ ↦ LegendrePrimeSum.primeRemainder d q₀ v.exp) r :=
    LegendrePrimeSum.hasLaplaceResidues_remainder hd_two hd_cop
  have hr (s : ℂ) (h_re : β < s.re) (h_im : |s.im| ≤ |s₀.im|) :
      r s = n s / φ q₀ / (s * (1 - s)) := by
    have h_twist_order (χ : DirichletCharacter ℂ q₀) :
        analyticOrderNatAt (DirichletCharacter.entireL (DirichletCharacter.quadTwist χ d)) s = 0 :=
      (DirichletCharacter.analyticOrderNatAt_entireL_eq_zero_iff (DirichletCharacter.quadTwist χ d) s).2 (h_twist χ s h_re.le h_im)
    simp [r, n, h_twist_order]
  -- `x (1 - x) ≥ 0` for `0 ≤ x ≤ 1`, and the Euler product rules out zeros at `x > 1`.
  have h_nonneg (x : ℝ) (hx : β < x) : 0 ≤ (r x).re := by
    have h_real : r x = (n x / φ q₀ / (x * (1 - x)) : ℝ) := by simpa using hr x hx (by simp)
    rw [h_real, ofReal_re]
    rcases le_or_gt x 1 with hx_le | hx_gt
    · have h_denom : 0 ≤ x * (1 - x) := mul_nonneg (by linarith) (sub_nonneg.2 hx_le)
      positivity
    · have hn : n x = 0 := Finset.sum_eq_zero fun χ _ ↦
        (DirichletCharacter.analyticOrderNatAt_entireL_eq_zero_iff χ x).2 (DirichletCharacter.entireL_ne_zero_of_one_lt_re χ (by simpa using hx_gt))
      simp [hn]
  have h_exp : ∀ᶠ v : ℝ in atTop, LegendrePrimeSum.primeRemainder d q₀ v.exp ≤ Real.exp ((β - 1) * v) := by
    filter_upwards [tendsto_exp_atTop.eventually (h_bound d (h_mod d hd))] with v hv
    rwa [mul_comm, exp_mul]
  have h_landau : r s₀ = 0 := h_polar.eq_zero_of_eventually_le (B := 1) (by linarith) h_nonneg (by simpa using h_exp) hs₀_re
  have hs₀_ne_zero : s₀ ≠ 0 := ne_zero_of_re_pos (by linarith)
  rw [hr s₀ hs₀_re le_rfl] at h_landau
  have h_count : n s₀ = 0 := by
    simpa [hs₀_ne_zero, sub_ne_zero.2 hs₀_ne.symm, NeZero.ne] using h_landau
  have h_entire : DirichletCharacter.entireL ψ s₀ ≠ 0 := (DirichletCharacter.analyticOrderNatAt_entireL_eq_zero_iff ψ s₀).1
    (Finset.sum_eq_zero_iff.1 h_count ψ (Finset.mem_univ ψ))
  -- Away from `s = 1`, `DirichletCharacter.entireL ψ` is `L(s, ψ)` or `(s - 1) L(s, ψ)`.
  rw [DirichletCharacter.entireL] at h_entire
  split_ifs at h_entire with hψ
  · subst hψ
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs₀_ne] at h_entire
    exact right_ne_zero_of_mul h_entire
  · exact h_entire
