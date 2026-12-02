module

public import New.ThetaFunction.TightFrames.UnitLinearForm
public import New.NumberTheory.Levels.LevelM.ChosenPlaces

/-!
# Cyclotomic tight frames at the level of the jet problem

The level determines the number of frame vectors and the copies of each that are
available for the sharpness argument.
-/

@[expose] public section

open Polynomial Finset ComplexConjugate NumberField

namespace New

namespace Data

open Parameters Real

variable {P : Parameters} (D : Data P)

/-- For admissible data `D` with exponent `s = D.towerExp`, so that `D.E = P.E s`, the generator
`relDifferentGen` of the relative different of `E/K` has absolute value at least 1 under the
embedding `Φ τ` of every infinite place `τ`. -/
lemma one_le_norm_phi_relDifferentGen (τ : D.Φ) :
    1 ≤ ‖Φ τ (P.relDifferentGen D.towerExp : D.E)‖ := by
  -- `|τ(deltaE)| = |τ(relDifferentGen)| √d`, and the lower bound for `|τ(deltaE)|` exceeds `√d`.
  have h_sqrt : √P.d ≤ τ (P.relDifferentGen D.towerExp : D.E) * √P.d :=
    (D.le_of_hasLogBound : √P.d ≤ τ (P.deltaE D.towerExp)).trans_eq (infinitePlace_apply_deltaE τ)
  rw [← InfinitePlace.apply, mk_Φ]
  exact (le_mul_iff_one_le_left (by simp [NeZero.pos])).1 h_sqrt

/-- Let `D` be admissible data with weight `b = exp D.logB`. Then
`d ^ j ≤ exp (logB / 100) = b ^ (1 / 100)` for the least integer `j = ceilLogQ₁` with `2 ^ j ≥ q₁`,
where the exponent `s` in `q₁ = P.q₁ s` is `D.towerExp`; `D.HasLogUpper F l` says `|F| ≤ exp l`. -/
lemma hasLogUpper_pow_ceilLogQ₁ :
    D.HasLogUpper ((P.d : ℝ) ^ P.ceilLogQ₁ D.towerExp) (D.logB / 100) := by
  -- The ranges of the data make `logB` large against `d`, `q₀` and `s`.
  have h_exponent : ((P.q₀ + 3 * D.towerExp + 10 : ℕ) * P.d : ℝ) ≤ D.logB / 100 :=
    D.le_of_hasLogBound
  have hd : (P.d : ℝ) ≤ exp P.d := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  rw [hasLogUpper_iff, abs_of_nonneg (by positivity)]
  calc (P.d : ℝ) ^ P.ceilLogQ₁ D.towerExp ≤ exp P.d ^ P.ceilLogQ₁ D.towerExp := by gcongr
    _ = exp (P.ceilLogQ₁ D.towerExp * P.d) := (exp_nat_mul _ _).symm
    _ ≤ exp ((P.q₀ + 3 * D.towerExp + 10 : ℕ) * P.d) := by grw [ceilLogQ₁_le]
    _ ≤ exp (D.logB / 100) := exp_le_exp.2 h_exponent

/-- Let `D` be data for the parameters `P` (a `Data P`), with weight `b = D.b` and field
`E = P.E s = K(ζ)` for `s = D.towerExp`. The vectors `e i = dualVector i`, `i < φ(q₁)`, are
`conj β ^ j` times the basis of `E/K` dual to the powers of `ζ` under the trace. A natural number
`h` equal to the complex number `dualResolutionFactor = q₁ (1 + ∑ i, ∑ τ, |τ(e i)| ^ 2) + β ^
j + conj β ^
j` is at most `b`. This number is the length of the tight frame in `pairedOrbitLength_spec`. -/
lemma le_b_of_eq_dualResolutionFactor {h : ℕ}
    (h_length : (h : ℂ) = P.dualResolutionFactor D.towerExp) : (h : ℝ) ≤ D.b := by
  -- After `h_sum` the bound is a polynomial in `q₁`, `D.f`, `2 ^ q₀` and `d ^ j`. The last step
  -- compares logarithmic sizes with `logB`; it finds `h_pow` as an instance.
  have h_pow : D.HasLogUpper ((P.d : ℝ) ^ P.ceilLogQ₁ D.towerExp) (D.logB / 100) :=
    D.hasLogUpper_pow_ceilLogQ₁
  rw [dualResolutionFactor] at h_length
  set j : ℕ := P.ceilLogQ₁ D.towerExp
  have h_sum : ∑ i : Fin D.q₁.totient, ∑ τ : D.Φ, ‖Φ τ (P.dualVector D.towerExp i)‖ ^ 2 ≤
      D.q₁ * (D.f * (P.d ^ j * (D.q₁ * 2 ^ P.q₀)) ^ 2) := by
    grw [norm_phi_dualVector_le (D.one_le_norm_phi_relDifferentGen _)]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    grw [Nat.totient_le]
  calc (h : ℝ) = ‖(h : ℂ)‖ := (Complex.norm_natCast h).symm
    _ ≤ D.q₁ * (1 + ∑ i : Fin D.q₁.totient, ∑ τ : D.Φ, ‖Φ τ (P.dualVector D.towerExp i)‖ ^ 2) +
          (‖quadGen P.d‖ ^ j + ‖quadGen P.d‖ ^ j) := by
        grw [h_length, norm_add_le, norm_add_le, norm_mul, norm_pow, norm_pow, Complex.norm_conj,
          Complex.norm_natCast, Complex.norm_of_nonneg (by positivity)]
    _ ≤ D.q₁ * (1 + D.q₁ * (D.f * (P.d ^ j * (D.q₁ * 2 ^ P.q₀)) ^ 2)) + (P.d ^ j + P.d ^ j) := by
        grw [h_sum, norm_quadGen_le]
    _ ≤ D.b := D.le_of_hasLogBound

/-- Let `D` be data for the parameters `P` (a `Data P`), with weight `b = D.b` and field
`E = D.E = K(ζ)`. There are `h` prime to `q₁` with `1 ≤ h ≤ b` and a tight frame `v` of length `h`
with multiplicities 1. That is, the `v i` lie in the lattice `𝔞₀ = E ∩ α Ô`, and
`∑ i, σ(v i) conj (τ(v i)) = h δ(σ, τ)` on the CM type. Moreover, for every prime `p` and embedding
`ιₚ : ℂ →+* ℂ_[p]`, some `y` among the powers of `ζ` and the `v i` makes
`periodFactor * conj (τ(y))` a unit at `ιₚ` for all `τ` in the CM type. -/
theorem shortPairedOrbit_spec :
    let h := P.pairedOrbitLength D.towerExp
    let v := P.pairedOrbitVector D.towerExp
    h.Coprime D.q₁ ∧ 1 ≤ h ∧ (h : ℝ) ≤ D.b ∧ IsTightFrame v 1 h ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        let y := P.unitLinearVector D.towerExp p
        (1 = y ∨ v (P.lastPairedOrbitIndex D.towerExp) = y) ∧ P.HasUnitLinearForm D.towerExp p y := by
  let h := P.pairedOrbitLength D.towerExp
  obtain ⟨hv, h_length, h_coprime, hi₀⟩ := P.pairedOrbitLength_spec D.towerExp
  have hq₁ : 1 < D.q₁ := one_lt_q₁
  change h.Coprime D.q₁ at h_coprime
  have h_pos : 1 ≤ h := by
    refine Nat.pos_of_ne_zero fun h_zero ↦ hq₁.ne' ?_
    simpa [h_zero] using h_coprime
  have h_short : (h : ℝ) ≤ D.b := D.le_b_of_eq_dualResolutionFactor h_length
  refine ⟨h_coprime, h_pos, h_short, hv, fun p _ _ ↦ ?_⟩
  -- The vector with unit coefficients is `ζ ^ 0` or the member `v i₀ = ζ e (φ(q₁) - 1)`.
  let y := P.unitLinearVector D.towerExp p
  obtain ⟨hy_eq, hy_unit⟩ := P.unitLinearVector_spec D.towerExp p
  exact ⟨hy_eq.imp Eq.symm (fun hy ↦ hi₀.trans hy.symm), hy_unit⟩

/-- Index set of the frame at the full level. -/
abbrev levelFrameIndex := Fin D.q₁ ⊕ P.pairedOrbitIndex D.towerExp

/-- Cyclotomic powers followed by the paired orbit frame. -/
noncomputable def levelFrameVector : D.levelFrameIndex → D.E :=
  Sum.elim (fun i : Fin D.q₁ ↦ P.ζ D.towerExp ^ i.val) (P.pairedOrbitVector D.towerExp)

/-- Multiplicities giving the level length. -/
noncomputable def levelFrameCopies : D.levelFrameIndex → ℕ :=
  frameCopies D.q₁ (P.pairedOrbitLength D.towerExp) D.M ⌈6 * D.f * D.b⌉₊

/-- The index with a unit linear form at this embedding. -/
noncomputable def levelUnitIndex (p : ℕ) [Fact p.Prime] [PadicPlace p] : D.levelFrameIndex :=
  if 1 ≤ ‖(ιₚ (conj (quadGen P.d)) : ℂ_[p])‖ then .inl 0 else .inr (P.lastPairedOrbitIndex D.towerExp)

/-- Let `D` be data for the parameters `P` (a `Data P`), with field `E = D.E = P.E s` for the
exponent `s = D.towerExp`, weight `b = D.b`, and `f = D.f` the number of infinite places of `E`. The
principal level `M = D.M` is the product of the two distinct primes `D.levelPrime 0` and
`D.levelPrime 1` of the data, which lie in `[b ^ 10, b ^ 11]`. There is a tight frame `v` of length
`M` with multiplicities `c i ≥ 6 f b`. Moreover, for every prime `p` and embedding
`ιₚ : ℂ →+* ℂ_[p]`, some `y = v i` makes `periodFactor * conj (τ(y))` a unit at `ιₚ` for all `τ` in
the CM type. -/
theorem levelFrame_spec :
    IsTightFrame D.levelFrameVector D.levelFrameCopies D.M ∧
      (∀ i : D.levelFrameIndex, 6 * D.f * D.b ≤ D.levelFrameCopies i) ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        P.HasUnitLinearForm D.towerExp p (D.levelFrameVector (D.levelUnitIndex p)) := by
  let h := P.pairedOrbitLength D.towerExp
  let I := P.pairedOrbitIndex D.towerExp
  let v := P.pairedOrbitVector D.towerExp
  obtain ⟨h_coprime, -, h_short, hv, h_unit⟩ := D.shortPairedOrbit_spec
  -- The threshold of `frameCopies_spec` for `R = ⌈6 f b⌉` is at most `D.M`.
  have h_large : D.q₁ * h + ⌈6 * D.f * D.b⌉₊ * (D.q₁ + h) ≤ D.M := by
    -- The comparison of logarithmic sizes finds `h ≤ b = exp logB` as an instance.
    have h_log : D.HasLogUpper h D.logB := ⟨by rwa [ite_eq_left rfl, Nat.abs_cast]⟩
    exact D.nat_le_of_hasLogBound
  let u : Fin D.q₁ ⊕ I → D.E := Sum.elim (fun i : Fin D.q₁ ↦ P.ζ D.towerExp ^ i.val) v
  obtain ⟨hu, hc⟩ := frameCopies_spec hv h_coprime h_large
  refine ⟨hu, fun j ↦ Nat.ceil_le.1 (hc j), fun p _ _ ↦ ?_⟩
  have hform := (P.unitLinearVector_spec D.towerExp p).2
  have hlast := (P.pairedOrbitLength_spec D.towerExp).2.2.2
  by_cases hβ : 1 ≤ ‖(ιₚ (conj (quadGen P.d)) : ℂ_[p])‖
  · simpa [levelUnitIndex, levelFrameVector, unitLinearVector, hβ] using hform
  · simpa [levelUnitIndex, levelFrameVector, unitLinearVector, hβ, hlast] using hform


end Data

end New
