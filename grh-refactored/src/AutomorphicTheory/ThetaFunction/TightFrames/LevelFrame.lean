module

public import AutomorphicTheory.ThetaFunction.TightFrames.UnitLinearForm

/-!
# Tight frames at a prescribed cyclotomic level

## Relation to the literature

Source: undetermined. The construction combines the powers of a cyclotomic
root of unity with the paired orbit and uses the existing multiplicity formula.
-/

open ClassField CyclotomicTower NumberFields ThetaFunction

@[expose] public section


namespace ThetaFunction

open ComplexConjugate Finset NumberField Parameters Real

variable (P : Parameters) (s : ℕ)

/-- The powers of the cyclotomic root of unity and the indices of the paired orbit. -/
abbrev levelFrameIndex := Fin (P.q₁ s) ⊕ P.pairedOrbitIndex s

/-- Cyclotomic powers followed by the paired orbit frame. -/
noncomputable def levelFrameVector : levelFrameIndex P s → P.E s :=
  Sum.elim (fun i : Fin (P.q₁ s) ↦ P.ζ s ^ i.val) (P.pairedOrbitVector s)

/-- Multiplicities giving the prescribed level length `M`, with at least `R` copies per index
when the threshold of `frameCopies_spec` holds. -/
noncomputable def levelFrameCopies (M R : ℕ) : levelFrameIndex P s → ℕ :=
  frameCopies (P.q₁ s) (P.pairedOrbitLength s) M R

/-- The index with a unit linear form at this embedding. -/
noncomputable def levelUnitIndex (p : ℕ) [Fact p.Prime] [PadicPlace p] : levelFrameIndex P s :=
  if 1 ≤ ‖(ιₚ (conj (quadGen P.d)) : ℂ_[p])‖ then .inl 0 else .inr (P.lastPairedOrbitIndex s)

/-- Above the multiplicity threshold, the level frame has length `M` and at least `R` copies
at each index. At every prime and embedding, the distinguished vector gives a unit linear form. -/
theorem levelFrame_spec {M R : ℕ}
    (h_size : P.q₁ s * P.pairedOrbitLength s + R * (P.q₁ s + P.pairedOrbitLength s) ≤ M) :
    IsTightFrame (levelFrameVector P s) (levelFrameCopies P s M R) M ∧
      (∀ i : levelFrameIndex P s, R ≤ levelFrameCopies P s M R i) ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        P.HasUnitLinearForm s p (levelFrameVector P s (levelUnitIndex P s p)) := by
  obtain ⟨hv, -, h_coprime, hlast⟩ := P.pairedOrbitLength_spec s
  obtain ⟨hu, hc⟩ := frameCopies_spec hv h_coprime h_size
  refine ⟨hu, hc, fun p _ _ ↦ ?_⟩
  have hform := (P.unitLinearVector_spec s p).2
  by_cases hβ : 1 ≤ ‖(ιₚ (conj (quadGen P.d)) : ℂ_[p])‖
  · simpa [levelUnitIndex, levelFrameVector, unitLinearVector, hβ] using hform
  · simpa [levelUnitIndex, levelFrameVector, unitLinearVector, hβ, hlast] using hform

/-- The absolute value of the relative different generator is at least one at each place
where the absolute different generator has absolute value at least `√d`. -/
lemma one_le_norm_phi_relDifferentGen {P : Parameters} {s : ℕ} (τ : P.Φ s)
    (h_delta : √P.d ≤ τ (P.deltaE s)) :
    1 ≤ ‖Φ τ (P.relDifferentGen s : P.E s)‖ := by
  have h_sqrt : √P.d ≤ τ (P.relDifferentGen s : P.E s) * √P.d :=
    h_delta.trans_eq (infinitePlace_apply_deltaE τ)
  rw [← InfinitePlace.apply, mk_Φ]
  exact (le_mul_iff_one_le_left (by simp [NeZero.pos])).1 h_sqrt

/-- A bound on the dual-basis majorant also bounds the length of the paired orbit frame. -/
lemma pairedOrbitLength_le_of_dualBasis_bound (P : Parameters) (s : ℕ) {b : ℝ}
    (h_different : ∀ τ : P.Φ s, 1 ≤ ‖Φ τ (P.relDifferentGen s : P.E s)‖)
    (h_bound :
      let q := P.q₁ s
      let j := P.ceilLogQ₁ s
      let f := Fintype.card (P.Φ s)
      (q : ℝ) * (1 + q * (f * (P.d ^ j * (q * 2 ^ P.q₀)) ^ 2)) + (P.d ^ j + P.d ^ j) ≤ b) :
    (P.pairedOrbitLength s : ℝ) ≤ b := by
  have h_length := (P.pairedOrbitLength_spec s).2.1
  rw [dualResolutionFactor] at h_length
  set j : ℕ := P.ceilLogQ₁ s
  have h_sum : ∑ i : Fin (P.q₁ s).totient, ∑ τ : P.Φ s, ‖Φ τ (P.dualVector s i)‖ ^ 2 ≤
      P.q₁ s * (Fintype.card (P.Φ s) * (P.d ^ j * (P.q₁ s * 2 ^ P.q₀)) ^ 2) := by
    grw [norm_phi_dualVector_le (h_different _)]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    grw [Nat.totient_le]
  calc (P.pairedOrbitLength s : ℝ) = ‖(P.pairedOrbitLength s : ℂ)‖ :=
      (Complex.norm_natCast _).symm
    _ ≤ P.q₁ s * (1 + ∑ i : Fin (P.q₁ s).totient, ∑ τ : P.Φ s, ‖Φ τ (P.dualVector s i)‖ ^ 2)
          + (‖quadGen P.d‖ ^ j + ‖quadGen P.d‖ ^ j) := by
        grw [h_length, norm_add_le, norm_add_le, norm_mul, norm_pow, norm_pow, Complex.norm_conj,
          Complex.norm_natCast, Complex.norm_of_nonneg (by positivity)]
    _ ≤ P.q₁ s * (1 + P.q₁ s * (Fintype.card (P.Φ s) *
          (P.d ^ j * (P.q₁ s * 2 ^ P.q₀)) ^ 2)) + (P.d ^ j + P.d ^ j) := by
        grw [h_sum, norm_quadGen_le]
    _ ≤ b := h_bound

end ThetaFunction

end
