module

public import KeyTheorems.ChainVolume.CarrierForms.FirstFactorKernelBounds
public import AutomorphicTheory.AutomorphicForm.FormSpaces.ClassNumberBounds
public import MainProof.LowerBound.NormalizedChainVolume.ClassNumberBounds
public import MainProof.LowerBound.NormalizedChainVolume.LineCoordinates

/-! # Standard kernel bounds for the comparison -/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift ChainVolume

@[expose] public section

open Selmer

open Exchange

open Exchange

open ThetaLift.Rows Rows

open ThetaLift.Rows

open _root_.Exchange (CarrierIndex FlatIndex FirstFactorIndex AddedIndex)

open _root_.Exchange (firstFactorChar)

noncomputable section

open Real Fintype NeZero in
/-- Bound the squared first-factor size by adding the logarithmic bounds for the
class numbers, the kernel factors, the residue general linear group and the denominator. -/
private lemma Exchange.firstFactorSize_sq_le_exp
    {E : Type} [Field E] [CMType E]
    (𝔪 : Modulus E) (φ : ℂ ≃+* ℂ) {m g M n e d : ℕ} {H : ℤ} {a b : ℝ}
    (hg : 0 < g) (hM : 0 < M) (hH : 0 < H)
    (h_denominator : H ≤ ((M : ℤ) ^ n) ^ 3)
    (h_carrier : Nat.card (StdClasses (stdLevel E (CarrierIndex m))) ≤ exp a)
    (h_source : Nat.card (StdClasses (stdLevel E (Fin m))) ≤ exp a)
    (h_residue : Nat.card 𝔪.ResidueRing ≤ (M ^ 2) ^ e) :
    ‖φ (g ^ 2)‖ ^ 2 *
        (Nat.card (StdClasses (stdLevel E (CarrierIndex m))) *
          (Nat.card (StdClasses (stdLevel E (Fin m))) *
            (exp b * exp b *
              (exp b * Fintype.card (GL (CarrierIndex m) 𝔪.ResidueRing) *
                √((H : ℝ) ^ 2 * (M ^ 9) ^ d))))) ^ 2 ≤
      exp (4 * log g + 2 * (2 * a + 3 * b + 2 * e * (3 * m) ^ 2 * log M +
        3 * n * log M + 9 * d * log M / 2)) := by
  have : NeZero g := ⟨hg.ne'⟩
  have : NeZero M := ⟨hM.ne'⟩
  have h_group : card (GL (CarrierIndex m) 𝔪.ResidueRing) ≤
      ((M ^ 2) ^ e) ^ Fintype.card (CarrierIndex m) ^ 2 := by
    rw [card_eq_nat_card]
    exact (card_GL_le _).trans (Nat.pow_le_pow_left h_residue _)
  grw [h_carrier, h_source, h_denominator, h_group, ← le_exp_of_log_le]
  all_goals simp [log_mul, ne, log_sqrt, pos, sqrt_eq_zero', ← pow_mul]
  ring_nf
  exact le_rfl

namespace AdmissibleData

open Real Matrix Finset Rows MvPolynomial Ideal ComplexConjugate Sum Fintype NeZero RingHom

variable {P : Parameters} {D : AdmissibleData P} {ϑ : (ClassField.TameChar D.E (D.M * D.N))}

/-- Let `q` be the bound on the number of determinants, `n ≤ (10 m + 1) q` a degree with `n ≤ D.M`
and `0 < H ≤ (n ^ n) ^ 3` a denominator. Then the constant `chosenGroupOrder ^ 2`, the two class
numbers, three kernel bounds `exp x₁`, the order of GL_{3m} over the residue ring and the bound on
`H` times the coordinates give at most exp(f m b log² b) after squaring. Here f = `D.f` is the
number of infinite places, b = `D.b` and `D.natB` the weight at the b-places, log b = `D.logB`,
`D.offWeight` the weight at the other places, `D.gap` = 2 r⁸ the gap, x₁ = `D.x₁` the second cut-off
and `D.chosenGroupOrder` a common multiple of the orders of the stabilisers. -/
lemma firstFactorSize_sq_le_exp {q n : ℕ} {H : ℤ}
    (hq : q = Fintype.card D.Φ * (D.natB + D.offWeight + D.gap + D.m * D.gap))
    (hn : n ≤ (10 * D.m + 1) * q) (hn_le_M : n ≤ D.M) (H_pos : 0 < H)
    (H_le : H ≤ (n ^ n) ^ 3) (φ : ℂ ≃+* ℂ) :
    ‖φ (D.chosenGroupOrder ^ 2)‖ ^ 2 *
        (Nat.card (StdClasses (stdLevel D.E (CarrierIndex D.m))) *
          (Nat.card (StdClasses (stdLevel D.E (Fin D.m))) *
            (rexp D.x₁ * rexp D.x₁ *
              (rexp D.x₁ * Fintype.card (GL (CarrierIndex D.m) (D.untwistedModulus 2).ResidueRing) *
                √((H : ℝ) ^ 2 * (D.M ^ 9) ^ ((12 * D.m + 1) * q)))))) ^ 2 ≤
      rexp (D.f * D.m * D.b * D.logB ^ 2) := by
  -- The scales bound the logarithm of the product after the class-number, residue-ring,
  -- and denominator estimates are applied.
  have h_scale :
      4 * log D.chosenGroupOrder +
        2 * (2 * D.x ^ 29 + 3 * D.x₁ +
          2 * (2 * Core.numInfPlaces D.E) * (3 * D.m) ^ 2 * log D.M +
          3 * n * log D.M + 9 * ((12 * D.m + 1) * q) * log D.M / 2) ≤
      D.f * D.m * D.b * D.logB ^ 2 := by
    grw [hn, hq]
    exact D.le_of_hasLogBound
  have h_carrier : card (CarrierIndex D.m) ≤ D.n D.m := by simpa using D.nat_le_of_hasLogBound
  have h_fin : card (Fin D.m) ≤ D.n D.m := by simpa using D.nat_le_of_hasLogBound
  have h_classes {l : Type} [Fintype l] [DecidableEq l] (hl : Fintype.card l ≤ D.n D.m) :
      Nat.card (StdClasses (stdLevel D.E l)) ≤ exp (D.x ^ 29) := by
    have h_bound := Space.card_stdClasses_le_exp_add_log_of_shortBasis
      (K := stdLevel D.E l) (B₀ := D.x ^ 29)
      (B₁ := ((2 * Core.numInfPlaces D.E * (2 * D.n D.m) ^ 2 : ℕ) : ℝ))
      P.conductor_mem_differentIdeal 1 (2 * D.n D.m) (by omega) principalLevel_le_stdLevel
      (by dsimp; push_cast; exact D.le_of_hasLogBound) le_rfl
    simpa only [Nat.cast_one, log_one, mul_zero, add_zero] using h_bound
  have h_denominator : H ≤ ((D.M : ℤ) ^ n) ^ 3 := H_le.trans (by
    exact_mod_cast Nat.pow_le_pow_left (Nat.pow_le_pow_left hn_le_M n) 3)
  have h_residue : Nat.card (D.untwistedModulus 2).ResidueRing ≤
      (D.M ^ 2) ^ (2 * Core.numInfPlaces D.E) :=
    Modulus.card_residueRing_le (D.ideal_untwistedModulus_eq_span.ge
      (by simp [← piM_mul_star, Ideal.mem_span_singleton])) (NeZero.pos _)
  exact (Exchange.firstFactorSize_sq_le_exp (D.untwistedModulus 2) φ
    (NeZero.pos D.chosenGroupOrder) (NeZero.pos D.M) H_pos h_denominator
    (h_classes h_carrier) (h_classes h_fin) h_residue).trans (exp_le_exp.mpr (by simpa using h_scale))

/-- The ranks of the five spaces in the three kernels are at most the gap `Δ = D.gap`. -/
lemma card_le_gap (j : D.LiftIndex) :
    card (Fin D.m) ≤ D.gap ∧
    card (CarrierIndex D.m) ≤ D.gap ∧
    card (Fin j) ≤ D.gap ∧
    card (FirstFactorIndex D.RowIndex D.m j) ≤ D.gap ∧
    card (AddedIndex D.m j) ≤ D.gap := by
  have h_gap : 40 * D.k ≤ D.gap := mod_cast (D.le_of_hasLogBound : (40 * D.k : ℝ) ≤ D.gap)
  have h_rank := D.r_add_one
  have h_m := D.hundred_mul_m_le_k
  have hk := D.k_pos
  have h_first : card (FirstFactorIndex D.RowIndex D.m j) ≤ D.gap := by
    refine (Exchange.card_firstFactorIndex (R := D.RowIndex) j.property.2).trans_le ?_
    rw [D.card_rowIndex]
    omega
  have hj : j.val ≤ D.m := j.property.2
  refine ⟨?_, ?_, ?_, h_first, ?_⟩ <;>
    simp only [AddedIndex, CarrierIndex, FlatIndex, Fintype.card_fin, Fintype.card_sum] <;> omega

end AdmissibleData

end
