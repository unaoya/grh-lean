module

public import New.Determinant.Twist.Statement
public import New.OneLift.TwistRatios.AlgebraicPart
public import New.OneLift.TwistRatios.TwistedValueHeights
public import New.OneLift.HeckeValues.AlgebraicPartIntegrality
public import New.OneLift.HeckeValues.AlgebraicPartSizeCore
public import New.Reduction.Lattices.Heights

/-!
# Height of the normalized pair lift

The height bound obtained from the size and denominator estimates for the normalized pair lift.
-/

@[expose] public section

noncomputable section

/-!
## Critical pairs with an empty row and the height of the squared norm of the lift

* `New.Data.emptyRowPair_spec`: critical pairs with an empty row over a given character of weight
  zero.
* `New.Data.heightLe_norm_normalizedPairLift_sq`: the height of the untwisted value of a main pair.
* `New.Data.CriticalPair.IsMainPair.negWeight_sub_z_mem_Icc`: the range of the jet degrees of a main
  pair.
-/

namespace New.Data

variable {P : Parameters} {D : Data P}

open Fintype Real WeilData CriticalPair AutChar

/-- Empty-row critical pair over a tame character, of half the specified rank. -/
noncomputable def emptyRowPair (n : Type) [Fintype n] (h_four_le : 4 ≤ card n)
    (h_le_t : card n ≤ D.t) (χ : tameChars D.finite_isChosen.toFinset) : D.CriticalPair :=
  let z := card n / 2
  let ν := χ.val.1
  let ψ := χ.val.2
  have hz_mem : z ∈ Set.Icc 1 D.t := ⟨by dsimp [z]; omega, by dsimp [z]; omega⟩
  { character := ν * (upsilonU1 ^ z)⁻¹
    negWeight _ := z
    tamePart := ψ
    z := z
    hasWeight := by
      have hw : ν.HasWeight 0 ψ := χ.property.1
      have hm : (ν * (upsilonU1 ^ z)⁻¹).HasWeight (0 + -fun _ ↦ (z : ℤ)) (ψ * 1⁻¹) :=
        hw.mul (hasWeight_upsilonU1_pow z).inv
      rwa [zero_add, inv_one, mul_one] at hm
    tamePart_eq_one w hw := χ.property.2 w (by simpa using hw)
    z_mem := hz_mem
    le_negWeight _ := le_rfl
    negWeight_le _ := (show (z : ℝ) ≤ D.t by exact_mod_cast hz_mem.2).trans D.le_of_hasLogBound }

/-- Character, tame part, and row of the specified pair. -/
lemma emptyRowPair_spec (n : Type) [Fintype n] (h_four_le : 4 ≤ card n) (h_le_t : card n ≤ D.t)
    (h_even : 2 ∣ card n) (χ : tameChars D.finite_isChosen.toFinset) :
    let p := D.emptyRowPair n h_four_le h_le_t χ
    (rankTwist p.character n = χ.val.1 ∧ p.tamePart = χ.val.2) ∧ p.HasEmptyRow n := by
  have hz : card n = 2 * (card n / 2) := (Nat.mul_div_cancel' h_even).symm
  refine ⟨⟨?_, rfl⟩, fun _ ↦ rfl, hz, ?_⟩
  · simp [emptyRowPair, rankTwist]
  · change 2 ≤ card n / 2
    omega

lemma CriticalPair.HasEmptyRow.hasLiftRank {p : D.CriticalPair} {n : Type} [Fintype n]
    (h_flat : p.HasEmptyRow n) :
    p.HasLiftRank n :=
  h_flat.2

/-- Let `p = (ν, z)` be a main pair for `j` (`IsMainPair`: `m < z ≤ r`, tame part `D.chiMLocal ^ j`,
and `w_j + r - t ≤ c ≤ w_j` at every infinite place, for the weight `-c` of `ν` and
`w_j = D.liftWeight j`). At every infinite place `τ`, the row length `c τ - z` lies between the
weight `κ(τ) = D.weight τ` and `κ(τ) + x ^ 42`, where `x = D.x` is the length of the prime sum. -/
lemma CriticalPair.IsMainPair.negWeight_sub_z_mem_Icc {p : D.CriticalPair} {j : ℕ}
    (hp : p.IsMainPair j) (τ : D.Φ) :
    ((p.negWeight τ - p.z : ℕ) : ℝ) ∈ Set.Icc (D.weight τ : ℝ) (D.weight τ + D.x ^ 42) := by
  -- As `z ≤ r`, the degree lies in `[w_j - t, w_j]`; and `κ + t ≤ w_j ≤ κ + x ^ 42`.
  have hz_le : p.z ≤ D.r := hp.z_mem.2
  have hc_le : p.negWeight τ ≤ D.liftWeight j τ := hp.negWeight_le τ
  have hc_ge : D.liftWeight j τ + D.r ≤ p.negWeight τ + D.t := hp.le_negWeight τ
  have h_gap : D.weight τ + D.t ≤ D.liftWeight j τ := by
    rw [D.liftWeight_eq j τ]
    linarith [D.k_add_t_add_one_le_halfGap, Nat.zero_le (j * D.gap), Nat.zero_le D.k]
  exact ⟨Nat.cast_le.2 (by omega),
    (Nat.cast_le.2 (by omega : p.negWeight τ - p.z ≤ D.liftWeight j τ)).trans
      (D.liftWeight_le_weight_add (by linarith [hp.j_mem.2]) τ)⟩

/-- Let `p = (ν, z)` be a main pair for `j`, with `m = D.m` the number of lifts, `r = D.r` the rank
of the target and `t = 5 r`. Take the squared norm `‖φ‖²` of the normalized, untwisted lift of `ν`
to `U(2 z)` as a constant family, indexed by the primes `l` with an isomorphism `ℂ ≃ ℚ̄_l`. Then it has
height (`New.HeightLe`) at most `denominatorBudget - ∑ τ, jetSize (κ τ)`. Here
`denominatorBudget = f a log³ b / (m k)`, with `f` the number of infinite places `τ`, `b = D.b` the
weight scale, `a = x b` for the length `x` of the prime sum and `k = r + 1 - m`; further
`κ τ = D.weight τ`, and `jetSize i = log i! + i log (M / Ω)` is the size of a derivative of order
`i`, with `M = D.M` and `Ω = P.bigOmega D.towerExp`. -/
lemma heightLe_norm_normalizedPairLift_sq {j : ℕ} {p : D.CriticalPair} (hp : p.IsMainPair j) :
    HeightLe (D.denominatorBudget - ∑ τ : D.Φ, D.jetSize (D.weight τ)) fun _ : PrimePadicIso ↦
      ‖normalizedPairLift hp.hasLiftRank TameChar.one‖ ^ 2 := by
  -- Compare with the critical pair with an empty row `q = (υ ^ (-z), z)` of the same rank. The
  -- multiplier is `q.integralAlgebraicPart / ‖φ‖²`: its product with `‖φ‖²` is
  -- `q.integralAlgebraicPart`, integral at every prime, and in its conjugates the unknown constant
  -- of `exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize` cancels.
  obtain ⟨h_card : card (RankOneIndex p.z) = 2 * p.z, hz_two : 2 ≤ p.z⟩ := hp.hasLiftRank
  have h_card_le : card (RankOneIndex p.z) ≤ D.t := by
    have hz_le : p.z ≤ D.r := hp.z_mem.2
    rw [h_card, Data.t]
    lia
  let q := D.emptyRowPair (RankOneIndex p.z) (by lia) h_card_le 1
  have h_flat : q.HasEmptyRow (RankOneIndex p.z) :=
    (D.emptyRowPair_spec _ _ h_card_le ⟨p.z, h_card⟩ 1).2
  let normSqP : ℂ := ‖normalizedPairLift hp.hasLiftRank .one‖ ^ 2
  let normSqQ : ℂ := ‖normalizedPairLift h_flat.2 .one‖ ^ 2
  let mult : ℂ := q.integralAlgebraicPart h_flat.2 .one / normSqP
  have h_conj (σ : Gal(ℂ/P.K)) : log ‖σ mult‖ ≤ D.denominatorBudget - ∑ τ,
    D.jetSize (D.weight τ) := by
    obtain ⟨c, hc⟩ := exists_log_norm_map_norm_sq_normalizedPairLift_eq_add_sum_jetSize D
      (RankOneIndex p.z) σ
    let r₀ := pairLiftLogError ((lValueData h_flat.2 TameChar.one).conj σ) q.z
    let r := pairLiftLogError ((lValueData hp.hasLiftRank TameChar.one).conj σ) p.z
    obtain ⟨-, hr₀_le : q.HasEmptyRow (RankOneIndex p.z) → r₀ ≤ 4 * D.f,
      h_log_q : log ‖σ normSqQ‖ = c + r₀ + ∑ τ, D.jetSize (q.negWeight τ - q.z)⟩ := hc q h_flat.2
    obtain ⟨hr_ge : -(4 * D.f) ≤ r, -,
      h_log_p : log ‖σ normSqP‖ = c + r + ∑ τ, D.jetSize (p.negWeight τ - p.z)⟩ :=
        hc p hp.hasLiftRank
    have h_size_q : ∑ τ, D.jetSize (q.negWeight τ - q.z) = 0 := by simp [h_flat, jetSize]
    have h_weight (τ : D.Φ) : D.weight τ ≤ p.negWeight τ - p.z :=
      mod_cast (hp.negWeight_sub_z_mem_Icc τ).1
    have h_size_p : ∑ τ, D.jetSize (D.weight τ) ≤ ∑ τ, D.jetSize (p.negWeight τ - p.z) :=
      Finset.sum_le_sum fun τ _ ↦ by simpa using D.jetSize_le_add (e := 0) (h_weight τ)
    have h_log_mult : log ‖σ mult‖ = log (D.chosenGroupOrder * q.denomBound ^ 2) +
        log ‖σ normSqQ‖ - log ‖σ normSqP‖ := by
      simp [mult, normSqP, normSqQ, CriticalPair.integralAlgebraicPart, algPart_eq_norm_sq_div,
        toAutChar_one_and_toTwist_one_and_Q_one,
        denomBound, log_mul, log_div,
        NeZero.ne]
    have h_log_int : log (D.chosenGroupOrder * q.denomBound ^ 2) ≤ D.x ^ 33 :=
      (log_le_iff_le_exp (by simp [h_flat, denomBound, NeZero.pos])).2
        (chosenGroupOrder_mul_denomBound_sq_le h_flat)
    have h_budget : D.x ^ 33 + 8 * D.f ≤ D.denominatorBudget := D.le_of_hasLogBound
    linarith [hr₀_le h_flat]
  -- The multiplier takes the whole bound at infinity, and nothing is lost at the primes.
  refine .of_mul_le (H := mult) (α := D.denominatorBudget - ∑ τ, D.jetSize (D.weight τ)) (e := 0)
    (by simp [mult, normSqP]) (fun σ ↦ ?_) (fun ι ↦ ?_) (by simp)
  · -- `σ` has the same moduli as some `σ'` fixing `K`
    let σ' := P.normPreservingAut σ
    have hσ' := P.normPreservingAut_spec σ
    exact (hσ' mult).trans_le (le_exp_of_log_le (h_conj σ'))
  · -- `integralAlgebraicPart` at the trivial character is integral at every prime
    have h_prod : mult * normSqP = q.integralAlgebraicPart h_flat.2 .one :=
      div_mul_cancel₀ _ (by simp [normSqP])
    change ‖ι.2 (mult * normSqP)‖ ≤ exp 0
    simp [h_prod, norm_integralAlgebraicPart_one_le_one]

end New.Data

end
