module

public import New.LowerBound.RegularFamily.Statement
public import New.ThetaLift.PairLifts.AlgebraicPart
public import New.ThetaLift.PairLifts.AlgebraicPartIntegrality
public import New.ThetaLift.PairLifts.AlgebraicPartJetBounds
public import NumberTheory.ProductFormula.PrimePadicIso

/-!
# Norm multiplier of a normalized pair lift

An explicit multiplier with separate archimedean and p-adic bounds.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ProductFormula

noncomputable section

/-!
## Critical pairs with an empty row and the squared norm of the lift

* `New.Data.emptyRowPair_spec`: critical pairs with an empty row over a given character of weight
  zero.
* `New.Data.untwistedNormMultiplier`: an explicit multiplier for the norm of the untwisted main lift.
* `New.Data.CriticalPair.IsMainPair.negWeight_sub_z_mem_Icc`: the range of the jet degrees of a main
  pair.
-/

namespace New.Data

variable {P : Parameters} {D : Data P}

open Fintype Real WeilData CriticalPair AutChar

/-- For `z = card n / 2`, the pair has `negWeight τ = z` at every infinite place and
character `χ.val.1 * (upsilonU1 ^ z)⁻¹`. Its tame part is `χ.val.2`. -/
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

/-- If `card n = 2 * z`, then `rankTwist p.character n = χ.val.1`.
The tame part is `χ.val.2` and the row is empty because `p.negWeight τ - p.z = 0`
at every infinite place. -/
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

/-- A main pair has rank at least four, as required by the empty-row pair. -/
lemma four_le_card_mainPairRank {j : ℕ} {p : D.CriticalPair} (hp : p.IsMainPair j) :
    4 ≤ card (RankOneIndex p.z) := by
  obtain ⟨h_card, h_two⟩ := hp.hasLiftRank
  omega

/-- The rank of the main pair lies within the range of the empty-row construction. -/
lemma card_mainPairRank_le_t {j : ℕ} {p : D.CriticalPair} (hp : p.IsMainPair j) :
    card (RankOneIndex p.z) ≤ D.t := by
  have hz_le := hp.z_mem.2
  rw [hp.hasLiftRank.1, Data.t]
  omega

/-- The empty-row pair of trivial twist data at the rank of a supplied main pair. -/
noncomputable def mainPairEmptyRow {j : ℕ} {p : D.CriticalPair} (hp : p.IsMainPair j) : D.CriticalPair :=
  D.emptyRowPair (RankOneIndex p.z) (four_le_card_mainPairRank hp) (card_mainPairRank_le_t hp) 1

/-- The comparison pair has the same rank as the main pair and has an empty row. -/
lemma mainPairEmptyRow_hasEmptyRow {j : ℕ} {p : D.CriticalPair} (hp : p.IsMainPair j) :
    (mainPairEmptyRow hp).HasEmptyRow (RankOneIndex p.z) :=
  (D.emptyRowPair_spec _ _ (card_mainPairRank_le_t hp) ⟨p.z, hp.hasLiftRank.1⟩ 1).2

/-- Divide `q.integralAlgebraicPart hq.hasLiftRank 1` by the squared norm of the
untwisted main-pair lift `p.normalizedPairLift hp.hasLiftRank 1`. -/
noncomputable def untwistedNormMultiplier {j : ℕ} {p q : D.CriticalPair}
    (hp : p.IsMainPair j) (hq : q.HasEmptyRow (RankOneIndex p.z)) : ℂ :=
  q.integralAlgebraicPart hq.hasLiftRank .one /
    (‖p.normalizedPairLift hp.hasLiftRank .one‖ : ℂ) ^ 2

/-- The bound at infinity for the multiplier of the untwisted main lift. Taking the quotient
cancels the common rank-dependent factor in the squared norms. -/
lemma norm_map_untwistedNormMultiplier_le {j : ℕ} {p q : D.CriticalPair}
    (hp : p.IsMainPair j) (h_flat : q.HasEmptyRow (RankOneIndex p.z)) (σ : ℂ ≃+* ℂ) :
    ‖σ (untwistedNormMultiplier hp h_flat)‖ ≤
      exp (D.x ^ 33 + 8 * D.f - ∑ τ : D.Φ, D.jetSize (D.weight τ)) := by
  let normSqP : ℂ := ‖normalizedPairLift hp.hasLiftRank .one‖ ^ 2
  let normSqQ : ℂ := ‖normalizedPairLift h_flat.2 .one‖ ^ 2
  let mult := untwistedNormMultiplier hp h_flat
  have h_conj (σ : Gal(ℂ/P.K)) : log ‖σ mult‖ ≤ D.x ^ 33 + 8 * D.f - ∑ τ,
    D.jetSize (D.weight τ) := by
    let Y₀ := (lValueData h_flat.2 TameChar.one).conj σ
    let Y := (lValueData hp.hasLiftRank TameChar.one).conj σ
    let r₀ := pairLiftLogError Y₀ q.z
    let r := pairLiftLogError Y p.z
    have h_bound (k : ℕ) (hk : 2 ≤ k) : pairLiftEulerLogBound D.E k ≤ 4 * D.f := by
      have h_power : (2 : ℝ) ^ (2 - (k : ℝ)) ≤ 1 :=
        rpow_le_one_of_one_le_of_nonpos (by norm_num) (sub_nonpos.2 (by exact_mod_cast hk))
      calc
        pairLiftEulerLogBound D.E k ≤ 2 * (Module.finrank ℚ D.E : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left h_power (by positivity)
        _ = _ := by
          norm_num [finrank_eq_two_mul_card_infinitePlace, ← mul_assoc]
    have h_flat₀ (τ : D.Φ) : Y₀.rowLength τ = 0 := by
      obtain ⟨τ, rfl⟩ := (Parameters.placePerm D.towerExp σ).surjective τ
      have h_deg : Y₀.rowLength (Parameters.placePerm D.towerExp σ τ) = q.negWeight τ - q.z := by
        simp [Y₀, LValueData.conj]
      rw [h_deg, h_flat.1, Nat.sub_self]
    have hr₀_le : r₀ ≤ 4 * D.f :=
      ((pairLiftLogError_spec Y₀ h_flat.2.2).2.2 h_flat₀).trans (h_bound q.z h_flat.2.2)
    have hr_ge : -(4 * D.f) ≤ r :=
      (neg_le_neg (h_bound p.z hp.hasLiftRank.2)).trans (pairLiftLogError_spec Y hp.hasLiftRank.2).2.1
    have h_diff : log ‖σ normSqQ‖ - log ‖σ normSqP‖ =
        (r₀ - r) + ((∑ τ, D.jetSize (q.negWeight τ - q.z)) -
          ∑ τ, D.jetSize (p.negWeight τ - p.z)) :=
      CriticalPair.log_norm_map_norm_sq_normalizedPairLift_sub_eq D (RankOneIndex p.z) σ q p
        h_flat.2 hp.hasLiftRank
    have h_size_q : ∑ τ, D.jetSize (q.negWeight τ - q.z) = 0 := by simp [h_flat, jetSize]
    have h_weight (τ : D.Φ) : D.weight τ ≤ p.negWeight τ - p.z :=
      mod_cast (hp.negWeight_sub_z_mem_Icc τ).1
    have h_size_p : ∑ τ, D.jetSize (D.weight τ) ≤ ∑ τ, D.jetSize (p.negWeight τ - p.z) :=
      Finset.sum_le_sum fun τ _ ↦ by simpa using D.jetSize_le_add (e := 0) (h_weight τ)
    have h_log_mult : log ‖σ mult‖ = log (D.chosenGroupOrder * q.denomBound ^ 2) +
        log ‖σ normSqQ‖ - log ‖σ normSqP‖ := by
      simp [mult, untwistedNormMultiplier, normSqP, normSqQ, CriticalPair.integralAlgebraicPart, algPart_eq_norm_sq_div,
        toAutChar_one_and_toTwist_one_and_Q_one,
        denomBound, log_mul, log_div,
        NeZero.ne]
    rw [log_chosenGroupOrder_mul_denomBound_sq h_flat] at h_log_mult
    have h_log_int : log D.chosenGroupOrder + 8 * D.f * q.z * log D.M ≤ D.x ^ 33 :=
      D.le_of_hasLogBound
    linarith
  let σ' := P.normPreservingAut σ
  have hσ' := P.normPreservingAut_spec σ
  exact (hσ' mult).trans_le (le_exp_of_log_le (h_conj σ'))

/-- The multiplier times the squared norm of the untwisted main lift is integral at every prime. -/
lemma norm_padic_untwistedNormMultiplier_mul_norm_sq_le_one {j : ℕ} {p q : D.CriticalPair}
    (hp : p.IsMainPair j) (hq : q.HasEmptyRow (RankOneIndex p.z)) (ι : PrimePadicIso) :
    ‖ι.iso (untwistedNormMultiplier hp hq *
      (‖p.normalizedPairLift hp.hasLiftRank .one‖ : ℂ) ^ 2)‖ ≤ 1 := by
  rw [untwistedNormMultiplier, div_mul_cancel₀ _ (by simp)]
  exact norm_integralAlgebraicPart_one_le_one hq.hasLiftRank ι.iso


end New.Data

end
