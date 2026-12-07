module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ArchimedeanGeneratorNorm
public import AutomorphicTheory.ThetaLift.Kernels.JetLogSize
public import AutomorphicTheory.ThetaLift.PairLifts.ConjugatePairing
public import NumberTheory.ClassField.HeckeL.LogNormBound
public import NumberTheory.ClassField.HeckeL.NormOneEulerProductProperties

/-!
# Galois conjugates of the squared norm of a pair lift

## Main definitions and results

`ClassField.CriticalPair.log_norm_map_norm_sq_normalizedPairLiftAtLevel_sub_eq` gives
the difference of the logarithms of two conjugate squared norms at the same rank and
level. It consists of the differences of the partial Hecke L-values with the Weyl
dimensions and the logarithmic jet sizes.

## Notions from other files

`AutChar.L` gives the partial Hecke L-function. The conjugate self-pairing transports
the normalized lift to the lift of the conjugate character. `Parameters.jetLogSize`
accounts for the derivative scale.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ClassField

@[expose] public section

open ThetaLift

open Exchange

open Exchange

noncomputable section

section AlgebraicPartConjugates

open Real Fintype Parameters ThetaLift.LValueData NumberField Module

/-- The logarithmic error in the squared norm of the pair lift. It is the logarithm of the Weyl
dimension plus the logarithm of the absolute partial Hecke L-value at `k`. -/
noncomputable def pairLiftLogError {E n : Type} [Field E] [CMType E] [WeilData E]
    [Fintype n] [DecidableEq n] (Y : LValueData E n) (k : ℕ) : ℝ :=
  log (Fintype.card (WeylIndex n Y.descentPair.columnCount)) + log ‖Y.u1Char⁻¹.L Y.places k‖

private lemma inverseHeckeLValue_ne_zero_and_abs_log_norm_le {E n : Type}
    [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    (Y : LValueData E n) {k : ℕ} (hk : 2 ≤ k) :
    Y.u1Char⁻¹.L Y.places k ≠ 0 ∧
      |log ‖Y.u1Char⁻¹.L Y.places k‖| ≤ pairLiftEulerLogBound E k :=
  eulerProd_ne_zero_and_abs_log_norm_le Y.hasWeight.inv.isHeckeOfType.norm_heckeCoeff_le
    (σ := (k : ℝ)) (by exact_mod_cast hk) le_rfl

/-- The partial inverse-character Hecke value of the lift data is nonzero at `k ≥ 2`. -/
lemma ThetaLift.inverseHeckeLValue_pairLift_ne_zero {E n : Type}
    [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    (Y : LValueData E n) {k : ℕ} (hk : 2 ≤ k) :
    Y.u1Char⁻¹.L Y.places k ≠ 0 :=
  (inverseHeckeLValue_ne_zero_and_abs_log_norm_le Y hk).1

/-- The log of the Weyl dimension is nonnegative, so the negative Euler log bound
bounds the pair-lift log error from below. -/
lemma ThetaLift.neg_pairLiftEulerLogBound_le_pairLiftLogError {E n : Type}
    [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    (Y : LValueData E n) {k : ℕ} (hk : 2 ≤ k) :
    -pairLiftEulerLogBound E k ≤ pairLiftLogError Y k :=
  (abs_le.1 (inverseHeckeLValue_ne_zero_and_abs_log_norm_le Y hk).2).1.trans
    (le_add_of_nonneg_left (log_natCast_nonneg _))

/-- When the row lengths vanish, the Weyl dimension is one and the Euler log bound
bounds the pair-lift log error from above. -/
lemma ThetaLift.pairLiftLogError_le_pairLiftEulerLogBound_of_rowLength_eq_zero {E n : Type}
    [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
    (Y : LValueData E n) {k : ℕ} (hk : 2 ≤ k)
    (h_zero : ∀ τ : InfinitePlace E, Y.rowLength τ = 0) :
    pairLiftLogError Y k ≤ pairLiftEulerLogBound E k := by
  have h_card : card (WeylIndex n Y.descentPair.columnCount) = 1 := by
    refine le_antisymm (card_le_one_iff.2 fun _ _ ↦ ?_) (Nat.succ_le_of_lt (NeZero.pos _))
    exact linearIndependent_nablaBasis (R := ℂ).injective
      (by simp [Exchange.nablaBasis_eq_one, h_zero])
  simpa only [pairLiftLogError, h_card, Nat.cast_one, log_one, zero_add] using
    (abs_le.1 (inverseHeckeLValue_ne_zero_and_abs_log_norm_le Y hk).2).2

/-- The constant term in the logarithm of the squared norm of the pair lift. -/
noncomputable def ThetaLift.pairLiftLogConstant {E : Type} [Field E] [CMType E]
    (n : Type) [Fintype n] [DecidableEq n] (S : LevelPlaces E) : ℝ :=
  log ‖pairLiftVolumeFactor E n‖ + log (∏ i : S.ChosenIndex, ((S.chosenPlace i).q - 1) : ℕ)

/-- The squared norm of a pair lift of rank `2 * k` with `2 ≤ k` and no twist places is nonzero.
Its logarithm is the constant for the rank and level places, plus the Weyl and (L)-value error
and the sum of the logarithms of the row-length factorials. -/
private lemma ThetaLift.inner_pairLift_self_ne_zero_and_log_norm_eq_of_isEmpty_twistIndex {E : Type} [Field E] [CMType E] [WeilData E] (n : Type)
    [Fintype n] [DecidableEq n] (S : LevelPlaces E) (hS : IsEmpty S.TwistIndex)
    (Y : LValueData E n) (k : ℕ) (h_places : Y.toLevelPlaces = S)
    (h_card : card n = 2 * k) (hk : 2 ≤ k) :
    inner ℂ Y.pairLift Y.pairLift ≠ 0 ∧
      log ‖inner ℂ Y.pairLift Y.pairLift‖ =
        pairLiftLogConstant n S + pairLiftLogError Y k +
          ∑ τ : InfinitePlace E, log (Y.rowLength τ).factorial := by
  subst S
  let C := pairLiftVolumeFactor E n
  let unitsCard : ℕ := ∏ i : Y.ChosenIndex, ((Y.chosenPlace i).q - 1)
  let ℓ : ℂ := Y.u1Char⁻¹.L Y.places k
  let d : ℕ := card (WeylIndex n Y.descentPair.columnCount)
  have h_unitsCard_pos : 0 < unitsCard := by simp [unitsCard]
  have hd_pos : 0 < d := NeZero.pos _
  have hℓ_ne : ℓ ≠ 0 := inverseHeckeLValue_pairLift_ne_zero Y hk
  obtain ⟨hC_ne, h_inner⟩ : C ≠ 0 ∧ inner ℂ Y.pairLift Y.pairLift =
      C * unitsCard * hookNumber Y.descentPair.columnCount (rankAt fun _ ↦ n) * d * ℓ *
        (∏ i : Y.TwistIndex, (Y.twistPlace i).q : ℕ) ^ (card n - 1) :=
    Y.inner_pairLift_self_eq_L h_card.symm hk
  have h_norm : ‖inner ℂ Y.pairLift Y.pairLift‖ =
      ‖C‖ * unitsCard * (∏ τ : InfinitePlace E, (Y.rowLength τ).factorial : ℝ) * d * ‖ℓ‖ := by
    rw [h_inner, hookNumber_eq_prod_factorial, prod_empty fun i ↦ (Y.twistPlace i).q]
    simp
  refine ⟨norm_pos_iff.1 (by rw [h_norm]; positivity), ?_⟩
  change log _ = (log ‖C‖ + log unitsCard) + (log d + log ‖ℓ‖) + _
  rw [h_norm, ← log_prod (fun _ _ ↦ by positivity)]
  simp (disch := positivity) only [log_mul]
  ring

variable {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
  {allowed : Set (FinPlace (P.E s))} {pointUpper levelModulus : ℕ} {weightUpper : ℝ}

local notation "Pair" => ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper

/-- The additive term common to the logarithms for one embedding, rank and level. -/
private lemma exists_common_log_norm_term_atLevel
    (places : LevelPlaces (P.E s)) (h_no_twist : IsEmpty places.TwistIndex)
    (ϑ : ClassField.TameChar (P.E s) levelModulus) (generator : 𝓞 P.K) {M : ℕ} [NeZero M]
    (h_generator : generator * star generator = (M : 𝓞 P.K)) (σ : Gal(ℂ/K P)) :
    ∃ c : ℝ, ∀ (p : Pair) (H : p.HasLiftRank n)
      (h_unramified : ∀ w ∉ places.places, p.tamePart w * ϑ.tamePart w = 1),
      log ‖σ (‖CriticalPair.normalizedPairLiftAtLevel H ϑ places h_unramified generator‖ ^ 2)‖ =
        c + pairLiftLogError ((ClassField.CriticalPair.lValueData H ϑ places h_unramified).conj σ) p.z +
          ∑ τ : P.Φ s, P.jetLogSize s M (p.negWeight τ - p.z) := by
  obtain ⟨a, ha_pos : 0 < a, h_conj⟩ :=
    LValueData.exists_norm_map_inner_jetScaledPairLift_eq_mul n places h_no_twist σ
  let c := pairLiftLogConstant n places
  let vacuumFactor : ℝ := ‖σ (‖P.vacuumScale s ^ card n‖ ^ 2 : ℝ)‖
  have h_vacuumFactor_pos : 0 < vacuumFactor := by simp [vacuumFactor]
  refine ⟨log vacuumFactor + log a + c, fun p H h_unramified ↦ ?_⟩
  let X := ClassField.CriticalPair.lValueData H ϑ places h_unramified
  let Y := X.conj σ
  have h_deg (τ : P.Φ s) : Y.rowLength (placePerm s σ τ) = p.negWeight τ - p.z := by
    simp [Y, X, LValueData.conj]
  let N : ℝ := ‖inner ℂ Y.pairLift Y.pairLift‖
  have h_inner : ‖σ (inner ℂ X.jetScaledPairLift X.jetScaledPairLift)‖ =
      (√(P.bigOmega s))⁻¹ ^ (2 * p.rowLengthSum) * a * N :=
    h_conj X rfl ⟨p.z, by simpa only [two_mul] using H.1⟩
  let r := pairLiftLogError Y p.z
  obtain ⟨h_ne, h_log : log N = c + r + ∑ τ : P.Φ s, log (Y.rowLength τ).factorial⟩ :=
    inner_pairLift_self_ne_zero_and_log_norm_eq_of_isEmpty_twistIndex
      n places h_no_twist Y p.z rfl H.1 H.2
  have hN_pos : 0 < N := norm_pos_iff.2 h_ne
  have h_norm_pi : ‖star (generator : ℂ)‖ ^ 2 = (M : ℝ) :=
    norm_embedding_sq_of_mul_star_eq_natCast (ComplexEmbedding.conjugate P.K.val.toRingHom)
      (a := (generator : P.K)) (by simpa using congrArg (algebraMap (𝓞 P.K) P.K) h_generator)
  have h_norm :
      ‖σ (‖CriticalPair.normalizedPairLiftAtLevel H ϑ places h_unramified generator‖ ^ 2)‖ =
        vacuumFactor * M ^ p.rowLengthSum *
          ((√(P.bigOmega s))⁻¹ ^ (2 * p.rowLengthSum) * a * N) := by
    rw [ClassField.CriticalPair.norm_normalizedPairLiftAtLevel_sq_eq_mul_inner
      H ϑ places h_unramified _ h_norm_pi, map_mul, norm_mul, h_inner]
    simp [vacuumFactor, N]
  have h_fact : ∑ τ : P.Φ s, log (Y.rowLength τ).factorial = ∑ τ : P.Φ s,
    log (p.negWeight τ - p.z).factorial := by
    simp only [← h_deg, Equiv.sum_comp (placePerm s σ) fun τ ↦ log (Y.rowLength τ).factorial]
  have hΩ_pos : 0 < P.bigOmega s := bigOmega_pos
  have hM_pos : 0 < M := NeZero.pos _
  have h_jet : ∑ τ : P.Φ s, P.jetLogSize s M (p.negWeight τ - p.z) = ∑ τ : P.Φ s,
    log (p.negWeight τ - p.z).factorial +
      p.rowLengthSum * (log M - log (P.bigOmega s)) := by
    simp [jetLogSize, Finset.sum_add_distrib, Finset.sum_mul, log_div, hΩ_pos.ne', hM_pos.ne']
  rw [h_norm, h_jet]
  simp (disch := positivity) only [log_mul, log_pow, log_inv, log_sqrt, h_log, h_fact]
  push_cast
  ring

/-- In the logarithmic difference of normalized lifts of the same rank and level, the common
rank- and level-dependent term cancels. -/
protected lemma ClassField.CriticalPair.log_norm_map_norm_sq_normalizedPairLiftAtLevel_sub_eq
    (places : LevelPlaces (P.E s)) (h_no_twist : IsEmpty places.TwistIndex)
    (ϑ : ClassField.TameChar (P.E s) levelModulus) (generator : 𝓞 P.K) {M : ℕ} [NeZero M]
    (h_generator : generator * star generator = (M : 𝓞 P.K)) (σ : Gal(ℂ/K P)) (p q : Pair)
    (hp : p.HasLiftRank n) (hq : q.HasLiftRank n)
    (h_p : ∀ w ∉ places.places, p.tamePart w * ϑ.tamePart w = 1)
    (h_q : ∀ w ∉ places.places, q.tamePart w * ϑ.tamePart w = 1) :
    log ‖σ (‖CriticalPair.normalizedPairLiftAtLevel hp ϑ places h_p generator‖ ^ 2)‖ -
        log ‖σ (‖CriticalPair.normalizedPairLiftAtLevel hq ϑ places h_q generator‖ ^ 2)‖ =
      (pairLiftLogError ((ClassField.CriticalPair.lValueData hp ϑ places h_p).conj σ) p.z -
        pairLiftLogError ((ClassField.CriticalPair.lValueData hq ϑ places h_q).conj σ) q.z) +
      ((∑ τ : P.Φ s, P.jetLogSize s M (p.negWeight τ - p.z)) -
        ∑ τ : P.Φ s, P.jetLogSize s M (q.negWeight τ - q.z)) := by
  obtain ⟨c, h⟩ :=
    exists_common_log_norm_term_atLevel places h_no_twist ϑ generator h_generator σ (n := n)
  rw [h p hp h_p, h q hq h_q]
  ring

end AlgebraicPartConjugates

end
