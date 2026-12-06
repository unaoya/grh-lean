module

public import KeyTheorems.GoodTwists.LiftRepresentations.CrystallineDefect
public import KeyTheorems.GoodTwists.LocalLoss.DefectBounds
public import KeyTheorems.GoodTwists.RegularFamily.HighWeightPlaces
public import Representations.SchurModule.YoungDiagram.General.TowerWeights

/-! # Crystalline local estimates at the admissible weights -/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open FiniteGL

open Selmer Period Lift CoeffRing Module Nat NeZero NumberField Finset

namespace GoodTwists.Selmer

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer
open PadicHodge.Selmer

/-- The jump windows have common shift `i * (2 * halfGap) + halfGap - 2 * length`
at lift index `i` and the two given base weights at the infinite places. -/
def LiftJumpWindows.ofLiftWeights {E : Type} [Field E]
    (highPlaces : Finset (InfinitePlace E)) (otherBase highBase halfGap length : ℕ) :
    LiftJumpWindows E :=
  ⟨highPlaces, otherBase, highBase, fun i ↦ i * (2 * halfGap) + halfGap - 2 * length⟩

/-- At lift index `i`, `start i σ + 2 * length = liftWeightAt base halfGap i`,
and `halfGap / 2 + length < liftWeightAt base halfGap i`. -/
lemma LiftJumpWindows.start_ofLiftWeights_spec {E : Type} [Field E]
    (highPlaces : Finset (InfinitePlace E)) (otherBase highBase : ℕ)
    {halfGap length : ℕ} (h_pos : 0 < length) (h_gap : 3 * length ≤ halfGap) (i : ℕ) (σ : E →+* ℂ) :
    let base := ite (InfinitePlace.mk σ ∈ highPlaces)
      (h := Classical.dec (InfinitePlace.mk σ ∈ highPlaces)) highBase otherBase
    let weight := SchurModule.liftWeightAt base halfGap i
    (ofLiftWeights highPlaces otherBase highBase halfGap length).start i σ + 2 * length = weight ∧
      halfGap / 2 + length < weight := by
  have h_shift : 2 * length ≤ i * (2 * halfGap) + halfGap := by omega
  constructor
  · have h_step : i * (2 * halfGap) + halfGap = (2 * i + 1) * halfGap := by ring
    simp only [LiftJumpWindows.start, ofLiftWeights, SchurModule.liftWeightAt,
      SchurModule.shiftedWeightAt, Nat.add_assoc, h_step]
    split_ifs <;> simp_all
  · simp only [SchurModule.liftWeightAt, SchurModule.shiftedWeightAt, Nat.add_mul, one_mul]
    omega

/-- The weight at each allowed lift index equals the window start plus twice the
lift length, and is above the lower threshold for the window estimate. -/
structure LiftJumpWindows.HasWeightEndpoints {E : Type} [Field E]
    (windows : LiftJumpWindows E) (ranks : LiftRankBounds) (weights : LiftWeightSchedule E) : Prop where
  weight_eq_start_add : ∀ i ≤ ranks.m, ∀ σ : E →+* ℂ,
    weights.weight i (InfinitePlace.mk σ) = windows.start i σ + 2 * ranks.t
  halfGap_add_lt_weight : ∀ i ≤ ranks.m, ∀ σ : E →+* ℂ,
    weights.halfGap / 2 + ranks.t < weights.weight i (InfinitePlace.mk σ)

/-- A schedule obtained by shifting either base by the lift weight has the
prescribed window endpoints. -/
lemma LiftJumpWindows.hasWeightEndpoints_ofLiftWeights {E : Type} [Field E]
    (highPlaces : Finset (InfinitePlace E)) (otherBase highBase : ℕ)
    {ranks : LiftRankBounds} {weights : LiftWeightSchedule E}
    (h_pos : 0 < ranks.t) (h_gap : 3 * ranks.t ≤ weights.halfGap)
    (h_weight : ∀ i ≤ ranks.m, ∀ σ : E →+* ℂ,
      weights.weight i (InfinitePlace.mk σ) =
        SchurModule.liftWeightAt
          (ite (InfinitePlace.mk σ ∈ highPlaces)
            (h := Classical.dec (InfinitePlace.mk σ ∈ highPlaces)) highBase otherBase)
          weights.halfGap i) :
    (ofLiftWeights highPlaces otherBase highBase weights.halfGap ranks.t).HasWeightEndpoints
      ranks weights := by
  constructor
  · intro i hi σ
    rw [h_weight i hi σ]
    exact (start_ofLiftWeights_spec highPlaces otherBase highBase h_pos h_gap i σ).1.symm
  · intro i hi σ
    rw [h_weight i hi σ]
    exact (start_ofLiftWeights_spec highPlaces otherBase highBase h_pos h_gap i σ).2

/-- A jump window starts no later than the larger base weight plus the shift at the largest
allowed index before subtracting the offset. -/
lemma LiftJumpWindows.start_ofLiftWeights_le_max_add {E : Type} [Field E]
    (highPlaces : Finset (InfinitePlace E)) {otherBase highBase halfGap length m i : ℕ}
    (hi : i ≤ m) (σ : E →+* ℂ) :
    (ofLiftWeights highPlaces otherBase highBase halfGap length).start i σ ≤
      max otherBase highBase + (m * (2 * halfGap) + halfGap) := by
  dsimp only [LiftJumpWindows.start, ofLiftWeights]
  grw [Nat.sub_le, hi]
  split_ifs
  · exact Nat.add_le_add_right (le_max_right _ _) _
  · exact Nat.add_le_add_right (le_max_left _ _) _

/-- A bound on each base weight plus the shift at the largest allowed index and
the extra loss bounds every window start with that loss. -/
lemma LiftJumpWindows.start_ofLiftWeights_add_lt {E : Type} [Field E]
    (highPlaces : Finset (InfinitePlace E)) {otherBase highBase halfGap length m i extra limit : ℕ}
    (hi : i ≤ m) (σ : E →+* ℂ)
    (h_other : otherBase + (m * (2 * halfGap) + halfGap) + extra < limit)
    (h_high : highBase + (m * (2 * halfGap) + halfGap) + extra < limit) :
    (ofLiftWeights highPlaces otherBase highBase halfGap length).start i σ + extra < limit := by
  refine (Nat.add_le_add_right (start_ofLiftWeights_le_max_add highPlaces hi σ) extra).trans_lt ?_
  rw [← max_add_add_right, ← max_add_add_right]
  exact max_lt_iff.mpr ⟨h_other, h_high⟩

/-- The Kummer letters read membership in the specified sparse set and the signs
of the embeddings above it. Formerly `New.Selmer.eventually_exists_lettersReadThick_of_admissibleData`. -/
lemma eventually_exists_lettersReadThick_of_cyclotomicPlaces {P : Parameters} {stage p : ℕ}
    [hp : ThePrime p] [PadicIso p] {Γ : Type} [Group Γ] [𝒥 : OverGp Γ p] [TopologicalSpace Γ]
    {e : P.E stage →+* PadicAlgCl p} (h_group : IsCompletionGroup e 𝒥.toGp)
    {places : Finset (P.Φ stage)} {cutoff halfGap : ℕ}
    (h_sparse : P.IsSparse stage cutoff places)
    (h_class : ∀ τ ∈ places, P.placeClass (P.q₀.dvd_mul_right (towerDeg stage)) τ = -1)
    (h_degree : Nat.card (P.E stage →+* ℂ) ≤ halfGap)
    (h_cutoff : P.q₀ * P.d ≤ cutoff) (h_gap : halfGap ^ 3 ≤ (2 ^ stage) ^ 12) :
    ∀ᶠ O : CoeffRing p in Filter.atTop,
      ∃ (k : KummerChart ⟨Γ⟩) (ζ : k.LetterRoot (Γ := ⟨Γ⟩) O) (T : ℂ_[p] → Prop) (s : ℂ_[p] → ℤˣ),
        LettersReadThick k (fun g : Gp p ↦ coefficientEmbedding O g ζ)
          (fun g : Gp p ↦ InfinitePlace.mk (complexEmbeddingOf e g) ∈ places)
          (fun g : Gp p ↦ cmSign (complexEmbeddingOf e g)) cutoff halfGap T s := by
  refine eventually_exists_lettersReadThick h_group (conductor := P.q₁ stage * P.d)
    P.isPrimitiveRoot_zeta h_degree ?_ ?_ ?_ (fun h {g g'} hg hg' ↦ cmSign_eq_of_mem_bPlaces h_class hg hg' h) ?_
  · intro h_cond g hg
    exact (h_group.2 g).mpr
      (fixes_emb_of_fixes_rootsOfUnity (apply_eq_self_of_mem_inertiaGroup h_cond hg))
  · intro h_cond
    exact (le_of_dvd one_le (hp.out.dvd_of_dvd_pow (h_cond.trans P.q₁_mul_d_dvd_q₂))).trans h_cutoff
  · intro h_cond
    by_contra h_seven
    have h_small : p ≤ 6 := by omega
    apply h_cond
    have h_dvd : p ∣ P.q₀ :=
      (hp.out.dvd_primorial_iff.mpr h_small).trans ((by decide : primorial 6 ∣ 1680).trans P.dvd_q₀)
    exact (h_dvd.mul_right _).mul_right _
  · intro hℓ a b ha hb g₀ g₁ g₂ h_mem₀ h_mem₂ h_act₀ h_act₁
    have h_log : p.log (halfGap ^ 3) ≤ stage * 12 := by
      simpa [← pow_mul 2] using log_mono .refl hp.out.one_lt h_gap
    obtain ⟨hb_pos, hb_lt, h_short⟩ : 0 < b ∧ b < a + b ∧ a + b ≤ 27 * stage := by
      rw [mem_Icc] at ha hb
      omega
    exact notMem_bPlaces_of_short_arc h_sparse h_mem₀ h_mem₂ h_act₀ h_act₁ hℓ hb_pos hb_lt
      (h_short.trans_lt (mul_lt_l₀ stage))

/-- If `p ≡ 1` modulo the conductor, the completion group of any embedding of the
tower field is all of `Gp p`. Formerly `New.Selmer.mem_range_of_modEq_one`. -/
lemma mem_range_of_modEq_one {P : Parameters} {stage p : ℕ} [ThePrime p]
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] {e : P.E stage →+* PadicAlgCl p} {j : Γ →* Gp p}
    (hj : IsCompletionGroup e j) (hℓ : p ≡ 1 [MOD P.q₁ stage * P.d]) (g : Gp p) :
    g ∈ j.range := by
  refine (hj.2 g).2 (fixes_emb_of_fixes_rootsOfUnity fun z hz ↦ ?_)
  obtain ⟨a, ha⟩ : ∃ a : ℕ, g z = z ^ p ^ a :=
    exists_apply_eq_pow (P.not_dvd_q₁_mul_d_of_modEq_one hℓ) hz g
  simp [ha, pow_eq_pow_of_modEq (hℓ.pow a) hz]

/-- At a prime dividing the level, its tame loss pays for the doubled cup-product
exponent after division by any positive `x ≤ length`.
Formerly `New.Selmer.two_mul_tame_exponent_le_defectBound`. -/
lemma two_mul_tame_exponent_le_tameCrystallineDefectBound
    {p level rank length steps sourceRank halfGap size x : ℕ} [Fact p.Prime]
    (h_level_ne : level ≠ 0) (h_level : p ∣ level) (hx_pos : 0 < x) (hx_le : x ≤ length) :
    2 * (PadicHodge.Lift.tameCupExponent rank ((rank + length) * rank)
      (halfGap ^ 2 + 1) (4 * length) : NNReal) ≤
      tameCrystallineDefectBound p level (tameDefectValuationCoefficient rank length halfGap)
        steps sourceRank halfGap size / x := by
  have h_val : 1 ≤ padicValNat p level :=
    one_le_padicValNat_of_dvd h_level_ne h_level
  rw [le_div_iff₀ (Nat.cast_pos.2 hx_pos)]
  calc
    _ ≤ (tameDefectValuationCoefficient rank length halfGap : NNReal) := by
      simp only [tameDefectValuationCoefficient, Nat.cast_mul, Nat.cast_ofNat]
      rw [mul_comm (length : NNReal)]
      gcongr
    _ ≤ (tameDefectValuationCoefficient rank length halfGap : NNReal) * padicValNat p level := by
      exact le_mul_of_one_le_right' (Nat.one_le_cast.2 h_val)
    _ ≤ _ := le_add_of_nonneg_right (by positivity)

/-- The crystalline term pays for the two contributions involving the local loss
from the Kummer and Sen terms. Formerly `New.Selmer.crystalline_bound_le_defectBound`. -/
lemma crystalline_bound_le_tameCrystallineDefectBound
    {p level tameCoefficient length steps sourceRank halfGap size : ℕ}
    (h_sourceRank : 0 < sourceRank) (ρ : ℕ) {x : ℕ} (hx_pos : 0 < x) (hx_le : x ≤ length) :
    ((10 ^ 5 * (ρ * (2 * crystallineLoss halfGap size p / (sourceRank * length) * steps) +
      ρ * steps / (sourceRank * x) * crystallineLoss halfGap size p) : ℕ) : NNReal) ≤
      ρ * (tameCrystallineDefectBound p level tameCoefficient steps sourceRank halfGap size / x) := by
  set v : ℕ := crystallineLoss halfGap size p with hv
  have h_div : ((2 * v / (sourceRank * length) : ℕ) : NNReal) ≤ 2 * v / (sourceRank * x) := by
    grw [cast_div_le, ← hx_le]
    simp
  have h_low : ((ρ * steps / (sourceRank * x) : ℕ) : NNReal) ≤ ρ * steps / (sourceRank * x) :=
    cast_div_le.trans_eq (by simp)
  calc _ ≤ (10 ^ 5 * (ρ * (2 * v / (sourceRank * x) * steps) + ρ * steps / (sourceRank * x) * v) : NNReal) := by
         push_cast
         gcongr
         norm_num
    _ = 3 * 10 ^ 5 * ρ * steps * v / (sourceRank * x) := by
      field_simp
      ring
    _ = ρ * ((3 * 10 ^ 5 * (steps / sourceRank) * v) / x) := by
      field_simp
    _ ≤ _ := by
      rw [tameCrystallineDefectBound, ← hv]
      gcongr
      exact le_add_of_nonneg_left (by positivity)

/-- The maximum lift index controls the shift for every lift window.
Formerly `New.Selmer.crystallineSizes_data`. -/
lemma crystallineSizes_of_shift_bound {Q m h G b gap t i : ℕ} (hi : i ≤ m)
    (h_pos : 0 < Q) (h_sq : 99 * (Q * Q + (4 * t + 1) * Q + Q + 4 * t + m) ≤ h)
    (h_cube : 99 * h ^ 3 ≤ G) (h_mul : 99 * (G * h ^ 3 + G) ≤ b)
    (h_log : 2 * Real.log (4 * b : ℝ) < m) (h_shift : m * gap + h < h ^ 2 + 1)
    (h_low : 99 * ((h ^ 2 + 1 + 4 * t) * Q + (h ^ 2 + 1) + h) ≤ h ^ 3) :
    CrystallineSizes Q m h G b (i * gap + h - 2 * t) (h ^ 2 + 1) (4 * t) := by
  have h_i : i * gap + h - 2 * t < h ^ 2 + 1 := by
    grw [sub_le, hi]
    exact h_shift
  exact ⟨h_pos, h_sq, h_cube, h_mul, h_log, h_i, h_low⟩

/-- For the prescribed ranks and jump windows over a cyclotomic tower, bound the
defect at `p` by the sum of the tame and crystalline losses.
Formerly `New.Selmer.summand_defect_le_at_place`. -/
lemma summand_defect_le_at_place {P : Parameters} {stage p : ℕ} {Γ : Type}
    [ThePrime p] [PadicIso p] [Group Γ] [𝒥 : OverGp Γ p] [TopologicalSpace Γ]
    {e : P.E stage →+* PadicAlgCl p} {r t : ℕ} {J : (P.E stage →+* ℂ) → Multiset ℤ}
    {ranks : LiftRankBounds} {weights : LiftWeightSchedule (P.E stage)}
    (h_weights : IsMainSummandWeights ranks.r ranks.t ranks.m ranks.k weights.halfGap weights.weight r t J)
    (h_group : IsCompletionGroup e 𝒥.toGp) (windows : LiftJumpWindows (P.E stage))
    (h_weight : ∀ i ≤ ranks.m, ∀ σ : P.E stage →+* ℂ,
      weights.weight i (InfinitePlace.mk σ) = windows.start i σ + 2 * ranks.t)
    (h_far : ∀ i ≤ ranks.m, ∀ σ : P.E stage →+* ℂ,
      weights.halfGap / 2 + ranks.t < weights.weight i (InfinitePlace.mk σ))
    (h_pos : 0 < ranks.t) (hk : 0 < ranks.k) (h_small : 3 * ranks.t ≤ weights.halfGap)
    (h_sq : 2 ≤ weights.halfGap ^ 2)
    (h_low : 2 * ranks.m * (2 * weights.halfGap) ≤ weights.halfGap ^ 2)
    (h_sizes : ∀ i ≤ ranks.m, CrystallineSizes (ranks.k * ranks.t) ranks.m weights.halfGap
      windows.otherBase windows.highBase (windows.shift i) (weights.halfGap ^ 2 + 1) (4 * ranks.t))
    (h_sparse : P.IsSparse stage (ranks.k * ranks.t) windows.highPlaces)
    (h_class : ∀ τ ∈ windows.highPlaces, P.placeClass (P.q₀.dvd_mul_right (towerDeg stage)) τ = -1)
    (h_degree : Nat.card (P.E stage →+* ℂ) ≤ weights.halfGap)
    (h_cutoff : P.q₀ * P.d ≤ ranks.k * ranks.t)
    (h_gap : weights.halfGap ^ 3 ≤ (2 ^ stage) ^ 12)
    {level : ℕ} {levelPrime : Fin 2 → ℕ}
    (h_level_ne : level ≠ 0) (h_level : ∀ n, levelPrime n ∣ level)
    (h_split : ∀ n, levelPrime n ≡ 1 [MOD P.q₁ stage * P.d])
    (h_large : ∀ n, ∀ i ≤ ranks.m, ∀ σ : P.E stage →+* ℂ,
      windows.start i σ + 6 * (4 * ranks.t + (weights.halfGap ^ 2 + 1)) +
        ranks.r ^ 2 * ((ranks.r + ranks.t) * ranks.r + 1) ^ 2 + 2 < levelPrime n) :
    ∀ᶠ O : CoeffRing p in Filter.atTop,
      ∀ {L : Option (Fin t) → GalLattice O Γ} {F : Filter Γ} {K : Γ → Polynomial O → Prop}
        {U : (O →ₐ[ℤ_[p]] ℂ_[p]) → Finset ℤ},
        IsSummandClass levelPrime ranks.r ranks.t r (fun g ↦ J (complexEmbeddingOf e g)) L F K U →
        ∀ c : Option (Fin t), InClass F K U (L c) →
          O.normLength (dualDefect (InClass F K U) (L c).tateDual) ≤
            𝒥.toGp.range.index * ↑(finrank O (L c) *
              (tameCrystallineDefectBound p level
                (tameDefectValuationCoefficient ranks.r ranks.t weights.halfGap)
                ranks.m ranks.k weights.halfGap windows.highBase /
                  (if c = none then 1 else ranks.t : ℕ))) := by
  refine normLength_dualDefect_le_of_isSummandClass h_group h_weights windows h_weight h_far
    h_pos hk h_small h_sq h_low h_sizes
    (eventually_exists_lettersReadThick_of_cyclotomicPlaces h_group h_sparse h_class h_degree h_cutoff h_gap)
    (fun n hn g ↦ mem_range_of_modEq_one h_group (hn.symm ▸ h_split n) g)
    (fun n _ ↦ h_large n) ?_ (crystalline_bound_le_tameCrystallineDefectBound hk)
  intro n hn x hx_pos hx_le
  exact two_mul_tame_exponent_le_tameCrystallineDefectBound h_level_ne (hn.symm ▸ h_level n) hx_pos hx_le

end GoodTwists.Selmer
