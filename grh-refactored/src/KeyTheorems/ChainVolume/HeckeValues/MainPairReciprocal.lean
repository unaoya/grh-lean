module

public import AutomorphicTheory.ThetaLift.PairLifts.UntwistedPairNorm
public import AutomorphicTheory.ThetaLift.PairLifts.CharacterLiftNorm
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPart
public import AutomorphicTheory.ThetaLift.PairLifts.NormalizedTestFormReciprocal
public import AutomorphicTheory.ThetaLift.PairLifts.AlgebraicPartIntegrality
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import AutomorphicTheory.AutomorphicForm.Levels.ChosenLevel
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.CriticalPairRatios
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.PadicGeneratorNorm
public import NumberTheory.ProductFormula.PrimePadicIso
public import KeyTheorems.ChainVolume.HeckeValues.TestFormPairings

/-! # Norms and denominators of main-pair Hecke reciprocals -/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift ClassField

@[expose] public section

open ChainVolume

open Exchange

open Exchange

open ThetaLift.Rows

open ThetaLift.Rows

open Exchange

open ProductFormula

noncomputable section

open Matrix Fintype Real Finset IsUltrametricDist Rows ThetaLift.LValueData Submodule AutChar

namespace ThetaLift

/-- Multiplying the reciprocal by the ratio of the normalized squared norms
cancels the twist modulus and the twisted norm. -/
private lemma testFormReciprocal_mul_normSqRatio
    {V W : Type} [NormedAddCommGroup V] [NormedAddCommGroup W]
    {Q : ℕ} (hQ : Q ≠ 0) (A c : ℂ) {φ : V} {φ₀ : W} (hφ : φ ≠ 0) :
    ThetaLift.testFormReciprocal Q A c φ *
        (((‖φ‖ : ℂ) ^ 2 / (Q : ℂ)) / (‖φ₀‖ : ℂ) ^ 2) =
      algebraicPartDivNormSq A φ₀ * (c * star c) := by
  have h_norm : (‖φ‖ : ℂ) ≠ 0 := by simp [hφ]
  have h_modulus : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ
  simp only [ThetaLift.testFormReciprocal, algebraicPartDivNormSq, div_eq_mul_inv]
  calc
    _ = ((Q : ℂ) * (Q : ℂ)⁻¹) * ((‖φ‖ : ℂ) ^ 2 * ((‖φ‖ : ℂ) ^ 2)⁻¹) *
        ((A * (c * star c)) * ((‖φ₀‖ : ℂ) ^ 2)⁻¹) := by ac_rfl
    _ = _ := by
      simp only [mul_inv_cancel₀ h_modulus, mul_inv_cancel₀ (pow_ne_zero 2 h_norm), one_mul]
      ac_rfl

end ThetaLift

namespace ClassField.CriticalPair

/-- At trivial twist, the conjugate norm of the reciprocal is bounded by
`exp (log A + e_q + e_p - ∑ τ, jetSize (p.negWeight τ - p.z)) * B ^ 2`.
Here `e_q` and `e_p` are the Euler log bounds and `B` bounds the test coefficient. -/
lemma norm_map_untwistedTestFormReciprocalAtLevel_le
    {P : Parameters} {s : ℕ} {n : Type} [Fintype n] [DecidableEq n]
    {allowed : Set (FinPlace (P.E s))} {pointUpper levelModulus : ℕ} {weightUpper : ℝ}
    {p q : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper}
    (hp : p.HasLiftRank n) (hq : q.HasEmptyRow n)
    (places : LevelPlaces (P.E s)) (h_no_twist : IsEmpty places.TwistIndex)
    (h_allowed : allowed ⊆ Set.range places.chosenPlace) (generator : NumberField.RingOfIntegers P.K)
    {M order : ℕ} [NeZero M] [NeZero order]
    (h_generator : generator * star generator = (M : NumberField.RingOfIntegers P.K))
    (σ : ℂ ≃+* ℂ) {c : ℂ} {B : ℝ} (hc : ∀ σ' : ℂ ≃+* ℂ, ‖σ' c‖ ≤ B) :
    let χ : TameChar (P.E s) levelModulus := TameChar.one
    let h_twist : (χ.Q : Set (FinPlace (P.E s))) ⊆ Set.range places.twistPlace := by simp [χ]
    let h_p := p.mul_tamePart_eq_one_of_subset χ places h_allowed h_twist
    let h_q := q.mul_tamePart_eq_one_of_subset χ places h_allowed h_twist
    ‖σ (ThetaLift.testFormReciprocal 1
      (q.integralAlgebraicPartAtLevel hq.hasLiftRank χ places h_q
        generator M (Core.numInfPlaces (P.E s)) order) c
      (p.normalizedPairLiftAtLevel hp χ places h_p generator))‖ ≤
      exp (log order + 8 * Core.numInfPlaces (P.E s) * q.z * log M +
        pairLiftEulerLogBound (P.E s) q.z + pairLiftEulerLogBound (P.E s) p.z -
        (∑ τ : P.Φ s, P.jetLogSize s M (p.negWeight τ - p.z))) * B ^ 2 := by
  dsimp only
  have h_pair : ‖σ (c * star c)‖ ≤ B ^ 2 := by
    rw [pow_two, map_mul]
    exact norm_mul_le_of_le (hc σ) (hc (.trans starRingAut σ))
  rw [ThetaLift.testFormReciprocal_one, map_mul, norm_mul]
  exact mul_le_mul
    (ClassField.CriticalPair.norm_map_untwistedNormMultiplierAtLevel_le
      (levelModulus := levelModulus) hp hq places h_no_twist h_allowed generator h_generator σ)
    h_pair (norm_nonneg _) (exp_nonneg _)

/-- At trivial twist, the reciprocal is nonzero for a nonzero coefficient and a
nonzero level generator. The two normalized lifts are nonzero at the chosen level. -/
lemma untwistedTestFormReciprocalAtLevel_ne_zero
    {P : Parameters} {s : ℕ} {n I : Type} [Fintype n] [DecidableEq n] [Fintype I]
    {allowed : Set (FinPlace (P.E s))} {pointUpper levelModulus : ℕ} {weightUpper : ℝ}
    {p q : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper}
    (hp : p.HasLiftRank n) (hq : q.HasLiftRank n) (chosen : I → FinPlace (P.E s))
    (h_apart : ∀ ϑ : TameChar (P.E s) levelModulus,
      IsConjApart (Sum.elim chosen (Subtype.val : ↥ϑ.Q → FinPlace (P.E s))))
    (h_chosen : Set.range chosen = allowed) (generator : ℂ) (h_generator : generator ≠ 0)
    (M f order : ℕ) [NeZero M] [NeZero order] {c : ℂ} (hc : c ≠ 0) :
    let χ : TameChar (P.E s) levelModulus := TameChar.one
    let places := LevelPlaces.ofFamilyAndFinset chosen χ.Q (h_apart χ)
    let h_allowed : allowed ⊆ Set.range places.chosenPlace := h_chosen.symm.subset
    let h_twist : (χ.Q : Set (FinPlace (P.E s))) ⊆ Set.range places.twistPlace := by simp [χ]
    let h_p := p.mul_tamePart_eq_one_of_subset χ places h_allowed h_twist
    let h_q := q.mul_tamePart_eq_one_of_subset χ places h_allowed h_twist
    ThetaLift.testFormReciprocal 1
      (q.integralAlgebraicPartAtLevel hq χ places h_q generator M f order) c
      (p.normalizedPairLiftAtLevel hp χ places h_p generator) ≠ 0 := by
  dsimp only
  have unramified (pair : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper)
      (ϑ : TameChar (P.E s) levelModulus) (w : FinPlace (P.E s))
      (hw : w ∉ Set.range chosen ∪ ↑ϑ.Q) : pair.tamePart w * ϑ.tamePart w = 1 := by
    let places := LevelPlaces.ofFamilyAndFinset chosen ϑ.Q (h_apart ϑ)
    exact pair.mul_tamePart_eq_one_of_subset ϑ places h_chosen.symm.subset
      (fun v hv ↦ ⟨⟨v, hv⟩, rfl⟩) w
      (by simpa [places, LevelPlaces.ofFamilyAndFinset] using hw)
  exact ThetaLift.testFormReciprocal_ne_zero one_ne_zero
    (ClassField.CriticalPair.integralAlgebraicPartAtLevel_ne_zero hq chosen h_apart (unramified q)
      generator (q.liftNormalization_ne_zero (s := s) h_generator (card n)) h_chosen .one M f order)
    hc (ClassField.CriticalPair.normalizedPairLiftAtLevel_ne_zero hp chosen h_apart (unramified p)
      generator (p.liftNormalization_ne_zero (s := s) h_generator (card n)) h_chosen .one)

/-- At a common chosen level, the ratio of partial L-values cancels the
change of test-form reciprocal between a tame twist and the trivial twist. -/
lemma testFormReciprocalAtLevel_mul_ratio
    {P : Parameters} {s : ℕ} {n I : Type} [Fintype n] [DecidableEq n] [Fintype I]
    {allowed : Set (FinPlace (P.E s))} {pointUpper levelModulus : ℕ} {weightUpper : ℝ}
    {p q : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper}
    (hp : p.HasLiftRank n) (hq : q.HasLiftRank n) (chosen : I → FinPlace (P.E s))
    (h_apart : ∀ ϑ : TameChar (P.E s) levelModulus,
      IsConjApart (Sum.elim chosen (Subtype.val : ↥ϑ.Q → FinPlace (P.E s))))
    (h_chosen : Set.range chosen = allowed) (generator : ℂ) (h_generator : generator ≠ 0)
    (M f order : ℕ) (c : ℂ) (ϑ : TameChar (P.E s) levelModulus) :
    p.normalizedTestFormReciprocal hp hq chosen h_apart h_chosen generator M f order c ϑ *
        p.ratio ϑ =
      p.normalizedTestFormReciprocal hp hq chosen h_apart h_chosen generator M f order c .one := by
  let level (ψ : TameChar (P.E s) levelModulus) :=
    LevelPlaces.ofFamilyAndFinset chosen ψ.Q (h_apart ψ)
  let unram (pair : CriticalPair (P.E s) allowed pointUpper weightUpper)
      (ψ : TameChar (P.E s) levelModulus) :=
    pair.mul_tamePart_eq_one_of_subset ψ (level ψ) h_chosen.symm.subset
      (fun v hv ↦ ⟨⟨v, hv⟩, rfl⟩)
  let A := q.integralAlgebraicPartAtLevel hq .one (level .one) (unram q .one) generator M f order
  let form (ψ : TameChar (P.E s) levelModulus) :=
    p.normalizedPairLiftAtLevel hp ψ (level ψ) (unram p ψ) generator
  have h_unram (ψ : TameChar (P.E s) levelModulus) (w : FinPlace (P.E s))
      (hw : w ∉ Set.range chosen ∪ ↑ψ.Q) : p.tamePart w * ψ.tamePart w = 1 :=
    unram p ψ w (by simpa [level, LevelPlaces.ofFamilyAndFinset] using hw)
  have h_scale := p.liftNormalization_ne_zero (s := s) h_generator (card n)
  have h_form : form ϑ ≠ 0 :=
    ClassField.CriticalPair.normalizedPairLiftAtLevel_ne_zero hp chosen h_apart h_unram
      generator h_scale h_chosen ϑ
  have h_ratio : p.ratio ϑ = p.algPartAtLevel hp ϑ (level ϑ) (unram p ϑ) generator /
      p.algPartAtLevel hp .one (level .one) (unram p .one) generator :=
    ClassField.CriticalPair.ratio_eq_algPartAtLevel_div hp chosen h_apart h_unram
      generator h_scale h_chosen ϑ
  have h_one : (TameChar.one : TameChar (P.E s) levelModulus).normQ = 1 := by simp [TameChar.normQ]
  have h_Q : ϑ.normQ ≠ 0 := by simp [Finset.prod_eq_zero_iff]
  rw [ClassField.CriticalPair.algPartAtLevel_eq_norm_sq_div,
    ClassField.CriticalPair.algPartAtLevel_eq_norm_sq_div] at h_ratio
  have h_reciprocal (ψ : TameChar (P.E s) levelModulus) :
      p.normalizedTestFormReciprocal hp hq chosen h_apart h_chosen generator M f order c ψ =
        ThetaLift.testFormReciprocal (ψ.normQ ^ (card n - 1)) A c (form ψ) := rfl
  rw [h_reciprocal ϑ, h_reciprocal .one, h_ratio]
  simp only [h_one, one_pow, Nat.cast_one, div_one, ThetaLift.testFormReciprocal_one]
  simpa only [form, Nat.cast_pow] using
    ThetaLift.testFormReciprocal_mul_normSqRatio (pow_ne_zero _ h_Q) A c h_form

open NumberField LevelPlaces Ideal Nat in
/-- The untwisted integral algebraic part satisfies `‖ι A₀‖ ≤ 1`.
The integral scale and the residue matrix group clear the denominators.
The residue fields of a subfamily of the chosen places control the stabilizers. -/
lemma norm_map_untwistedIntegralAlgebraicPartAtLevel_le_one
    {P : Parameters} {s levelModulus pointUpper : ℕ} {weightUpper : ℝ}
    {n I J : Type} [Fintype n] [DecidableEq n] [Fintype I] [Fintype J]
    [Nontrivial (InfinitePlace (P.E s))] {allowed : Set (FinPlace (P.E s))}
    {q : ClassField.CriticalPair (P.E s) allowed pointUpper weightUpper}
    (H : q.HasLiftRank n) (chosen : I → FinPlace (P.E s)) (h_allowed : allowed ⊆ Set.range chosen)
    (h_apart : IsConjApart (Sum.elim chosen
      (Subtype.val : ↥(ClassField.TameChar.one : ClassField.TameChar (P.E s) levelModulus).Q → FinPlace (P.E s))))
    (subfamily : J → I) (h_inj : Function.Injective (chosen ∘ subfamily))
    (h_card : card J = Core.numInfPlaces (P.E s)) {residueCard ambientRank : ℕ}
    (h_q : ∀ i, (chosen (subfamily i)).q = residueCard)
    (h_size : (2 * card n) ^ 2 < residueCard) (h_ambient : card n ≤ ambientRank)
    (generator : 𝓞 P.K) (M : ℕ) (hM : M ≠ 0) (h_M_mem : (↑M : 𝓞 (P.E s)) ∈ ∏ i, (chosen i).asIdeal)
    {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* PadicAlgCl p) :
    let u : ClassField.TameChar (P.E s) levelModulus := .one
    let places := LevelPlaces.ofFamilyAndFinset chosen u.Q h_apart
    let unram := q.mul_tamePart_eq_one_of_subset u places h_allowed
    let A := NumberFields.residueLinearGroupOrder chosen ambientRank
    ‖ι (q.integralAlgebraicPartAtLevel H u places unram (generator : ℂ) M (Core.numInfPlaces (P.E s)) A)‖ ≤ 1 := by
  classical
  intro u places unram A
  have h_free {m : Type} [Fintype m] [DecidableEq m] (hm : card m ≤ card n)
      (g : Gf (P.E s) m) :
      classAut stdRatPoints (levelOf (n := m) chosen ⊥) g = ⊥ := by
    exact AutomorphicForm.classAut_eq_bot_along_restricted_level_family
      chosen subfamily h_inj h_card h_q le_rfl
      ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hm) 2).trans_lt h_size) g
  have h_unit : card Unit ≤ card n := by
    rw [Fintype.card_unit]
    have := H.1
    have := H.2
    omega
  have h_u : u.normQ = 1 := by simp [u, ClassField.TameChar.normQ]
  let : IsEmpty places.TwistIndex := ⟨nofun⟩
  have h_mod : ((u.normQ * M : ℕ) : 𝓞 (P.E s)) ∈ (places.levelModulus 1).ideal := by
    rw [h_u, one_mul]
    simpa only [LevelPlaces.levelModulus, pow_one,
      Fintype.prod_empty (ι := places.TwistIndex), ite_self, mul_one] using! h_M_mem
  have hp : p.Coprime u.normQ := h_u.symm ▸ Nat.coprime_one_right p
  refine ClassField.CriticalPair.norm_map_integralAlgebraicPartAtLevel_le_one H u places unram
    (generator : ℂ) M A hM h_mod (fun p _ _ ⟨j⟩ ↦ ?_) hp ι (h_free h_unit) (fun g ↦ ?_)
  · let : PadicPlace p := ⟨j⟩
    exact norm_padic_star_le_one_of_isIntegral generator.prop.algebraMap
  · exact (AutomorphicForm.card_classAut_dvd_card_reduceFamily_of_free chosen
      levelOf_le_stdLevel g (h_free le_rfl g)).trans
      (NumberFields.card_GL_dvd_residueLinearGroupOrder chosen h_ambient)

end ClassField.CriticalPair

end
