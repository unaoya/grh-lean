module

public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts
public import AutomorphicTheory.ThetaLift.DescentPair.TestFormReciprocal
public import AutomorphicTheory.ThetaLift.PairLifts.CharacterLiftNorm
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.CriticalPairRatios

/-!
# Finite-place bounds for the main-pair reciprocal

Tests at the two conjugate embeddings control the reciprocal of the
normalized pair lift through the real, nonzero ratio of an auxiliary pair.
-/

open AutomorphicForm ClassField CyclotomicTower Fintype NumberFields ProductFormula Submodule Weil

@[expose] public section


open Exchange

open Rows

open Real

namespace ThetaLift

/-- The test forms available at every embedding into the completed algebraic
closure supply the two pairings in the reciprocal bound. At the conjugate
embedding the coefficient is conjugated and the two arguments of the pairing
are exchanged. -/
lemma norm_padic_testFormReciprocal_le_of_local_tests
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ι : PrimePadicIso) (Q : ℕ) (A c ζ : ℂ) (φ : V) (isTest : V → Prop) {β ρ x : ℝ}
    (hc : c ≠ 0) (hζ : ζ ≠ 0) (h_star : star ζ = ζ) (hA : ‖ι.iso A‖ ≤ 1)
    (h_test : ∀ e : ℂ →+* ℂ_[ι.prime], ∃ Ξ, isTest Ξ ∧
      ‖e (c * ζ)‖ * (ι.prime : ℝ) ^ (-x) ≤ ‖e (inner ℂ Ξ φ)‖)
    (h_pairing : ∀ {Ξ Ξ' : V}, isTest Ξ → isTest Ξ' →
      ‖ι.iso (inner ℂ ((ℂ ∙ φ).starProjection Ξ) ((ℂ ∙ φ).starProjection Ξ'))‖ ≤ exp β)
    (h_ratio : ‖ι.iso ζ⁻¹‖ ≤ exp ρ) :
    ‖ι.iso (ThetaLift.testFormReciprocal Q A c φ)‖ ≤ exp (β + 2 * ρ + 2 * (x * log ι.prime)) := by
  obtain ⟨Ξ, hΞ, h_left⟩ := h_test (complexToCp ι.iso)
  obtain ⟨Ξ', hΞ', h_right⟩ := h_test ((complexToCp ι.iso).comp starRingAut.toRingHom)
  exact ThetaLift.norm_padic_testFormReciprocal_le ι Q A c ζ φ Ξ Ξ' hc hζ hA
    (by simpa using h_left) (by simpa [h_star] using h_right) (h_pairing hΞ hΞ') h_ratio

end ThetaLift

namespace ClassField.CriticalPair

/-- A critical pair supplies the real nonzero ratio for the test-form estimate at a finite prime.
The remaining inputs are integrality of the untwisted part, the local tests, and the two log bounds. -/
theorem norm_padic_testFormReciprocal_le_of_pairRatio
    {E V : Type} [Field E] [CMType E] [WeilData E]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {allowed : Set (FinPlace E)} {pointUpper levelModulus : ℕ} {weightUpper : ℝ}
    (q : CriticalPair E allowed pointUpper weightUpper) (h_finite : allowed.Finite)
    (ϑ : TameChar E levelModulus) (ι : PrimePadicIso) (rank : ℕ)
    (A c : ℂ) (φ : V) (isTest : V → Prop) {β ρ x : ℝ}
    (hc : c ≠ 0) (hA : ‖ι.iso A‖ ≤ 1)
    (h_test : ∀ e : PadicPlace ι.prime, ∃ Ξ, isTest Ξ ∧
      ‖e.ιₚ (c * q.ratio ϑ)‖ * (ι.prime : ℝ) ^ (-x) ≤ ‖e.ιₚ (inner ℂ Ξ φ)‖)
    (h_pairing : ∀ {Ξ Ξ' : V}, isTest Ξ → isTest Ξ' →
      ‖ι.iso (inner ℂ ((ℂ ∙ φ).starProjection Ξ) ((ℂ ∙ φ).starProjection Ξ'))‖ ≤ exp β)
    (h_ratio : ‖ι.iso (q.ratio ϑ)⁻¹‖ ≤ exp ρ) :
    ‖ι.iso (ThetaLift.testFormReciprocal (ϑ.normQ ^ (rank - 1)) A c φ)‖ ≤
      exp (β + 2 * ρ + 2 * (x * log ι.prime)) :=
  ThetaLift.norm_padic_testFormReciprocal_le_of_local_tests ι _ A c (q.ratio ϑ) φ isTest hc
    (q.ratio_ne_zero ϑ h_finite 1) (q.star_ratio ϑ 1) hA (fun e ↦ h_test ⟨e⟩) h_pairing h_ratio

section AtLevel

variable
    {P : Parameters} {s levelModulus pointUpper : ℕ} {weightUpper : ℝ}
    {n : Type} [Fintype n] [DecidableEq n] {allowed : Set (FinPlace (P.E s))}
    {p : CriticalPair (P.E s) allowed pointUpper weightUpper}
    (q : CriticalPair (P.E s) allowed pointUpper weightUpper) (hp : p.HasLiftRank n)
    (h_finite : allowed.Finite) (ϑ : TameChar (P.E s) levelModulus) (places : LevelPlaces (P.E s))
    (h_unramified : ∀ w ∉ places.places, p.tamePart w * ϑ.tamePart w = 1)
    (generator : ℂ) (ι : PrimePadicIso) (A c : ℂ) {β ρ x : ℝ}

local notation "pairData" => ClassField.CriticalPair.lValueData hp ϑ places h_unramified
local notation "form" => p.normalizedPairLiftAtLevel hp ϑ places h_unramified generator

include h_finite in
/-- At the level of the twisted critical pair, the normalized lift and its test forms
give the finite-place reciprocal bound. The auxiliary pair supplies the common ratio
at the two conjugate embeddings. -/
theorem norm_padic_testFormReciprocalAtLevel_le
    (hc : c ≠ 0) (hA : ‖ι.iso A‖ ≤ 1)
    (h_test : ∀ e : PadicPlace ι.prime,
      ∃ Ξ : (pairData).descentPair.FormV, (pairData).descentPair.IsTestForm ι.prime Ξ ∧
        ‖e.ιₚ (c * q.ratio ϑ)‖ * (ι.prime : ℝ) ^ (-x) ≤ ‖e.ιₚ (inner ℂ Ξ form)‖)
    (h_pairing : ∀ {Ξ Ξ' : (pairData).descentPair.FormV},
      (pairData).descentPair.IsTestForm ι.prime Ξ → (pairData).descentPair.IsTestForm ι.prime Ξ' →
      ‖ι.iso (inner ℂ ((ℂ ∙ form).starProjection Ξ) ((ℂ ∙ form).starProjection Ξ'))‖ ≤ exp β)
    (h_ratio : ‖ι.iso (q.ratio ϑ)⁻¹‖ ≤ exp ρ) :
    ‖ι.iso (ThetaLift.testFormReciprocal (ϑ.normQ ^ (card n - 1)) A c form)‖ ≤
      exp (β + 2 * ρ + 2 * (x * log ι.prime)) :=
  q.norm_padic_testFormReciprocal_le_of_pairRatio h_finite ϑ ι (card n) A c form
    ((pairData).descentPair.IsTestForm ι.prime) hc hA h_test h_pairing h_ratio

end AtLevel

end ClassField.CriticalPair
