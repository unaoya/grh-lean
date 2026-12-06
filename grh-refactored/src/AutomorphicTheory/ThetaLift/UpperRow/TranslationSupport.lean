module

public import AutomorphicTheory.ThetaLift.Chains.AdmissibleTranslateCombinations
public import AutomorphicTheory.ThetaFunction.SpaceTheta.VacuumData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import NumberTheory.NumberFields.General.NumberTheory.LevelGeneratorPlaces

/-!
# Admissible translations and their support

An admissible translation stays integral after scaling at the specified places.
Keeping its components at the primes dividing the level and the twist modulus leaves its
translated vacuum unchanged.
-/

open AutomorphicForm CyclotomicTower NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift.Seesaw

open NumberField Parameters Space

variable {P : Parameters} {s : ℕ} {I : ℕ → Type}

local notation "Eₛ" => P.E s

/-- Permitting denominators at the places dividing a further factor preserves every
weighted translation already integral away from `q`. -/
private lemma weightedChainTranslations_subset_mul {E : Type} [Field E] [NumberField E]
    {q N : ℕ} {d : 𝔸f E} :
    weightedChainTranslations I q d ⊆ weightedChainTranslations I (q * N) d := by
  intro x hx j i w hw
  exact hx j i w fun h_mem ↦ hw (by simpa using w.asIdeal.mul_mem_right _ h_mem)

/-- Allowing translations with denominators at the places of a further factor
preserves admissibility with the original coefficient modulus, denominator and bound. -/
private lemma IsAdmissibleCoeffs.of_weightedChainTranslations_mul
    {E : Type} [Field E] [NumberField E] {q N d : ℕ} {δ : 𝔸f E}
    {A : Set (∀ j, I (j + 1) × I j → 𝔸f E)} {condition : Prop} {bound : ℝ}
    {Ψ : (∀ j, I (j + 1) × I j → 𝔸f E) →₀ ℂ}
    (h : IsAdmissibleCoeffs A q d condition bound Ψ)
    (hA : A ⊆ weightedChainTranslations I q δ) :
    IsAdmissibleCoeffs (weightedChainTranslations I (q * N) δ) q d condition bound Ψ :=
  ⟨fun x hx ↦ weightedChainTranslations_subset_mul (hA (h.support_subset x hx)),
    h.integral, h.sum_norm_le⟩

variable (π : 𝓞 P.K)

local notation "β" => algebraMap (𝓞 P.K) (𝓞 Eₛ) π
local notation "α" => star ((star β : 𝓞 Eₛ) : 𝔸f Eₛ)

/-- A weighted chain translation is integral after multiplication by `δ` at the places in `S`
if they avoid `q` and either `δ = π` or the denominator is a unit there. -/
lemma mem_integralAfter_of_mem_weightedChainTranslations {q : ℕ}
    {x : ∀ j, I (j + 1) × I j → 𝔸f Eₛ} {j : ℕ} {δ : 𝓞 P.K} {S : FinPlace Eₛ → Prop}
    (hx : x ∈ weightedChainTranslations I q α)
    (hS : ∀ w : FinPlace Eₛ, S w → ↑q ∉ w.asIdeal ∧
      (δ = π ∨ ¬FinPlace.Divides (star w) (star β))) :
    x j ∈ integralAfter δ S := by
  intro i w hw
  obtain ⟨hq, hδ⟩ := hS w hw
  refine (hx j i w hq).trans' ?_
  have h_coe (y : 𝓞 P.K) : algebraMap P.K Eₛ y =
      (algebraMap (𝓞 P.K) (𝓞 Eₛ) y : Eₛ) := rfl
  rcases hδ with rfl | h_not_dvd
  · simp [h_coe]
  have h_unit : w.valuation Eₛ (β : Eₛ) = 1 :=
    w.valuation_eq_one_iff_notMem.2 (by simpa [FinPlace.Divides] using h_not_dvd)
  simpa [h_unit, h_coe] using mul_le_of_le_one_left'
    (w.valuation_le_one (algebraMap (𝓞 P.K) (𝓞 Eₛ) δ))

variable [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]

/-- Restricting a weighted chain translation to the places dividing `M * q`, where `M` is the
product of the denominator with its conjugate, preserves integrality and its action on the
integral vacuum at each stage. -/
lemma restrictChainTranslation_spec {M q : ℕ} {x : ∀ j, I (j + 1) × I j → 𝔸f Eₛ}
    (hM : star β * β = (M : 𝓞 Eₛ)) (hx : x ∈ weightedChainTranslations I q α) :
    let S : Set (FinPlace Eₛ) := {w | ↑(M * q) ∈ w.asIdeal}
    let V (j : ℕ) := Space.hom (stdSpace Eₛ (I j)) (stdSpace Eₛ (I (j + 1)))
    let translate (y : ∀ j, I (j + 1) × I j → 𝔸f Eₛ) (j : ℕ) :=
      (V j).heisenbergFinPart (y j) ⟨P.intVacuum (V j), SMulMemClass.smul_mem _ (by simp)⟩
    restrictChainTranslation (I := I) S x ∈
        weightedChainTranslations I q α ∩ translationsSupportedOn I S ∧
      translate x = translate (restrictChainTranslation (I := I) S x) := by
  intro S V translate
  rw [restrictChainTranslation_eq_smul, Set.mem_inter_iff, mem_translationsSupportedOn]
  refine ⟨⟨fun j i w hw ↦ ?_, fun j i w (hw : w ∉ S) ↦ by simp [hw]⟩, funext fun j ↦ ?_⟩
  · by_cases h_mem : w ∈ S
    · simpa [h_mem] using hx j i w hw
    · simp [h_mem]
  -- Outside `S`, both `q` and the norm of the denominator are units.
  have h_unit_outside (w : FinPlace Eₛ) (hw : w ∈ Sᶜ) :
      ↑q ∉ w.asIdeal ∧ (1 = π ∨ ¬FinPlace.Divides (star w) (star β)) := by
    have h_not_mem : (↑(M * q) : 𝓞 Eₛ) ∉ w.asIdeal := hw
    simp only [Nat.cast_mul, ← hM, w.2.mul_mem_iff_mem_or_mem, not_or] at h_not_mem
    exact ⟨h_not_mem.2, .inr (by simpa [FinPlace.Divides] using h_not_mem.1.2)⟩
  have h_int : idem Sᶜ • x j ∈ stdLattice Eₛ (I (j + 1) × I j) := fun i ↦
    idem_mul_mem_Ô.2 fun w hw ↦ by
      simpa using mem_integralAfter_of_mem_weightedChainTranslations π hx h_unit_outside i w hw
  -- The set `S` is stable under conjugation, so the two parts compose with no phase.
  have h_orth : star (idem Sᶜ : 𝔸f Eₛ) * idem S = 0 := by
    ext w
    by_cases h_mem : w ∈ S <;> simp_all [S, star_idem]
  have h_comp := (V j).finHeisenbergOp_finHeisenbergOp
    (x := idem S • x j) (y := idem Sᶜ • x j) (f := (V j).vacElem)
  rw [finHeisenbergOp_vacElem h_int, star_smul, smul_dotProduct, dotProduct_smul, smul_smul, h_orth,
    ← add_smul, idem_compl, add_sub_cancel, one_smul] at h_comp
  apply Subtype.ext
  simp [translate, Parameters.intVacuum, h_comp]

end ThetaLift.Seesaw

end
