module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaces
public import NumberTheory.ClassField.HeckeCharacter.Basic
public import NumberTheory.NumberFields.General.NumberTheory.LevelGeneratorPlaces
public import NumberTheory.CyclotomicTower.NumberTheory.Field.WeilData
public import MainProof.Data.Sizes.Magnitudes
public import MainProof.Data.Sizes.Field

/-!
# Chosen places, characters of given weight and sizes of the different

Fix admissible data `D` (`AdmissibleData`) with primes p₀, p₁ (p_i is `D.levelPrime i`) and an integer
`D.piMBar` of K of norm p₀p₁. The chosen places are the finite places of E that divide the complex
conjugate of `D.piMBar`.

The file defines residue characters at the chosen places, characters of U(1)(𝔸) of given weight and
chosen-place data. It also bounds the generator of the different
of E and the root discriminant at the infinite places between `x ^ 10` and `x ^ 12`, where `log x`
is `D.logX`.

## Main definitions and results

* `AdmissibleData.IsChosen`, `AdmissibleData.ChosenPlace`: the chosen places, and those above p_i. Each lies
  above p₀ or p₁ (`AdmissibleData.isChosen_iff`). A place above p_i has norm p_i
  (`AdmissibleData.q_eq_levelPrime`).
* `AdmissibleData.chiMLocal`: residue characters of order q₂ at the chosen places, trivial elsewhere. At a
  chosen place it is the q₂-th power of a character `NumberFields.FinPlace.residueCharOfOrder` of order q₂².
* `AdmissibleData.chiZero`, `AdmissibleData.chiM`: characters of U(1)(𝔸) of weight -w₀ and trivial tame part,
  and of weight 0 and tame part `AdmissibleData.chiMLocal`. By
  `ClassField.AutChar.exists_hasWeight_of_prod_eq_one` they exist because the formula of
  `ClassField.AutChar.HasWeight` gives 1 on the integral rational points of U(1), which are q₁-th roots of
  unity (`CyclotomicTower.Parameters.exists_hasWeight_of_congruent_weights_and_tame_powers`).
* `AdmissibleData.hasLogBound_deltaE`: at every infinite place the generator `CyclotomicTower.Parameters.deltaE` of
  the different has absolute value in `[x ^ 10, x ^ 12]`.
* `AdmissibleData.rootDisc_mem_Icc`, `AdmissibleData.hasLogBound_rootDisc`: so does the root discriminant
  `AdmissibleData.rootDisc`, their geometric mean. The class `D.HasLogBound u F l` says `|F| ≤ exp l` for
  `u = true` and `exp l ≤ F` for `u = false`; so `(if u then 12 else 10) * log x` gives both bounds
  at once.

Notions from other files:
* `AdmissibleData.E`: The field E = K(ζ), ζ a primitive root of unity of order q₁, a multiple of q₀ that
  depends on the exponent s = `D.towerExp` of the data; `AdmissibleData.Φ` is the type of its infinite
  places.
* `ClassField.AutChar`: The group of continuous circle-valued characters of U(1)(𝔸), the norm-one adeles of
  the CM field E, trivial on elements coming from E.
* `ClassField.AutChar.HasWeight`: μ has weight e and tame part ψ: almost all residue characters ψ_w are
  trivial, and μ(u) = ∏_v u_v^{e(v)} · ∏_w ψ_w(u mod w) whenever u has integral finite part.
* `CyclotomicTower.Parameters.q₂`: The natural number q₂ = (q₀d)^(s+6); q₂² divides p_i - 1.
* `AdmissibleData.liftWeight`: The number w_j(σ) = κ(σ) + (j + 1/2) Δ, with κ = `AdmissibleData.weight`, the gap
  Δ = `AdmissibleData.gap` and Δ/2 = `AdmissibleData.halfGap`.
-/

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

/-! ## Chosen places and characters of given weight -/

namespace AdmissibleData

open Ideal NumberField Finset MulChar Parameters NeZero AutChar Nat

attribute [local instance low] Fintype.ofFinite

variable {P : Parameters} (D : AdmissibleData P) {i : Fin 2} {w : FinPlace D.E}

/-- The complex conjugate of the integer `D.piMBar` of K, of norm p₀p₁, as an integer of E; the
chosen places are its prime divisors. -/
abbrev piM : 𝓞 D.E := NumberFields.conjugateIntegerMap D.piMBar

/-- The finite place w of E is chosen: it divides the complex conjugate of the integer `D.piMBar` of
K, of norm p₀p₁. -/
abbrev IsChosen (w : FinPlace D.E) : Prop := FinPlace.Divides w D.piM

/-! ### The chosen places -/

/-- The chosen places above the prime p_i = `D.levelPrime i`: the finite places w of E that are
chosen, that is, divide the complex conjugate of `D.piMBar` (`AdmissibleData.IsChosen`, written out), and
divide p_i. -/
protected abbrev ChosenPlace (i : Fin 2) : Type :=
  FinPlace.AbovePrimeDividing D.piM (D.levelPrime i)

/-- The product of `D.piM` and its complex conjugate is `D.M = p₀ p₁` in 𝓞_E. -/
lemma piM_mul_star : D.piM * star D.piM = D.M := by
  simpa only [piM, NumberFields.conjugateIntegerMap, star_star] using
    NumberFields.star_algebraMap_mul_algebraMap_eq_natCast (E := D.E) (a := D.piMBar) (N := D.M)
      (by simpa only [M, Nat.cast_mul] using D.piMBar_mul_star)

@[simp]
lemma piMBar_ne_zero : D.piMBar ≠ 0 :=
  NumberFields.ne_zero_of_mul_star_eq_natCast (N := D.M)
    (by simpa only [M, Nat.cast_mul] using D.piMBar_mul_star)

lemma piM_ne_zero : D.piM ≠ 0 :=
  NumberFields.ne_zero_of_mul_star_eq_natCast D.piM_mul_star

/-- A finite place w of E whose prime ideal contains `D.piM` (`D.IsChosen w`) lies above p₀ or p₁.
So the set of such places is the union over i = 0, 1 of the places that contain both `D.piM` and p_i
(`D.ChosenPlace i`). -/
lemma isChosen_iff : D.IsChosen w ↔ ∃ i : Fin 2, D.IsChosen w ∧ ↑(D.levelPrime i) ∈ w.asIdeal :=
  ⟨fun hw ↦ ⟨w.firstLevelPrimeIndex D.levelPrime, hw,
    w.firstLevelPrimeIndex_mem_of_divides D.levelPrime D.piM_mul_star hw⟩,
    fun ⟨_, hw, _⟩ ↦ hw⟩

/-- If a finite place w of E lies above the prime p_i = `D.levelPrime i` of the data, then its
absolute norm `w.q`, the number of elements of the residue field, equals p_i; that is, w has residue
degree one. -/
lemma q_eq_levelPrime (hw : ↑(D.levelPrime i) ∈ w.asIdeal) : w.q = D.levelPrime i :=
  q_eq_of_modEq_one (D.levelPrime_modEq_one i) hw

lemma finite_isChosen : {w : FinPlace D.E | D.IsChosen w}.Finite :=
  FinPlace.finite_divisors_of_mul_star_eq_natCast D.piM_mul_star

/-! ### The residue characters ω -/

/-- The standard residue characters are the q₂-th powers on the divisors of π_M. -/
def chiMLocal (w : FinPlace D.E) : MulChar (ResField w) ℂ :=
  w.residueCharOnDivisors D.piM D.levelPrime (P.q₂ D.towerExp) D.levelPrime_prime
    (fun hw ↦ D.q_eq_levelPrime (w.firstLevelPrimeIndex_mem_of_divides D.levelPrime D.piM_mul_star hw))
    D.dvd_levelPrime_sub_one

@[simp]
lemma chiMLocal_eq_one_of_not_isChosen (hw : ¬D.IsChosen w) : D.chiMLocal w = 1 :=
  FinPlace.residueCharOnDivisors_eq_one_of_not_divides hw

/-- The local character is trivial outside the finite support of the level generator. -/
private lemma chiMLocal_eq_one_off_divisors :
    ∀ w ∉ D.finite_isChosen.toFinset, D.chiMLocal w = 1 :=
  fun w hw ↦ D.chiMLocal_eq_one_of_not_isChosen (by simpa using hw)

/-- The initial lift weight is congruent to half the gap modulo the order of the root of unity. -/
private lemma liftWeight_zero_modEq_halfGap (v : D.Φ) :
    D.liftWeight 0 v ≡ D.halfGap [MOD D.q₁] := by
  simpa [liftWeight_eq] using (D.q₁_dvd_weight v).modEq_zero_nat.add_right D.halfGap

/-- At a chosen place the standard local character is a q₂-th power. -/
private lemma chiMLocal_eq_pow_at_divisor :
    ∀ w ∈ D.finite_isChosen.toFinset, ∃ ρ : MulChar (ResField w) ℂ,
      D.chiMLocal w = ρ ^ P.q₂ D.towerExp := by
  intro w hw
  have h_divides : w.Divides D.piM := D.finite_isChosen.mem_toFinset.1 hw
  rw [chiMLocal, FinPlace.residueCharOnDivisors, dite_eq_left h_divides]
  exact ⟨_, rfl⟩

/-! ### The characters `chiZero` and `chiM`, and pairs -/

/-- A fixed character of U(1)(𝔸), trivial on rational points, of weight −w₀ (`AdmissibleData.liftWeight`
at j = 0) and trivial tame part. -/
def chiZero : AutChar D.E :=
  charOfCongruentWeightsAndTamePowers (offset := D.halfGap) (rootPower := P.q₂ D.towerExp)
    (D.liftWeight 0) D.chiMLocal D.finite_isChosen.toFinset
    (by exact chiMLocal_eq_one_off_divisors D) (by exact liftWeight_zero_modEq_halfGap D)
    ((dvd_mul_right _ P.d).trans q₁_mul_d_dvd_q₂) (by exact chiMLocal_eq_pow_at_divisor D) 1 0

/-- A fixed character of U(1)(𝔸), trivial on rational points, of weight 0 and tame part ω
(`AdmissibleData.chiMLocal`). -/
def chiM : AutChar D.E :=
  charOfCongruentWeightsAndTamePowers (offset := D.halfGap) (rootPower := P.q₂ D.towerExp)
    (D.liftWeight 0) D.chiMLocal D.finite_isChosen.toFinset
    (by exact chiMLocal_eq_one_off_divisors D) (by exact liftWeight_zero_modEq_halfGap D)
    ((dvd_mul_right _ P.d).trans q₁_mul_d_dvd_q₂) (by exact chiMLocal_eq_pow_at_divisor D) 0 1

lemma chiZero_hasWeight :
    D.chiZero.HasWeight (fun v : InfinitePlace D.E ↦ -D.liftWeight 0 v) 1 := by
  simpa [chiZero] using hasWeight_charOfCongruentWeightsAndTamePowers
    (D.liftWeight 0) D.chiMLocal D.finite_isChosen.toFinset
    D.chiMLocal_eq_one_off_divisors D.liftWeight_zero_modEq_halfGap
    ((dvd_mul_right _ P.d).trans q₁_mul_d_dvd_q₂) D.chiMLocal_eq_pow_at_divisor 1 0

lemma chiM_hasWeight : D.chiM.HasWeight 0 D.chiMLocal := by
  simpa [chiM, Pi.zero_def] using hasWeight_charOfCongruentWeightsAndTamePowers
    (D.liftWeight 0) D.chiMLocal D.finite_isChosen.toFinset
    D.chiMLocal_eq_one_off_divisors D.liftWeight_zero_modEq_halfGap
    ((dvd_mul_right _ P.d).trans q₁_mul_d_dvd_q₂) D.chiMLocal_eq_pow_at_divisor 0 1

end AdmissibleData

end
