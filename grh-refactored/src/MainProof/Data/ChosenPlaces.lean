module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaces
public import NumberTheory.ClassField.HeckeCharacter.Basic
public import NumberTheory.NumberFields.General.NumberTheory.LevelGeneratorPlaces
public import NumberTheory.CyclotomicTower.NumberTheory.Field.WeilData
public import MainProof.Data.Sizes.Field
public import MainProof.Data.Sizes.LevelPrimes
public import MainProof.Data.Sizes.LogBound
public import MainProof.Data.Sizes.Ranks
public import MainProof.Data.Sizes.Scales
public import MainProof.Data.Sizes.Weights
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenResidueGroupOrders
public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.CongruenceLevels
public import Foundations.LinearAlgebra.General.LinearAlgebra.BlockEmbeddings
public import NumberTheory.CyclotomicTower.Setting.Parameters.SplitPrimeProductNorm
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceFamily
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelPrimes
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenIdeles
public import NumberTheory.NumberFields.Adelic.Adeles.Modulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelM.ChosenPlaceIdeal
public import AutomorphicTheory.ThetaLift.Kernels.ArithmeticScaleBounds
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.LevelGenerator
public import AutomorphicTheory.Weil.DualPair.LevelModulus
public import AutomorphicTheory.AutomorphicForm.General.ChosenPlaceLevel
public import AutomorphicTheory.AutomorphicForm.General.ModulusQuotientValuation
public import AutomorphicTheory.AutomorphicForm.General.LocalCongruenceConjugation
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SplitPrimeValuations
public import NumberTheory.CyclotomicTower.NumberTheory.Field.SplitPrimePlaces
public import GaloisRepresentations.Existence.Shimura.HeckeTower.HeckeData
public import AutomorphicTheory.ThetaLift.Weil.CompactLift.ThetaKernelDefs
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.SplitTameCharacters
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.MatrixReduction
public import Foundations.LinearAlgebra.General.LinearAlgebra.TensorChains
public import AutomorphicTheory.AutomorphicForm.Levels.TwistLevels
public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.HeckeBaseChange
public import AutomorphicTheory.Weil.TameAndSplittingCharacters.TameModulus
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.ScalarFinAtPlace
public import Representations.SchurModule.GLn.Branching.IntegralMap
public import Representations.SchurModule.YoungDiagram.Weights.Weights
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.SquarefreeIdeles
public import AutomorphicTheory.AutomorphicForm.Spaces.GradedLattices
public import Representations.UnitaryGroups.Weil.Periods.Grading
public import AutomorphicTheory.AutomorphicForm.Adelic.AutomorphicForms.PAdicGauge
public import Foundations.LinearAlgebra.Adelic.Unitary.NegativeSignCounts
public import NumberTheory.ClassField.HeckeCharacter.AlgebraicValues
public import AutomorphicTheory.Weil.DualPair.WeilAction
public import AutomorphicTheory.AutomorphicForm.Levels.ExchangeModuli
public import MainProof.Data.Defs
public import NumberTheory.CyclotomicTower.Setting.Parameters.FieldsAndPlaces

/-! # ChosenPlaces -/

/-! ## π_M と選んだ素点 -/

section ChosenPlaces

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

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

/-- The chosen places above the prime p_i = `D.levelPrime i`: the finite places w of E that are
chosen, that is, divide the complex conjugate of `D.piMBar` (`AdmissibleData.IsChosen`, written out), and
divide p_i. -/
protected abbrev ChosenPlace (i : Fin 2) : Type :=
  FinPlace.AbovePrimeDividing D.piM (D.levelPrime i)

/-- The product of `D.piM` and its complex conjugate is `D.M = p₀ p₁` in 𝓞_E. -/
lemma piM_mul_star : D.piM * star D.piM = D.M := by
  simpa only [piM, NumberFields.conjugateIntegerMap, star_star] using
    NumberFields.star_algebraMap_mul_algebraMap_eq_natCast (E := D.E) (a := D.piMBar) (N := D.M)
      (by simpa only [AdmissibleData.LevelPrimes.M, Nat.cast_mul] using D.piMBar_mul_star)

@[simp]
lemma piMBar_ne_zero : D.piMBar ≠ 0 :=
  NumberFields.ne_zero_of_mul_star_eq_natCast (N := D.M)
    (by simpa only [AdmissibleData.LevelPrimes.M, Nat.cast_mul] using D.piMBar_mul_star)

/-- The image of `D.piMBar` in `ℂ` is nonzero. -/
lemma piMBar_coe_ne_zero : (D.piMBar : ℂ) ≠ 0 :=
  fun h ↦ D.piMBar_ne_zero
    (NumberField.RingOfIntegers.coe_eq_zero_iff.mp (ZeroMemClass.coe_eq_zero.mp h))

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

end AdmissibleData

end
end

end ChosenPlaces

section ChosenResidueGroupOrders

open Analysis ClassField NumberField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

open Parameters Real Finset Subgroup Fintype Function Embedding

variable {P : Parameters} {D : AdmissibleData P} (i : Fin 2) {w : FinPlace D.E}

/-- The conjugated image of `piMBar` has norm the product of the two distinct
level primes, which split completely in the tower field. -/
lemma levelPrime_isSplitPrimeProductNorm (D : AdmissibleData P) :
    P.IsSplitPrimeProductNorm D.towerExp D.levelPrime D.piM :=
  ⟨D.levelPrime_prime, D.levelPrime_injective, D.levelPrime_modEq_one,
    by simpa only [Fin.prod_univ_two, AdmissibleData.LevelPrimes.M] using D.piM_mul_star⟩

lemma card_chosenPlace : Fintype.card (D.ChosenPlace i) = D.f :=
  card_abovePrimeDividing (D.levelPrime_modEq_one i)
    (D.levelPrime_isSplitPrimeProductNorm.mul_star_eq_prime_mul_coprime i)

/-- The integer `D.piM`, whose prime divisors are the chosen places, is a uniformiser at each place
that divides it. -/
lemma intValuation_piM (hπ_mem : D.piM ∈ w.asIdeal) :
    w.intValuation D.piM = WithZero.exp (-1) :=
  intValuation_eq_exp_neg_one_of_mem D.levelPrime_modEq_one
    D.levelPrime_isSplitPrimeProductNorm.mul_star_eq_prime_mul_coprime hπ_mem

/-- The norms `w.q` of the chosen places `w` above p₀ and p₁ have product M^f, where
M = `D.M` = p₀ p₁ and f = `D.f` is the number of infinite places of E. -/
lemma prod_q_chosenPlace : ∏ x : (i : Fin 2) × D.ChosenPlace i,
  ((FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) x).q = D.M ^ D.f :=
  prod_q_ofAbovePrimeDividing D.levelPrime_modEq_one D.levelPrime_isSplitPrimeProductNorm.mul_star_eq_prime_mul_coprime

/-- The chosen places, indexed by the pairs (i, w) with w a chosen place above p_i, are pairwise
distinct, and none is the conjugate of one of them. -/
instance isConjApart_chosenPlace : IsConjApart (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) :=
  isConjApart_ofAbovePrimeDividing D.levelPrime_modEq_one
    D.levelPrime_isSplitPrimeProductNorm.mul_star_eq_prime_mul_coprime D.levelPrime_injective

/-- The places `(FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) x`, for x = (i, w) with w a chosen place above p_i, are exactly the
chosen places. -/
lemma range_chosenPlace : Set.range (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) = {w : FinPlace D.E | D.IsChosen w} :=
  FinPlace.range_ofAbovePrimeDividing D.piM_mul_star

end AdmissibleData

end
end

end ChosenResidueGroupOrders

/-! ## 剰余体の指標 ω と二つの固定した指標 -/

section ChosenPlaces

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

open Ideal NumberField Finset MulChar Parameters NeZero AutChar Nat

attribute [local instance low] Fintype.ofFinite

variable {P : Parameters} (D : AdmissibleData P) {i : Fin 2} {w : FinPlace D.E}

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

/-- A fixed character of U(1)(𝔸), trivial on rational points, of weight −w₀ (`AdmissibleData.WeightScales.liftWeight`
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
end

end ChosenPlaces

section ChosenResidueGroupOrders

open Analysis ClassField NumberField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

open Parameters Real Finset Subgroup Fintype Function Embedding

variable {P : Parameters} {D : AdmissibleData P} (i : Fin 2) {w : FinPlace D.E}

lemma IsChosen.not_star (hw : D.IsChosen w) : ¬D.IsChosen (star w) :=
  not_mem_star_of_mem D.levelPrime_modEq_one D.levelPrime_isSplitPrimeProductNorm.mul_star_eq_prime_mul_coprime hw

/-- The character `D.chiMLocal w` of the residue field at `w` is trivial unless `w` is chosen, and
then it has order `P.q₂ D.towerExp = (P.q₀ * P.d) ^ (D.towerExp + 6)`, which exceeds `8 * D.m`. For
an integer `n` with `n ≠ 0` and `|n| ≤ 8 * D.m`, where `D.m` is the number of lifts, its `n`-th
power is nontrivial exactly when `w` is chosen. -/
lemma chiMLocal_zpow_ne_one_iff_isChosen (n : ℤ) (hn_ne : n ≠ 0) (hn_le : n.natAbs ≤ 8 * D.m)
    (w : FinPlace D.E) : (D.chiMLocal ^ n) w ≠ 1 ↔ D.IsChosen w :=
  residueChar_zpow_ne_one_iff D.chiMLocal D.IsChosen
    (fun hw ↦ FinPlace.orderOf_residueCharOnDivisors hw)
    (fun _ ↦ FinPlace.residueCharOnDivisors_eq_one_of_not_divides)
    q₁_mul_d_dvd_q₂ D.nat_lt_of_hasLogBound
    n hn_ne hn_le w

end AdmissibleData

end
end

end ChosenResidueGroupOrders

/-! ## π_N の素点 -/

section LevelPrimes

@[expose] public section

open ThetaLift

open Analysis ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule ThetaFunction UnitaryGroups Weil

namespace AdmissibleData

open Rows Ideal WeilData Valued Parameters Gf stdLevel
open scoped NumberField

variable {P : Parameters} (D : AdmissibleData P)

/-- The level prime is one modulo `q₂`. -/
lemma N_modEq_one_q₂ : D.N ≡ 1 [MOD P.q₂ D.towerExp] :=
  D.N_modEq_one_q₂_sq.of_dvd (dvd_pow_self _ (by decide))

/-- The level prime is one modulo the cyclotomic conductor. -/
lemma N_modEq_one_conductor : D.N ≡ 1 [MOD P.q₁ D.towerExp * P.d] :=
  D.N_modEq_one_q₂.of_dvd Parameters.q₁_mul_d_dvd_q₂

/-- Neither a place `w` above the prime `D.N` nor its conjugate is a chosen place
(`AdmissibleData.IsChosen`), as the chosen places lie above the smaller primes `D.levelPrime i`. -/
lemma not_isChosen_of_N_mem {P : Parameters} (D : AdmissibleData P) {w : FinPlace D.E}
    (hw : ↑D.N ∈ w.asIdeal) :
    ¬D.IsChosen w ∧ ¬D.IsChosen (star w) := by
  exact Parameters.not_mem_and_star_not_mem_of_mem_splitPrime (S := {u | D.IsChosen u})
    D.levelPrime D.N_modEq_one_conductor D.levelPrime_modEq_one
    (fun _ ↦ D.nat_lt_of_hasLogBound) (fun _ hu ↦ by
      obtain ⟨i, -, hi⟩ := D.isChosen_iff.1 hu
      exact ⟨i, hi⟩) hw

end AdmissibleData
end

end LevelPrimes

section GeneratorPlaces

open CyclotomicTower NumberField NumberFields

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

open AutomorphicForm

variable {P : Parameters} (D : AdmissibleData P) (j : ℕ) {w : FinPlace D.E}

/-- The generator `D.piN` of norm `D.N` is nonzero in the ring of integers. -/
lemma piN_ne_zero : D.piN ≠ 0 :=
  NumberFields.ne_zero_of_mul_star_eq_natCast D.piN_mul_star

/-- The finite set of primes w of E dividing π = `D.piN`, the integer of E with π π̄ = N. -/
abbrev piNPlaces : Finset (FinPlace D.E) :=
  placesDividingLevelGenerator D.piN D.piN_ne_zero

end AdmissibleData

end
end

end GeneratorPlaces

/-! ## ひねりの導手 -/

section TwistLevelPlaces

open AutomorphicForm ClassField CyclotomicTower NumberFields SchurModule UnitaryGroups Weil

@[expose] public section

open Selmer

noncomputable section

namespace AdmissibleData

open Ideal Seesaw

variable {P : Parameters} (D : AdmissibleData P) (ϑ : (ClassField.TameChar D.E (D.M * D.N)))

/-- The system of places (`AutomorphicForm.LevelPlaces`) formed by the chosen places above p₀, p₁ and the places
of the modulus Q of ϑ. -/
def levelPlaces : LevelPlaces D.E :=
  LevelPlaces.ofChosenAndTameSupport ϑ D.piM D.piM_mul_star
    (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
    (fun ⟨_, _, hw, _⟩ ↦ hw) D.isConjApart_chosenPlace

instance levelPlacesChosenIndexNonempty : Nonempty (D.levelPlaces ϑ).ChosenIndex :=
  LevelPlaces.nonempty_sigma_abovePrimeDividing_of_norm_eq (a := D.piMBar)
    D.levelPrime_prime D.levelPrime_injective (D.levelPrime_modEq_one 0) D.piMBar_mul_star

/-- The modulus `ϖ^c Q` if `b` is `true` (the default) and `ϖ^c` if `b` is `false`. Here `ϖ` is the
product of the chosen places above p₀, p₁, and `Q` is the product of the places of the modulus of
`ϑ` (`AutomorphicForm.LevelPlaces.levelModulus`). -/
abbrev twistModulus (c : ℕ) (b : Bool := true) : Modulus D.E := (D.levelPlaces ϑ).levelModulus c b

end AdmissibleData

end
end

end TwistLevelPlaces

section ExchangeModuli

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil ThetaLift

@[expose] public section

open Selmer

open Exchange

open Exchange

noncomputable section

namespace AdmissibleData

open Ideal Matrix Rows WeilData Fintype Sum LevelPlaces NumberField

variable {P : Parameters} (D : AdmissibleData P)

/-- The modulus ϖ^c, the c-th power of the product of the chosen places above p₀, p₁. It is the
modulus `D.twistModulus` of the trivial character; the argument `false` leaves out the factor Q, the
product of the places of the character. -/
abbrev untwistedModulus : ℕ → Modulus D.E := fun c : ℕ ↦ D.twistModulus ClassField.TameChar.one c false

/-- Since the product of the chosen places is generated by `D.piM`, its `c`-th power
is generated by `D.piM ^ c`. -/
lemma ideal_untwistedModulus_eq_span {c : ℕ} :
    (D.untwistedModulus c).ideal = span {D.piM ^ c} := by
  rw [← span_singleton_pow, NumberFields.span_singleton_eq_prod_asIdeal (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) D.piM_ne_zero D.range_chosenPlace
      D.isConjApart_chosenPlace.injective D.intValuation_piM]
  exact mul_one ((∏ i : (k : Fin 2) × D.ChosenPlace k, ((FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) i).asIdeal) ^ c)

end AdmissibleData

namespace AdmissibleData

section TwistTameness

variable {P : Parameters} {D : AdmissibleData P}

/-- For c ≠ 0 and a tame character ϑ, the finite places of E dividing the modulus
`D.twistModulus ϑ c` are exactly the chosen places (`AdmissibleData.IsChosen`) together with the places in
the set Q of ϑ. -/
lemma places_twistModulus {c : ℕ} [NeZero c] (ϑ : (ClassField.TameChar D.E (D.M * D.N))) :
    (D.twistModulus ϑ c).places = {w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q :=
  LevelPlaces.places_levelModulus_ofAbovePrimeDividing D.piM_mul_star ϑ.Q
    (D.levelPlaces ϑ).apart

end TwistTameness

end AdmissibleData

end
end

end ExchangeModuli

/-! ## 無限素点の順序 -/

section CyclotomicPlaceOrder

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields ThetaFunction UnitaryGroups Weil

@[expose] public section

open Selmer

namespace AdmissibleData

variable {P : Parameters} (D : AdmissibleData P)

/-- The order compares the representatives `(P.placeMulEquiv D.towerExp τ).val.val`
of the cyclotomic residue labels of the infinite places. -/
@[instance_reducible]
noncomputable def cyclotomicPlaceOrder : LinearOrder D.Φ :=
  let e := P.placeMulEquiv D.towerExp
  LinearOrder.lift' (fun τ : D.Φ ↦ (e τ).val.val)
    ((ZMod.val_injective _).comp (Units.val_injective.comp e.injective))

end AdmissibleData
end

end CyclotomicPlaceOrder
