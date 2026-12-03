module

public import KeyTheorems.GoodTwists.LiftRepresentations.SelmerHypotheses

/-!
# The field, level and characters of the admissible lifts

The standard data specify the group, the ramified places, and the hypotheses used for
the representations and labels of the regular family.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

namespace New.Selmer
end New.Selmer

@[expose] public section

open GoodTwists

open FiniteGL

namespace New.Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer
open GoodTwists.Selmer

open Matrix.GeneralLinearGroup Polynomial Units GaloisRep AlgHeckeChar WeilData AutChar.HasWeight

section StandardLevel

variable {P : Parameters} (D : Data P) (p : ℕ) [ThePrime p]

/-- `D.E` is a `Selmer.CMFieldWithRoot5040`. Its embedding in `Ω` factors through the cyclotomic field
of conductor `D.cyclotomicConductor`. -/
noncomputable instance : CMFieldWithRoot5040 D.E :=
  {((cycloField _).val.comp P.toCycloField).toAlgebra with}

lemma _root_.New.Data.algebraMap_mem_cycloField (x : D.E) :
    algebraMap D.E Ω x ∈ cycloField D.cyclotomicConductor :=
  Subtype.prop (P.toCycloField x)

/-! ### The Galois group and the bad places -/

/-- The absolute Galois group of the field E of the data D: automorphisms of an algebraic
closure of E fixing E. -/
abbrev AbsGal : Type := Gal(Ω/D.E)

/-- The set of finite places of E above one of the two primes p₀, p₁ of the data. -/
def placesAboveM : Set (FinPlace D.E) :=
  placesAbovePrimes D.E D.levelPrime

/-- Bad places for the principal and auxiliary levels of the admissible data. -/
noncomputable abbrev admissibleBadPlaces : Finset (FinPlace D.E) :=
  badPlaces D.E (p * (D.M * D.N))

/-- The coefficient prime and the two principal level primes occur in the bad places. -/
lemma placesDividing_union_subset_admissibleBadPlaces :
    placesDividing D.E p ∪ placesAboveM D ⊆ admissibleBadPlaces D p :=
  placesDividing_union_subset_badPlaces p D.levelPrime D.N

variable {D p}

/-- A chosen place (`New.Data.IsChosen`) lies above `p₀` or `p₁`. -/
lemma _root_.New.Data.IsChosen.mem_placesAboveM {v : FinPlace D.E} (hv : D.IsChosen v) :
    v ∈ placesAboveM D :=
  let ⟨i, _, h_above⟩ := D.isChosen_iff.1 hv
  ⟨i, h_above⟩

@[simp, grind =]
lemma star_mem_placesAboveM {v : FinPlace D.E} : star v ∈ placesAboveM D ↔ v ∈ placesAboveM D := by
  simp [placesAboveM, placesAbovePrimes]

variable [PadicIso p]

/-- The p-adic avatar, through ι, of the base change to E of ϑ⁻¹: a character of the absolute
Galois group of E with values in ℚ̄_p. Here ι is the isomorphism of ℂ with ℚ̄_p that the instance
`NumberFields.PadicIso p` fixes. -/
noncomputable def _root_.New.Data.TameChar.invAvatar (ϑ : D.TameChar) : AbsGal D →* PadicAlgCl p :=
  (coeHom (PadicAlgCl p)).comp (ϑ.hasWeight.inv.toAlgebraic 0 0).avatar

end StandardLevel
end New.Selmer

/-!
## The chosen places of the level places

For the level places L = `D.levelPlaces ϑ`, the chosen places of L are chosen in the sense of
`New.Data.IsChosen`, lie above p₀ or p₁ and are outside the modulus of ϑ.
-/

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer in
/-- Each chosen place of the level places `D.levelPlaces ϑ` is chosen in the sense of
`New.Data.IsChosen`, the tame part of `ϑ` is trivial there, and it lies above `p₀` or `p₁`. -/
lemma New.Selmer.isChosen_chosenPlace {P : Parameters} {D : Data P} (ϑ : D.TameChar)
    (i : (D.levelPlaces ϑ).ChosenIndex) :
    D.IsChosen ((D.levelPlaces ϑ).chosenPlace i) ∧
    ϑ.tamePart ((D.levelPlaces ϑ).chosenPlace i) = 1 ∧
    (D.levelPlaces ϑ).chosenPlace i ∈ placesAboveM D :=
  have h_chosen : D.IsChosen ((D.levelPlaces ϑ).chosenPlace i) :=
    D.isChosen_levelPlaces_chosenPlace ϑ i
  ⟨h_chosen, ϑ.tamePart_eq_one_of_isChosen h_chosen, h_chosen.mem_placesAboveM⟩

namespace New.Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer
open GoodTwists.Selmer

/-- Main-summand conditions specialized to the level and weights of the admissible data. -/
abbrev AdmissibleMainSummandLike {P : Parameters} (D : Data P)
    {p : ℕ} [ThePrime p] [PadicIso p] {n : Type} [Fintype n] [DecidableEq n]
    (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ) (R : GalRep p D.E n) : Prop :=
  IsConjSelfDualWithInertiaBounds (placesAboveM D) ⟨D.levelPrime, {w | D.IsChosen w}⟩ D.chosenGroupOrder
    ⟨D.r, D.t, D.m, D.k⟩ ⟨D.halfGap, D.liftWeight⟩ t J R

section AptTupleDefs

open Polynomial Fintype Set GaloisRep AlgHeckeChar AutChar

variable {p : ℕ} [ThePrime p] {P : Parameters} {D : Data P} [PadicIso p] {r n : Type}
  {m : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-! ### The normalising character -/

variable (O : DescentPair D.E r n) (k : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ)
  (c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]) (S : Set (FinPlace D.E))
  (R : GalRep p D.E m)

/-! ### Scaled type polynomials -/

/-- Lift setting specialized to the chosen places and tame characters of the admissible data. -/
abbrev AdmissibleLiftSetting (ϑ : D.Twist) :=
  IsLiftSetting D.levelPrime {w | D.IsChosen w} D.chiMLocal D.m D.r D.t O c
    (D.levelPlaces ϑ) ϑ.tamePart

end AptTupleDefs

section StandardTraces

variable {p : ℕ} [ThePrime p] [PadicIso p] {r n : Type}
  [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]

/-- The main-summand trace criterion for the level and weights of the admissible data. -/
abbrev AdmissibleMainSummand {P : Parameters} {D : Data P} (O : DescentPair D.E r n)
    (z : FinPlace D.E → ℕ → ℂ) (R : GalRep p D.E r) : Prop :=
  IsConjSelfDualLiftTraceSummand (placesAboveM D) ⟨D.levelPrime, {w | D.IsChosen w}⟩ D.chosenGroupOrder
    ⟨D.r, D.t, D.m, D.k⟩ ⟨D.halfGap, D.liftWeight⟩ O z R

end StandardTraces

section AptTuples

open Fintype GaloisRep Gf Module.End LinearMap

variable {P : Parameters} {D : Data P}
  {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]

section Labels

variable {O : DescentPair D.E r n}
  {c : (i : O.ChosenIndex) → Polynomial (ResField (O.chosenPlace i))} {ϑ : D.Twist}

open GoodTwists.Selmer GoodTwists.Selmer.IsLiftSetting in
/-- If the labels `c` form a lift setting for the twist `ϑ` (`GoodTwists.Selmer.IsLiftSetting`), the
dimension `card n` of the space `V` of the descent pair is at most twice the rank
`D.n D.m = D.k + D.m * (D.t + 1)`. -/
lemma _root_.GoodTwists.Selmer.IsLiftSetting.card_le (hc : AdmissibleLiftSetting O c ϑ) : card n ≤ 2 * D.n D.m := by
  -- `card n ≤ D.r + D.t` with `D.t = 5 * D.r`, while `D.n D.m ≥ D.m * D.t ≥ 10000 * D.t`.
  have h_card : card n ≤ D.r + D.t := by grind [hc.rank_le]
  grind [Data.n, mul_le_mul_left D.ten_thousand_le_m D.t]

open GoodTwists.Selmer GoodTwists.Selmer.IsLiftSetting in
/-- If the labels `c` form a lift setting for the twist `ϑ` (`GoodTwists.Selmer.IsLiftSetting`), every
place `O.chosenPlace i` of the descent pair is chosen in the sense of `New.Data.IsChosen`. -/
lemma _root_.GoodTwists.Selmer.IsLiftSetting.isChosen_chosenPlace (hc : AdmissibleLiftSetting O c ϑ) (i : O.ChosenIndex) :
    D.IsChosen (O.chosenPlace i) := by
  exact hc.chosenPlace_mem i

end Labels

end AptTuples

end New.Selmer
