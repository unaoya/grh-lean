module

public import Representations.FiniteGL.Labels
public import GaloisRepresentations.Selmer.GaloisRep.LocalGlobal.LabelCompatibility
public import GaloisRepresentations.Selmer.GaloisRep.Main.DivisibleSelmerModules
public import KeyTheorems.GoodTwists.LiftRepresentations.MainSummandWeights
public import KeyTheorems.GoodTwists.LiftRepresentations.LevelAndWeights
public import AutomorphicTheory.ThetaLift.DescentPair.FalseLifts
public import Representations.FiniteGL.Shintani.LabelCharacters
public import AutomorphicTheory.ThetaLift.DescentPair.AuxiliaryPair
public import New.Setting.Data.CyclotomicPlaceOrder
public import New.AutomorphicForm.Levels.ChosenLevelPlaces

/-!
# Bad places, p-adic avatars and hypotheses on conjugate self-dual representations

Fix a CM field `E`, a prime `p` and a descent pair `O`. The local conditions on conjugate
self-dual representations keep track of the level, ramification and Hodge–Tate jumps.
The lift settings impose the conditions at the chosen places on the type polynomials.

## Main definitions and results

* `GoodTwists.Selmer.IsConjSelfDual`: `R` is continuous, has a non-degenerate trace form on the span of its
  image, and is conjugate self-dual up to a twist.
* `GoodTwists.Selmer.IsConjSelfDualOfLevel`: moreover `R` has given jumps and is of finite type at the
  places off a set `S` and at those above `p p₀ p₁`, and has good reduction at those of them prime
  to `p₀ p₁`.
* `GoodTwists.Selmer.IsConjSelfDualWithInertiaBounds`: the case `S = ∅`, with conditions on the jumps, the ramification
  above `p₀ p₁` and the size of the image.
* `GoodTwists.Selmer.IsLiftSetting`, `GoodTwists.Selmer.typeProjection`: descent pairs with type polynomials
  suited to a twist, and the idempotents of tuples of types acting on forms.

Notions from other files:
* `ThetaLift.DescentPair`: A descent pair: places M and Q, a space W of rank r with numbered basis
  vectors, an embedding of its r indices into a set of n > r indices, weights k⁺ and k⁻, and a
  character μ whose tame part is trivial off these places.
* `ThetaLift.DescentPair.FormV`: the algebraic forms on the definite space `V = I_n` with the weight and
  level of `O`; the product of the groups `GL_r(k_w)` at the chosen places acts on them.
* `ClassField.conjGal`: The map `g ↦ g^c = c g c`, with `c` complex conjugation.

## Relation to the literature

Source: new. Hypotheses on conjugate self-dual representations and lift settings, defined for this
proof; sources on avatars are in Lib.ClassField.Avatar.LocalGlobalCompatibility.

See `Lib.ClassField.Avatar.LocalGlobalCompatibility` for sources.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open FiniteGL

noncomputable section

/-!
## Bad places and p-adic avatars of characters of U(1)

Fix an embedding of `E` in `ℚ̄` (`NumberFields.Ω`).

* `GoodTwists.Selmer.avatar_conjGal_mul_avatar`: `μ(g^c) μ(g) = cyc(g)^{2j - k}`.
-/

namespace GoodTwists.Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer

open Matrix.GeneralLinearGroup Polynomial Units GaloisRep AlgHeckeChar WeilData AutChar.HasWeight

variable {p : ℕ} [ThePrime p]

/-- The finite places dividing the supplied nonzero modulus. -/
noncomputable def badPlaces (E : Type) [Field E] [NumberField E] (modulus : ℕ)
    [NeZero modulus] : Finset (FinPlace E) :=
  (finite_natCast_mem (K := E) modulus).toFinset

/-- Places above the coefficient prime or either level prime divide the full modulus. -/
lemma placesDividing_union_subset_badPlaces {E : Type} [Field E] [NumberField E]
    (p : ℕ) (prime : Fin 2 → ℕ) (N : ℕ) [NeZero (p * (prime 0 * prime 1 * N))] :
    placesDividing E p ∪ placesAbovePrimes E prime ⊆ badPlaces E (p * (prime 0 * prime 1 * N)) := by
  intro w hw
  suffices h_mem : ↑(p * (prime 0 * prime 1 * N)) ∈ w.asIdeal by simpa [badPlaces] using h_mem
  obtain hp | ⟨i, hi⟩ := hw
  · simpa using w.asIdeal.mul_mem_right _ hp
  · have h_dvd : prime i ∣ prime 0 * prime 1 := by fin_cases i <;> simp
    exact w.asIdeal.mem_of_dvd (Nat.cast_dvd_cast ((h_dvd.mul_right N).mul_left p)) hi

/-- Two distinct `N`-th roots of unity in `ℚ̄_p` have distance at least `‖N‖`. -/
lemma norm_natCast_le_norm_sub_of_pow_eq_one {x y : PadicAlgCl p} {N : ℕ} :
    x ^ N = 1 → y ^ N = 1 → x ≠ y → ‖(N : PadicAlgCl p)‖ ≤ ‖x - y‖ := by
  intro hx hy hxy
  by_contra! h_lt
  -- Roots of unity closer than `N` in the valuation are equal.
  have h_val : intQpBar p (x - y) < intQpBar p N :=
    lt_of_not_ge fun h_le ↦ h_lt.not_ge ((valuation_intQpBar_le_iff _ _).1 h_le)
  exact hxy (eq_of_pow_eq_one_of_val_sub_lt hx hy h_val)

@[fun_prop]
lemma continuous_cyclotomicInv {E : Type} [Field E] [EmbeddedNumberField E] : Continuous (cyclotomicInv p E (PadicAlgCl p)) :=
  continuous_coe_inv.comp continuous_cyclotomicCharIn

/-- For a Frobenius datum `x` whose place `x.place` does not divide `p`, the inverse cyclotomic
character `cyclotomicInv p E (PadicAlgCl p)` takes the value `x.place.q`, the norm of `x.place`,
at `x.frob`, a geometric Frobenius at `x.place`. -/
lemma cyclotomicInv_frob {E : Type} [Field E] [EmbeddedNumberField E]
    (x : FrobeniusDatum E) (hℓ : ↑p ∉ x.place.asIdeal) :
    cyclotomicInv p E (PadicAlgCl p) x.frob = x.place.q := by
  have h_unit : x.valuationSubring.valuation (p : Ω) = 1 :=
    x.isPlaceOver.valuation_natCast_eq_one_iff.2 hℓ
  simp [cyclotomicInv, ← map_inv, x.isFrob_inv.cyclotomicChar_eq p h_unit]

variable [PadicIso p]

/-! ### Avatars and the cyclotomic character -/

section CharacterAvatars

variable {E : Type} [Field E] [CMType E] [WeilData E] [EmbeddedNumberField E]

/-- Let `x` be a Frobenius datum whose place does not divide `p`, with the tame part `ψ` of `a`
trivial at the place and at its conjugate, and let `μ` be the avatar of the algebraic Hecke
character `y ↦ a(y / ȳ) υ(y)^{-k} |y|^{j - k/2}`, with `υ` the fixed splitting character. At the
element `g` of the datum, `μ(g^c) μ(g) = cyc(g)^{2j - k}`. -/
lemma avatar_conjGal_mul_frob {a : AutChar E} {e : NumberField.InfinitePlace E → ℤ}
    {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} (ha : a.HasWeight e ψ) (k j : ℤ)
    (x : FrobeniusDatum E) (hψ : ψ x.place = 1) (hψ_star : ψ (star x.place) = 1)
    (hℓ : ↑p ∉ x.place.asIdeal) :
    (ha.toAlgebraic k j).avatar (conjGal x.frob) * (ha.toAlgebraic k j).avatar x.frob =
      cyclotomicCharIn (PadicAlgCl p) Ω p x.frob ^ (2 * j - k) := by
  -- `conjGal x.frob` is a Frobenius at `star x.place`. The avatar at a Frobenius is `ιℓ` of the
  -- value of the Hecke character at the uniformiser.
  let coeff : FinPlace E → ℂ := heckeCoeff (ha.toAlgebraic k j).val.1 ∅
  -- In the product of the values at `star x.place` and `x.place` the factors from `a.baseChange`
  -- and `υ` cancel.
  have value_mul : coeff (star x.place) * coeff x.place = (x.place.q : ℂ) ^ (k - 2 * j) := by
    have bc_star : a.baseChange.atUniformizer (star x.place) =
      (a.baseChange.atUniformizer x.place)⁻¹ := atUniformizer_star hψ hψ_star
    have value (v : FinPlace E) :
        coeff v = a.baseChange.atUniformizer v * (υ.atUniformizer v ^ k)⁻¹ *
          (√v.q : ℂ) ^ (k - 2 * j) := by
      simp [coeff, HeckeChar.atUniformizer, heckeCoeff, toAlgebraic]
    have bc_ne : a.baseChange.atUniformizer x.place ≠ 0 := Units.ne_zero _
    have υ_cancel : υ.atUniformizer (star x.place) * υ.atUniformizer x.place = 1 := by
      rw [mul_comm, upsilon_atUniformizer_mul_star]
    simp only [HeckeChar.atUniformizer_apply] at bc_star bc_ne υ_cancel
    simp [value, bc_star, υ_cancel, field, sq, ← mul_zpow, ← Complex.ofReal_mul]
  have cyc_eq : (cyclotomicCharIn (PadicAlgCl p) Ω p x.frob).val =
      (x.place.q : PadicAlgCl p)⁻¹ := by
    simp [← cyclotomicInv_frob x hℓ, cyclotomicInv]
  have avatar_at : ((ha.toAlgebraic k j).avatar x.frob).val = ιℓ (coeff x.place) :=
    avatar_frob _ x.isPlaceOver hℓ (charUnramifiedAt_toAlgebraic hψ hψ_star k j) x.isFrob_inv
  have avatar_at_star :
      ((ha.toAlgebraic k j).avatar (conjGal x.frob)).val = ιℓ (coeff (star x.place)) :=
    avatar_frob _ x.isPlaceOver.conjPlace_star (by simpa)
      (charUnramifiedAt_toAlgebraic hψ_star (by rwa [star_star]) k j)
      (by simpa using x.isFrob_inv.conjPlace_conjGal)
  ext
  rw [val_mul, avatar_at, avatar_at_star, ← map_mul, value_mul, val_zpow_eq_zpow_val, cyc_eq]
  simp

/-- The p-adic avatar μ of the algebraic Hecke character `a(x / x̄) υ(x)^{-k} |x|^{j - k/2}`
satisfies `μ(g^c) μ(g) = cyc(g)^{2j - k}` for all g. Here `a` is a character of `U(1)` of weight
`e` and tame part `ψ`, `υ` is the fixed splitting character, `cyc` is the cyclotomic character and
`g^c` is `ClassField.conjGal g`. -/
lemma avatar_conjGal_mul_avatar {a : AutChar E} {e : NumberField.InfinitePlace E → ℤ}
    {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} (ha : a.HasWeight e ψ) (k j : ℤ)
    (g : Gal(Ω/E)) :
    (ha.toAlgebraic k j).avatar (conjGal g) * (ha.toAlgebraic k j).avatar g =
      cyclotomicCharIn (PadicAlgCl p) Ω p g ^ (2 * j - k) := by
  -- Both sides are continuous, so by density it suffices to check most Frobenius elements.
  have h_frob : ∀ᶠ x in mostFrobenii E,
      (ha.toAlgebraic k j).avatar (conjGal x.frob) * (ha.toAlgebraic k j).avatar x.frob =
        cyclotomicCharIn (PadicAlgCl p) Ω p x.frob ^ (2 * j - k) := by
    refine eventually_mostFrobenii
      (eventually_notMem_star_notMem p ha.finite_ramification.toFinset) ?_
    intro x ⟨hw, hw_star, hℓ⟩
    have hψ : ψ x.place = 1 := by simpa using hw
    have hψ_star : ψ (star x.place) = 1 := by simpa using hw_star
    exact avatar_conjGal_mul_frob ha k j x hψ hψ_star hℓ
  exact (dense_of_mostFrobenii h_frob).induction (fun _ hg ↦ hg)
    (isClosed_eq (by fun_prop) (by fun_prop)) g

/-- Let `w` be a split place, `A` a place of `Ω`, and `a` a character of `U(1)` whose tame part `ψ`
is trivial at `w̄`. Let `μ` be the avatar of `y ↦ a(y / ȳ) υ(y)^{-k} |y|^{j - k/2}`, with `υ` the
fixed splitting character. Then inertia at `A` acts on `μ` through the label of `ψ w`, the element
of the residue field that names this character (`FiniteGL.charName`) through
`T = faithfulChar (ResField w)`: an element with tame exponent `i` of level `f` at `A` over `w` is
killed by `X - ι (T^i label)`. -/
lemma isLabelledAt_avatar {a : AutChar E} {e : NumberField.InfinitePlace E → ℤ}
    {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} (ha : a.HasWeight e ψ) (k j : ℤ)
    {w : FinPlace E} {A : ClosurePlace} {f : ℕ} (hψ_star : ψ (star w) = 1) (hw : w.IsSplit) :
    let T : MulChar (AlgebraicClosure (ResField w)) ℂ := faithfulChar (ResField w)
    IsLabelledAt A T f (PolyKillsAt ((scalar (Fin 1)).comp (ha.toAlgebraic k j).avatar) A)
      (X - C (charName T (ψ w)).val) := by
  -- Let `s` have tame exponent `y`; it lies in inertia. By
  -- `avatarCompatAt_of_hasPrimitiveRoot5040`, `s` is the Artin image of a local unit `x` and is
  -- killed by `X - C (ιℓ c)`, with `c` the value of the character at `x`. This value is `ψ w` at
  -- the residue of `x`, which `IsTameExponent.pow_apply_charName` expresses by the label.
  intro T s y hy
  have ⟨hA, _, hs, _⟩ := hy
  obtain ⟨-, -, weil⟩ := avatarCompatAt_of_hasPrimitiveRoot5040 (ha.toAlgebraic k j) hA
  obtain ⟨x, hx : Valued.v x.1 = 1, hxs,
      (kills : PolyKillsAt ((scalar (Fin 1)).comp (ha.toAlgebraic k j).avatar) A s
        (X - C (ιℓ ((ha.toAlgebraic k j).val.1 (locIdele w x) : ℂ))))⟩ :=
    weil s 0 bot_le (inv_mem hs)
  have value : ((ha.toAlgebraic k j).val.1 (locIdele w x) : ℂ) =
      (T ^ y) (algebraMap _ (AlgebraicClosure (ResField w)) (charName T (ψ w)).val) := by
    rw [hy.pow_apply_charName _ hx hxs (ψ w)]
    simp [toAlgebraic, ha.baseChange_finPart_locIdele hw hψ_star hx,
      charUnramifiedAt_upsilon w x hx, hx]
  -- The only root of `X - C (charName T (ψ w))` is that name.
  simpa [T, value] using kills

end CharacterAvatars

end GoodTwists.Selmer

namespace GoodTwists.Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer

/-!
## Hypotheses on conjugate self-dual representations for Selmer bounds


`NumberFields.CoeffRing p` are the rings of integers of finite Galois extensions of `ℚ_p`, and
`∀ᶠ O in .atTop` means for all large ones; `NumberFields.ellVal` and `NumberFields.CoeffRing.normLength` are
normalised so that `p` counts one.
-/

section ConjugateSelfDual

open Fintype GaloisRep Set

variable {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {p : ℕ} [ThePrime p] {n : Type} [Fintype n] [DecidableEq n]
  (t : ℕ) (R : GalRep p E n)

/-- `R` is continuous, has non-degenerate trace form, and is conjugate self-dual up to twist,
`R^c ≅ R^∨(1 − t)`. Self-duality is stated on traces: `tr R(g^c) = cyc(g)^{1−t} tr R(g⁻¹)` for all
`g`, where `t = 0` is read as `t = 1`. -/
structure IsConjSelfDual : Prop where
  /-- `R` is continuous. -/
  continuous : Continuous R
  /-- The trace form on the span of the image of `R` is non-degenerate. -/
  nondeg : IsTraceNondeg R
  /-- Conjugate self-duality on traces: `tr R(g^c) = cyc(g)^{1 - t} tr R(g⁻¹)`, where
  `cyclotomicInv` is the inverse of the cyclotomic character `cyc`; `t = 0` is read as `t = 1`. -/
  trace_conj (g : Gal(Ω/E)) :
      (R (conjGal g)).1.trace = cyclotomicInv p E (PadicAlgCl p) g ^ (t - 1) * (R g⁻¹).1.trace

end ConjugateSelfDual

section TwistedLattice

open Fintype GaloisRep Set

variable {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {p : ℕ} [ThePrime p] {n : Type} [Fintype n] [DecidableEq n]
  (ψ : Gal(Ω/E) →* PadicAlgCl p) (R : GalRep p E n)

variable (γ : Gal(Ω/E)) (ζ : intQpBar p)

/-- `u`, `ψ'` and `ζ'` are models over `O` of `R`, `ψ` and `ζ`, and on the twisted lattice `ψ' u`
the element `γ` is the scalar `ζ'`. -/
structure IsTwistedLattice {O : CoeffRing p} (u : Gal(Ω/E) →* Matrix n n O) (ψ' : Gal(Ω/E) →* O)
    (ζ' : ↑O) : Prop where
  /-- `ζ'` is `ζ`. -/
  scalar_eq : ζ'.1 = ζ
  /-- `u` is a lattice in `R`. -/
  isLatticeIn : IsLatticeIn R u
  /-- `ψ'` is `ψ`. -/
  twist_eq (g : Gal(Ω/E)) : ψ' g = ψ g
  /-- `γ` acts on the twisted lattice by the scalar `ζ'`. -/
  apply_eq_smul : twistRep (.id O) ψ' u γ = ζ' • 1
  /-- `ζ' - 1` is a unit. -/
  isUnit_sub_one : IsUnit (ζ' - 1)
  /-- `γ` lies in an inertia group above a place that does not divide `p`. -/
  mem_inertiaAbove : γ ∈ inertiaAbove (placesDividing E p)ᶜ

variable {ψ R γ ζ} in
omit [NumberField.IsCMField E] in
/-- The cyclotomic character is `1` at `γ`, which lies in inertia at a place not above `p`. -/
lemma IsTwistedLattice.cyclotomicChar_eq_one {O : CoeffRing p} {u : Gal(Ω/E) →* Matrix n n O}
    {ψ' : Gal(Ω/E) →* O} {ζ' : ↑O} (h : IsTwistedLattice ψ R γ ζ u ψ' ζ') :
    cyclotomicChar Ω p γ = 1 :=
  cyclotomicChar_eq_one_of_mem_inertiaAbove h.mem_inertiaAbove

/-- Over all large coefficient rings, `R`, `ψ` and `ζ` have models `u`, `ψ'`, `ζ'` on whose twisted
lattice `γ` acts by the scalar `ζ'` (`IsTwistedLattice`). -/
def HasTwistedLattice : Prop :=
  ∀ᶠ O : CoeffRing p in Filter.atTop,
    ∃ (u : Gal(Ω/E) →* Matrix n n O) (ψ' : Gal(Ω/E) →* O) (ζ' : ↑O),
      IsTwistedLattice ψ R γ ζ u ψ' ζ'

end TwistedLattice

section ConjugateSelfDualOfLevel

open GaloisRep Set

variable {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {p : ℕ} [ThePrime p] [PadicIso p] {n : Type} [Fintype n] [DecidableEq n]
  (ramifiedPlaces : Set (FinPlace E)) (t : ℕ) (J : (E →+* ℂ) → Multiset ℤ)
  (S : Set (FinPlace E)) (R : GalRep p E n)

/-- A conjugate self-dual representation of level `S`: `R` satisfies `IsConjSelfDual`, and three
local conditions hold at every place `v` that is outside `S` or is among the places above `p` and `ramifiedPlaces`. -/
structure IsConjSelfDualOfLevel : Prop extends IsConjSelfDual t R where
  /-- At every place `v` off `S`, above `p`, or in `ramifiedPlaces`, and every `A` over `v`: `R` is trivial on
  inertia near `1` (potentially crystalline above `p`), has jumps `J` (`HasJumpsAt R A J`, read
  through the isomorphism fixed by the instance `NumberFields.PadicIso p`), and is unramified (crystalline
  above `p`) if `v` is outside `ramifiedPlaces`. -/
  local_conditions : ∀ v ∉ S \ (placesDividing E p ∪ ramifiedPlaces), ∀ ⦃A : ClosurePlace⦄,
    IsPlaceOver A v →
    IsFiniteTypeAt R A ∧ HasJumpsAt R A J ∧ (v ∉ ramifiedPlaces → GaloisRep.IsGoodAt R A)

end ConjugateSelfDualOfLevel

section RowColumnDefs

open Fintype GaloisRep Set

variable {E : Type} [Field E] [CMFieldWithRoot5040 E] {p : ℕ} [ThePrime p]
  {n : Type} [Fintype n] [DecidableEq n] (ramifiedPlaces : Set (FinPlace E))

/-- The Selmer group of a lattice `ρ` modulo `p ^ m`: the continuous cocycles that are unramified
off the places above `p`, `ramifiedPlaces`, `Q` and `Q̄`, lie in `H¹_f` above `p` and vanish at the given element `γ`. The last
condition singles out one cocycle in each class when `ρ γ - 1` is invertible. -/
noncomputable def selmerCocycles {O : CoeffRing p} (ρ : Gal(Ω/E) →* Matrix n n O)
    (Q : Finset (FinPlace E)) (m : ℕ)
    (γ : Gal(Ω/E)) : Submodule O (Gal(Ω/E) → n → QuotSpan (p ^ m : ↑O)) :=
  selmerModule ρ (placesDividing E p ∪ ramifiedPlaces ∪ .conjClosure Q) (crysRelations ρ)
    (QuotSpan (p ^ m : ↑O)) ⊓ (LinearMap.proj γ).ker

/-- The length of the Selmer group of a lattice `ρ` with coefficients in `Frac(O) / O`: the
continuous cocycles that are unramified off the places above `p`, `ramifiedPlaces`, `Q` and `Q̄`, lie in `H¹_f` above `p` and
vanish at `γ`. -/
noncomputable def crystallineSelmerLength {n : Type} [Fintype n] [DecidableEq n] {O : CoeffRing p}
    (ρ : Gal(Ω/E) →* Matrix n n O) (Q : Finset (FinPlace E)) (γ : Gal(Ω/E)) : ℕ∞ :=
  divisibleSelmerLength ρ (placesDividing E p ∪ ramifiedPlaces ∪ .conjClosure Q)
    (crysRelations ρ ∪ {Finsupp.single γ 1})

/-- Over all large coefficient rings `O` there are models `u`, `ψ'` and `ζ'` of `R`, `ψ` and `ζ`
such that `γ` acts on the twisted lattice `ψ' u` by the scalar `ζ'` (see `IsTwistedLattice`) and the
Selmer group of `ψ' u` with coefficients in `Frac(O) / O` has length at most `sel`, normalised by
`len O / p = 1`. -/
def HasDivisibleSelmerLengthLe {n : Type} [Fintype n] [DecidableEq n]
    (ψ : Gal(Ω/E) →* PadicAlgCl p) (R : GalRep p E n) (Q : Finset (FinPlace E)) (γ : Gal(Ω/E))
    (ζ : intQpBar p) (sel : ENNReal) : Prop :=
  ∀ᶠ O : CoeffRing p in Filter.atTop,
    ∃ (u : Gal(Ω/E) →* Matrix n n O) (ψ' : Gal(Ω/E) →* O) (ζ' : ↑O),
      IsTwistedLattice ψ R γ ζ u ψ' ζ' ∧
      O.normLength (crystallineSelmerLength ramifiedPlaces (twistRep (.id O) ψ' u) Q γ) ≤ sel

/-- Let `ρ` be a matrix representation over `O` of the absolute Galois group of `E`, `Q` a
finite set of places of `E` and `γ` an element of the Galois group. Consider the locally constant
cocycles for `ρ` that are unramified away from the places above `p`, `ramifiedPlaces`, `Q` and `Q̄`, obey
the relations of the crystalline cocycles above `p` (`crysRelations ρ`) and vanish at `γ`. The
module of those with coefficients in `O / p ^ M` (`selmerCocycles`) is at most as long as the module
of those with coefficients in `Frac(O) / O`, whose length is `crystallineSelmerLength`. -/
lemma length_selmerCocycles_le_crystallineSelmerLength {n : Type} [Fintype n] [DecidableEq n]
    {O : CoeffRing p} (ρ : Gal(Ω/E) →* Matrix n n O) (Q : Finset (FinPlace E)) (M : ℕ)
    (γ : Gal(Ω/E)) :
    Module.length O (selmerCocycles ramifiedPlaces ρ Q M γ) ≤ crystallineSelmerLength ramifiedPlaces ρ Q γ := by
  have h_sub : selmerCocycles ramifiedPlaces ρ Q M γ ≤
      selmerModule ρ (placesDividing E p ∪ ramifiedPlaces ∪ .conjClosure Q)
        (crysRelations ρ ∪ {Finsupp.single γ 1}) (QuotSpan (p ^ M : ↑O)) := by
    rintro z ⟨⟨hz_obey, hz_const⟩, hzγ⟩
    refine ⟨mem_obeying.2 ?_, hz_const⟩
    rintro f (hf | hf | rfl)
    · exact mem_obeying.1 hz_obey f (.inl hf)
    · exact mem_obeying.1 hz_obey f (.inr hf)
    · simpa using hzγ
  exact (length_mono h_sub).trans (length_le_divisibleSelmerLength (NeZero.ne _))

variable {ramifiedPlaces} in
/-- A bound for the Selmer group with divisible coefficients comes with a twisted lattice. -/
lemma HasDivisibleSelmerLengthLe.hasTwistedLattice {n : Type} [Fintype n] [DecidableEq n]
    {ψ : Gal(Ω/E) →* PadicAlgCl p} {R : GalRep p E n} {Q : Finset (FinPlace E)} {γ : Gal(Ω/E)}
    {ζ : intQpBar p} {sel : ENNReal} (h : HasDivisibleSelmerLengthLe ramifiedPlaces ψ R Q γ ζ sel) :
    HasTwistedLattice ψ R γ ζ :=
  Filter.Eventually.mono h fun _ ⟨u, ψ', ζ', h_lattice, _⟩ ↦ ⟨u, ψ', ζ', h_lattice⟩

variable {ramifiedPlaces} in
/-- A bound for the Selmer group with divisible coefficients holds for every larger bound. -/
lemma HasDivisibleSelmerLengthLe.mono {n : Type} [Fintype n] [DecidableEq n]
    {ψ : Gal(Ω/E) →* PadicAlgCl p} {R : GalRep p E n} {Q : Finset (FinPlace E)} {γ : Gal(Ω/E)}
    {ζ : intQpBar p} {sel sel' : ENNReal} (h : HasDivisibleSelmerLengthLe ramifiedPlaces ψ R Q γ ζ sel)
    (h_le : sel ≤ sel') : HasDivisibleSelmerLengthLe ramifiedPlaces ψ R Q γ ζ sel' :=
  Filter.Eventually.mono h fun _ ⟨u, ψ', ζ', h_lattice, h_len⟩ ↦
    ⟨u, ψ', ζ', h_lattice, h_len.trans h_le⟩

end RowColumnDefs

section MainSummands

open Fintype GaloisRep Set

variable {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E] [PlaceEmbedding E]
  {p : ℕ} [ThePrime p] [PadicIso p] {n : Type} [Fintype n] [DecidableEq n]

/-- The inverse conjugate of an inertia element at the conjugate place lies in inertia at `A`. -/
lemma conjGal_inv_mem_inertia {E : Type} [Field E] [EmbeddedNumberField E]
    [NumberField.IsCMField E] {A : ClosurePlace} (g : inertiaGroup Gal(Ω/E) (conjPlace A)) :
    conjGal g.val⁻¹ ∈ inertiaGroup Gal(Ω/E) A := by
  simpa only [conjPlace_conjPlace] using conjGal_mem_inertiaGroup_iff.2 (inv_mem g.prop)

open Classical in
/-- Use the tame generator at a chosen place and transport it by inverse conjugation otherwise. -/
noncomputable def levelInertiaGenerator {E : Type} [Field E] [EmbeddedNumberField E]
    [NumberField.IsCMField E] (chosen : FinPlace E → Prop) {v : FinPlace E}
    {A : ClosurePlace} (hA : IsPlaceOver A v) : inertiaGroup Gal(Ω/E) A :=
  if chosen v then hA.tameGenerator else
    ⟨conjGal hA.conjPlace_star.tameGenerator.val⁻¹,
      conjGal_inv_mem_inertia hA.conjPlace_star.tameGenerator⟩

/-- The exponent that kills the tame inertia action for residue cardinality `q` and the given rank. -/
def levelInertiaExponent (q rank : ℕ) : ℕ := q ^ rank.factorial - 1

/-- A main summand: a conjugate self-dual representation of empty level whose jumps satisfy
`IsMainSummandWeights`, with four more conditions. At the places above `p₀ p₁` prime to `p`, a power
prime to the place kills the image of inertia and two determinants have bounded valuation. The image
of a lattice spans all matrices, and it contains a scalar with prescribed cyclotomic character. Some
inertia element acts by a scalar of large order modulo the maximal ideal.
The former name `IsMainSummandLike` referred to the representation properties of a summand that
enters a lift trace. -/
structure IsConjSelfDualWithInertiaBounds (ramifiedPlaces : Set (FinPlace E)) (level : LiftLevel E)
    (chosenGroupOrder : ℕ) (ranks : LiftRankBounds) (weights : LiftWeightSchedule E) (t : ℕ)
    (J : (E →+* ℂ) → Multiset ℤ) (R : GalRep p E n) :
    Prop extends IsConjSelfDualOfLevel ramifiedPlaces t J ∅ R,
  IsMainSummandWeights ranks.r ranks.t ranks.m ranks.k weights.halfGap weights.weight (card n) t J where
  /-- At every `A` over a place `v ∣ p₀ p₁` prime to `p`, put
  `γ = levelInertiaGenerator (· ∈ level.chosenPlaces) hA` and `N = v.q ^ (card n)! - 1`. Then `N` is prime to `v`,
  `R` is trivial on the `N`-th powers of inertia, and
  `det (R γ - 1)` and `det (R (γ^c)⁻¹ - 1)` have valuation at most `card n` times that of
  `chosenGroupOrder`. If `v` is a chosen place, `γ` is the tame generator `hA.tameGenerator`. -/
  inertia_above_M_spec : ∀ v ∈ ramifiedPlaces \ placesDividing E p,
    ∀ ⦃A : ClosurePlace⦄ (hA : IsPlaceOver A v),
    let γ := levelInertiaGenerator (· ∈ level.chosenPlaces) hA
    let N := levelInertiaExponent v.q (card n)
    (v ∈ level.chosenPlaces → γ = hA.tameGenerator) ∧
    A.valuation N.cast = 1 ∧
    (∀ s ∈ inertiaGroup Gal(Ω/E) A, R (s ^ N) = 1) ∧
    ellVal ((R γ).val - 1).det ≤ card n * padicValNat p chosenGroupOrder ∧
    ellVal ((R (conjGal γ.val)⁻¹).val - 1).det ≤ card n * padicValNat p chosenGroupOrder
  /-- For all large coefficient rings `O`, the image of every lattice `u` in `R` spans all matrices
  over `O`. -/
  span_eq_top : ∀ᶠ O : CoeffRing p in Filter.atTop, ∀ u : Gal(Ω/E) →* Matrix n n O,
    IsLatticeIn R u → Submodule.span O (Set.range u) = ⊤
  /-- For all large coefficient rings `O` and every lattice `u` in `R` over `O`, some `g` with
  cyclotomic character `p₀ ^ card n` or `p₁ ^ card n` acts on `u` by a scalar. -/
  exists_scalar_cyclotomicChar : ∀ᶠ O : CoeffRing p in Filter.atTop,
    ∀ u : Gal(Ω/E) →* Matrix n n O, IsLatticeIn R u →
    ∃ (g : Gal(Ω/E)) (i : Fin 2) (α : ↑O),
      (cyclotomicChar Ω p g).val = level.levelPrime i ^ card n ∧ u g = α • 1
  /-- Some inertia element at a place above `p₀` or `p₁` and prime to `p` acts by a scalar `y` such
  that `y ^ (p ^ a * j) - 1` is a unit for all `a` and `1 ≤ j ≤ 4 * card n + 2`. -/
  exists_scalar_inertia :
      ∃ᵉ (γ ∈ inertiaAbove (ramifiedPlaces \ placesDividing E p)) (y : PadicAlgCl p),
        (R γ).val = y • 1 ∧ ∀ᵉ (a : ℕ) (j ∈ Icc 1 (4 * card n + 2)), ‖y ^ (p ^ a * j) - 1‖ = 1

variable {ramifiedPlaces : Set (FinPlace E)} {level : LiftLevel E} {ranks : LiftRankBounds}
  {chosenGroupOrder t : ℕ} {weights : LiftWeightSchedule E} {J : (E →+* ℂ) → Multiset ℤ} {R : GalRep p E n}

/-- Let `R` be a main summand (`IsConjSelfDualWithInertiaBounds`) of rank `card n`. For all large coefficient
rings `O`, the image of every lattice `u` in `R` spans all matrices over `O`, and some `g` with
cyclotomic character `p₀ ^ card n` or `p₁ ^ card n` acts on `u` by a scalar. -/
theorem IsConjSelfDualWithInertiaBounds.eventually_span_eq_top_and_exists_eq_smul_one
    (hR : IsConjSelfDualWithInertiaBounds ramifiedPlaces level chosenGroupOrder ranks weights t J R) :
    ∀ᶠ O : CoeffRing p in Filter.atTop, ∀ u : Gal(Ω/E) →* Matrix n n O, IsLatticeIn R u →
      Submodule.span O (Set.range u) = ⊤ ∧
      ∃ (g : Gal(Ω/E)) (i : Fin 2) (α : ↑O),
        (cyclotomicChar Ω p g).val = level.levelPrime i ^ card n ∧ u g = α • 1 := by
  filter_upwards [hR.span_eq_top, hR.exists_scalar_cyclotomicChar] with O h_span h_scalar u hu
  exact ⟨h_span u hu, h_scalar u hu⟩

end MainSummands

/-!
## The normalising character, lift settings, main summands and representations of a type

Conventions: a label is a polynomial over the residue field at a place of `O.chosenPlace`.

* `GoodTwists.Selmer.normalizingAvatar`, `GoodTwists.Selmer.normalizingAvatar_eq_of_isFrob_inv`,
  `GoodTwists.Selmer.normalisedRep`: the normalising character, its Frobenius values, and the twist of a
  representation by it.
-/

section NormalizedRepresentations

open Polynomial Fintype Set GaloisRep AlgHeckeChar AutChar

variable {E : Type} [Field E] [CMType E] [WeilData E] [EmbeddedNumberField E]
  {p : ℕ} [ThePrime p] [PadicIso p] {r n : Type}
  [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]

/-- The p-adic avatar of the algebraic Hecke character built from the inverse of the character
`O.charW`, with weight `-card r`. Here `card r` is the dimension of the space `W` of `O`. It
normalises the representations attached to forms on `V`, which has dimension `card n`. -/
abbrev normalizingAvatar (O : DescentPair E r n) : Gal(Ω/E) →* (PadicAlgCl p)ˣ :=
  ((HasWeight.inv (μ := O.charW)).toAlgebraic (-card r) 0).avatar

omit [DecidableEq n] in
/-- The value of the normalising character `GoodTwists.Selmer.normalizingAvatar O` at `s` when `s⁻¹` fixes
a place `A` over `w ∤ p` and acts there as the `d`-th power of Frobenius: it is the `d`-th power of
the image under the fixed isomorphism `ιℓ` of the inverse of `O.charW.frobValue r w`, the value at a
uniformiser at `w` of the Hecke character of `W` made from `O.charW`, times `q_w ^ (card r / 2)`. -/
lemma normalizingAvatar_eq_of_isFrob_inv {O : DescentPair E r n} {w : FinPlace E}
    {A : ClosurePlace} (hA : IsPlaceOver A w) (hℓ : ↑p ∉ w.asIdeal) (d : ℕ) {s : Gal(Ω/E)}
    (hs : IsFrob A (w.q ^ d) s⁻¹) :
    normalizingAvatar O s = ιℓ (O.charW.frobValue r w)⁻¹ ^ d := by
  -- `s` is the local Artin symbol of some `z` of valuation `exp (-d)`. Off `p` the avatar at `s` is
  -- `ιℓ` of the character at `z`. The character is unramified, so this is the `d`-th power of its
  -- value at the uniformiser `uniformizer w`, and that value unfolds to `frobValue⁻¹`.
  obtain ⟨z, hz : Valued.v z.val = WithZero.exp (-(d : ℤ)), h_art⟩ :=
    hA.exists_localArtin_eq_of_isFrob_pow hs
  let θ := (HasWeight.inv (μ := O.charW)).toAlgebraic (-card r) 0
  have h_unif : ((θ.val.1 (locIdele w (uniformizer w)) : ℂˣ) : ℂ) = (O.charW.frobValue r w)⁻¹ := by
    -- Both sides are the same product of values of `O.charW`, `υ` and `√q_w`.
    simp [θ, frobValue, AutChar.spaceChar, HasWeight.toAlgebraic]
    ring
  have h_unr : CharUnramifiedAt θ.val.1 w :=
    HasWeight.charUnramifiedAt_toAlgebraic (by simp) (by simp) _ _
  rw [avatar_localArtin _ hA (.inl hℓ) h_art, h_unr.apply_locIdele_eq_zpow z, hz]
  simp [θ, ← h_unif]

variable (O : DescentPair E r n)
  (c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X])

/-- The normalised representation: R twisted by the character `GoodTwists.Selmer.normalizingAvatar`. -/
abbrev normalisedRep (R : Gal(Ω/E) →* GL n (PadicAlgCl p)) : Gal(Ω/E) →* GL n (PadicAlgCl p) :=
  twistByChar (m := n) (normalizingAvatar O) R

/-- The label c_i with its roots multiplied by the element of the residue field that names
(`FiniteGL.charName`) the character `(O.tamePart w)⁻¹`, where `w = O.chosenPlace i`. -/
def scaledTypePoly (i : O.ChosenIndex) : (ResField (O.chosenPlace i))[X] :=
  (c i).scaleRoots
    (charName (faithfulChar (ResField (O.chosenPlace i))) (O.tamePart (O.chosenPlace i))⁻¹).1

open scoped Classical in
/-- The endomorphism of the space of forms given by the action of the group-algebra idempotent
attached to the tuple of labels c. -/
abbrev typeProjection : Module.End ℂ O.FormV := O.groupAlgAction (tupleIdem r c)

end NormalizedRepresentations

section LiftTrace

variable {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {p : ℕ} [ThePrime p] {m n : Type}
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The trace of `u` is `ψ · tr R + ∑_{e < t} cyc⁻¹ ^ e`: on traces, `u` is the sum of the twist
`ψ R` and the first `t` powers of the inverse cyclotomic character. -/
def HasLiftTrace (ψ : Gal(Ω/E) →* PadicAlgCl p) (R : GalRep p E m) (t : ℕ)
    (u : GalRep p E n) : Prop :=
  ∀ g : Gal(Ω/E), (u g).val.trace =
    ψ g * (R g).val.trace + ∑ e ∈ Finset.range t, cyclotomicInv p E (PadicAlgCl p) g ^ e

end LiftTrace

section RepresentationsOfAType

open Polynomial Fintype GaloisRep

variable {E : Type} [Field E] [CMType E] [WeilData E] [EmbeddedNumberField E]
  {p : ℕ} [ThePrime p] [PadicIso p] {r n m : Type}
  [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  (ramifiedPlaces : Set (FinPlace E)) (O : DescentPair E r n) (k : ℕ)
  (J : (E →+* ℂ) → Multiset ℤ)
  (c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X])
  (S : Set (FinPlace E)) (R : GalRep p E m)

/-- A representation of a type: `R` is conjugate self-dual of twist `1 - k`, jumps `J` and level `S`
(`GoodTwists.Selmer.IsConjSelfDualOfLevel`), and inertia at the place `O.chosenPlace i` acts through the
roots of the label `c i`, a polynomial over the residue field. -/
structure IsRepOfType extends IsConjSelfDualOfLevel (n := m) ramifiedPlaces k J S R where
  /-- At each place `A`, an element of inertia over `O.chosenPlace i` is killed by the polynomial
  that `IsLabelledAt` makes from the label `c i` and the tame exponent at level `(card r)!`. -/
  labelled ⦃i : O.ChosenIndex⦄ ⦃A : ClosurePlace⦄ :
      IsLabelledAt A (faithfulChar (ResField (O.chosenPlace i))) (card r).factorial
        (PolyKillsAt R A) (c i)

end RepresentationsOfAType

section LiftSettings

open Fintype Polynomial Set

variable {E : Type} [Field E] [CMType E] [WeilData E] [EmbeddedNumberField E]
  {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]

/-- The ideal of `O.chosenPlace i` contains `levelPrime`. The label `c i` is primitive
of degree `card r` with `card r = maxRank`, or `card r = 1` and `c i = X - 1`. -/
def IsLiftSettingPrimeLabel (levelPrime : ℕ) (maxRank : ℕ) (O : DescentPair E r n)
    (c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]) (i : O.ChosenIndex) : Prop :=
  ↑levelPrime ∈ (O.chosenPlace i).asIdeal ∧
    (card r = maxRank ∧ IsPrimitivePolynomial (card r) (c i) ∨ card r = 1 ∧ c i = X - 1)

/-- The descent pair has the specified level and tame character, and its labels have the
prescribed degree and primitivity. The twist is trivial at each chosen place. -/
structure IsLiftSetting (levelPrime : Fin 2 → ℕ) (chosenPlaces : Set (FinPlace E))
    (tamePart : (w : FinPlace E) → MulChar (ResField w) ℂ) (liftCount maxRank maxString : ℕ)
    (O : DescentPair E r n) (c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X])
    (L : LevelPlaces E) (ψ : (w : FinPlace E) → MulChar (ResField w) ℂ) where
  /-- The specified level supplies the chosen and twist places. -/
  toLevelPlaces_eq : O.toLevelPlaces = L
  /-- The descent pair uses exactly the chosen places. -/
  chosenPlaces_eq : range O.chosenPlace = chosenPlaces
  /-- The tame part of the twist is trivial at the chosen places. -/
  twist_eq_one (w : FinPlace E) (hw : w ∈ chosenPlaces) : ψ w = 1
  /-- The tame part is the product of a power of the given character and the twist. -/
  tameExponent_spec : ∃ j ∈ Icc 1 liftCount, O.tamePart = tamePart ^ (j : ℤ) * ψ
  /-- The source rank and the length of the cyclotomic string are odd. -/
  odd : Odd (card r) ∧ Odd O.rankDiff
  /-- The source rank and the length of the string are bounded by the given ranks. -/
  rank_le : card r ≤ maxRank ∧ O.rankDiff ≤ maxString
  /-- Each local label has degree equal to the source rank. -/
  isLabel (i : O.ChosenIndex) : IsLabel (card r) (c i)
  /-- Over each level prime there is an eligible label. -/
  primeIndex_spec (k : Fin 2) : ∃ i : O.ChosenIndex, IsLiftSettingPrimeLabel (levelPrime k) maxRank O c i
  /-- The scaled local label does not vanish at one. -/
  not_isRoot_scaledTypePoly (i : O.ChosenIndex) : ¬(scaledTypePoly O c i).IsRoot 1

omit [WeilData E] [DecidableEq n] in
/-- Each chosen place of the pair belongs to the specified set. -/
lemma IsLiftSetting.chosenPlace_mem
    {levelPrime : Fin 2 → ℕ} {chosenPlaces : Set (FinPlace E)}
    {tamePart ψ : (w : FinPlace E) → MulChar (ResField w) ℂ} {liftCount maxRank maxString : ℕ}
    {O : DescentPair E r n} {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]}
    {L : LevelPlaces E} (h : IsLiftSetting levelPrime chosenPlaces tamePart liftCount maxRank maxString O c L ψ)
    (i : O.ChosenIndex) : O.chosenPlace i ∈ chosenPlaces := by
  rw [← h.chosenPlaces_eq]
  exact mem_range_self i

end LiftSettings

section MainSummandTraces

open Fintype Polynomial GaloisRep Units

variable {E : Type} [Field E] [CMType E] [WeilData E] [EmbeddedNumberField E]
  {p : ℕ} [ThePrime p] [PadicIso p] {r n : Type}
  [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]

/-- A main summand for the eigensystem `z` gives the traces of lifted eigenforms for every
weight-zero twist of the descent character. The attached representation has the trace of the
twisted summand plus the first `V.rankDiff` powers of the inverse cyclotomic character.
The former name `IsMainSummand` referred to the part of the lift trace contributed by the given
representation. -/
def IsConjSelfDualLiftTraceSummand (ramifiedPlaces : Set (FinPlace E)) (level : LiftLevel E)
    (chosenGroupOrder : ℕ) (ranks : LiftRankBounds) (weights : LiftWeightSchedule E)
    (O : DescentPair E r n)
    (z : FinPlace E → ℕ → ℂ) (R : GalRep p E r) : Prop :=
  (∃ τ : (E →+* ℂ) → Multiset ℤ, IsConjSelfDualWithInertiaBounds ramifiedPlaces level chosenGroupOrder ranks weights O.rankDiff τ R) ∧
  ∀ {ϑ : AutChar E} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (hϑ : ϑ.HasWeight 0 ψ) {V : DescentPair E r n} {y : V.FormV} {H : FinPlace E → ℂ[X]}
    {S : GalRep p E n},
    V.u1Char = O.u1Char * ϑ → V.HasLiftHeckePolynomial y z → IsEigenform y H →
      Attached H S → HasLiftTrace ((coeHom (PadicAlgCl p)).comp (hϑ.inv.toAlgebraic 0 0).avatar)
        R V.rankDiff (normalisedRep V S)

/-- Local conditions for a descent pair and labels at the specified level and rank bounds. -/
abbrev LiftLevel.IsLiftSetting (level : LiftLevel E) (ranks : LiftRankBounds)
    (ω : (w : FinPlace E) → MulChar (ResField w) ℂ)
    (O : DescentPair E r n) (c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X])
    (L : LevelPlaces E) (ψ : (w : FinPlace E) → MulChar (ResField w) ℂ) : Prop :=
  GoodTwists.Selmer.IsLiftSetting level.levelPrime level.chosenPlaces ω ranks.m ranks.r ranks.t O c L ψ

end MainSummandTraces

/-!
## Lift settings and label idempotents

Small facts used with a descent pair `O` (`ThetaLift.DescentPair`) and a tuple `c` of polynomials over the
residue fields at the places `O.chosenPlace i`. The facts hold for any tuple `c`.

* `GoodTwists.Selmer.IsLiftSetting.isSymmetric_typeProjection`,
  `GoodTwists.Selmer.IsLiftSetting.typeProjection_eq_self_of_mem_range`,
  `GoodTwists.Selmer.IsLiftSetting.range_typeProjection_mem_invtSubmodule`: the idempotent
  `typeProjection O c` is self-adjoint and fixes its range. Its range is stable under the Hecke
  polynomials `O.heckePolyOnForms` off the level.
-/

section LabelIdempotents

open Fintype GaloisRep Gf Module.End LinearMap Polynomial

variable {E : Type} [Field E] [CMType E] [WeilData E] [EmbeddedNumberField E]
  {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]
  {O : DescentPair E r n} {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]}

open scoped Classical in
/-- The idempotent `typeProjection O c`, by which the tuple of labels `c` acts on the forms on the
space `V` of the descent pair `O`, is self-adjoint. -/
lemma IsLiftSetting.isSymmetric_typeProjection [DecidableEq n] : (typeProjection O c).IsSymmetric :=
  O.innerAt_groupAlgAction (isCentralProj_tupleIdem c) _

omit [WeilData E] in
open scoped Classical in
/-- The idempotent `typeProjection O c` fixes every form `y` in its range. -/
lemma IsLiftSetting.typeProjection_eq_self_of_mem_range [DecidableEq n] {y : O.FormV}
    (hy : y ∈ (typeProjection O c).range) : typeProjection O c y = y :=
  (LinearMap.IsIdempotentElem.mem_range_iff ((isCentralProj_tupleIdem c).1.map _)).1 hy

omit [WeilData E] in
/-- Let `c` be a tuple of polynomials over the residue fields at the chosen places of the descent
pair `O`, and `typeProjection O c` the idempotent by which the tensor product of their label
idempotents (`FiniteGL.tupleIdem`) acts on the forms on `V`. Let `w` be a split place such that neither
`w` nor its conjugate is among the places of `O`. For every complex number `x`, the range of
`typeProjection O c` is stable under the Hecke polynomial at `w` evaluated at `x`, the operator
`∑_{i ≤ card n} (-x) ^ i q ^ (i (i - 1) / 2) T_{w,i}`, with `q` the norm of `w` and `T_{w,i}` the
Hecke operators at `w`. -/
lemma IsLiftSetting.range_typeProjection_mem_invtSubmodule {O : DescentPair E r n}
    {c : (i : O.ChosenIndex) → Polynomial (ResField (O.chosenPlace i))} [DecidableEq n]
    {w : FinPlace E} (hw : star w ≠ w) (hw_places : w ∉ O.places.conjClosure) (x : ℂ) :
    (typeProjection O c).range ∈ (O.heckePolyOnForms hw hw_places x).invtSubmodule := by
  -- It suffices that the action of each group element `g` on forms commutes with the Hecke
  -- polynomial. Up to a scalar it is translation by an element that is trivial at `w` and `star w`;
  -- this commutes with the translations by elements `u` supported there, which is enough by
  -- `map_heckePolyOp`.
  refine O.range_groupAlgAction_mem_invtSubmodule fun g ↦ LinearMap.ext fun y ↦ Subtype.ext ?_
  have h_off : ↑(liftResidue (firstBlockHom O.toLevelPlaces O.incl g)) ∈ trivialOn n {w} := by
    grind [liftResidue, mem_trivialOn, mem_supportedOn]
  have h_comm (u : Gf E n) (hu : u ∈ supportedOn n {w}) :
      Commute u ↑(liftResidue (firstBlockHom O.toLevelPlaces O.incl g)) :=
    commute_supportedOn_trivialOn hu h_off
  -- The action of `g` is a scalar multiple of this translation, so both pass through the operator.
  refine (map_smul ..).trans (congrArg _ (map_heckePolyOp (algFormRep _ _ _) x fun u hu ↦ ?_).symm)
  rw [← mul_apply, ← (h_comm u hu).map, mul_apply]

end LabelIdempotents

end GoodTwists.Selmer

end
