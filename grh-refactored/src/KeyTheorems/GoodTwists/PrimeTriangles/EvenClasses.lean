module

public import GaloisRepresentations.Selmer.ClassField.SelmerConditions.TameSelmerCocycles
public import NumberTheory.NumberFields.General.NumberTheory.PadicLimitsValuation
public import KeyTheorems.GoodTwists.Selmer.AuxiliaryTwists

/-!
# Even classes and auxiliary places for Selmer cocycles

The file concerns cocycles of `Gal(Ω/E)` in the twists `O/p^ν(-e)`. Here `Ω` is the algebraic
closure of `ℚ`, `E ⊆ Ω` is a CM field containing the `5040`-th roots of unity
(`Selmer.CMFieldWithRoot5040`), and `O` is the ring of integers of a finite Galois extension of `ℚ_p`
(`NumberFields.CoeffRing`). Further, `cyc` is the `p`-adic cyclotomic character (`NumberFields.cyclotomicChar`),
`cyc mod N` is the one modulo `N` (`NumberFields.cyclotomicCharMod`), and `g^c = conjGal g` is the conjugate
of `g` by the chosen complex conjugation. The reciprocity law for even classes is in
`GoodTwists.FirstOrder.KummerMaps`.

## Main definitions and results

* `GoodTwists.Selmer.evenClasses`: the even classes, that is the cocycles unramified off `p` and a set of
  places and its conjugate that are invariant under `g ↦ g^c` and zero on the kernel of
  `cyclotomicChar` in the decomposition groups above `p`.
* `GoodTwists.Selmer.IsTameGeneratorFamily`: places `w j` off `p`, tame generators `τ j`, and `φ j` fixing
  `μ_{p^ν}`; `GoodTwists.Selmer.withConjInv f` doubles a family by the `(f j ^ c)⁻¹`, which serve the
  conjugate places.
* `GoodTwists.Selmer.IsPrimeTriangle`: an even class that kills the earlier elements `τ i`, and `φ i` of
  the same exponent, is killed at `τ j` up to a bounded power of `p`.
* `GoodTwists.Selmer.IsAuxTwist`: an auxiliary set of places with an anticyclotomic character whose values
  at tame generators are not too close to `1`.
* `GoodTwists.Selmer.IsTameGeneratorFamily.mem_selmerModule_of_tame_eq_zero`: killing the doubled tame
  generators removes the ramification at the places `w j` and their conjugates.
* `GoodTwists.Selmer.eq_zero_of_forall_mem_Z1_of_mem_evenClasses`: to show that an element `b` of
  `O / p ^ ν` vanishes, given an even class `c`, it is enough to test `b` with the additive maps `u`
  to `ℤ/p ^ ν` for which `u ∘ c` is a cocycle of the twist `-e`; in fact every `u` has this
  property.

Notions from other files:
* `Selmer.selmerModule ρ S L B`: the locally constant cocycles of `ρ` with values in `B` that
  are unramified outside `S` and satisfy the relations `L`.
* `Selmer.tateTwist p E O e`: the character `cyclotomicInv p E O ^ e` as `1 × 1` matrices, where
  `cyclotomicInv` is `cyc⁻¹` with values in `O`.
* `Selmer.shaLocalSet p E 1`: the elements of decomposition groups above `p` with `cyc = 1`.
* `ClassField.Z1` and `ClassField.charRep`: the continuous cocycles of a representation, and the representation
  given by scalars through a character.

## Relation to the literature

Source: new. Even classes, auxiliary places and prime triangles for Selmer cocycles, defined for
this proof.
-/

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields Selmer ThetaFunction UnitaryGroups

@[expose] public section


open Rows

open GoodTwists

namespace GoodTwists.Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer

open PadicInt

variable {p : ℕ} [ThePrime p] {E J : Type} [Field E] [CMFieldWithRoot5040 E]

/-- The even classes of exponent `e` for a set `S` of places: the locally constant cocycles
`c : Gal(Ω/E) → O/p^ν(-e)` (values indexed by `Unit`) that are unramified outside the places above
`p`, `S` and its conjugate, satisfy `c (conjGal g) = c g` (where `conjGal g` is the conjugate of `g`
by complex conjugation), and vanish on the elements with trivial cyclotomic character of the
decomposition groups above `p` (`shaLocalSet p E 1`). -/
def evenClasses (O : CoeffRing p) (S : Set (FinPlace E)) (ν : ℕ) (e : ℕ) :
    Set (Gal(Ω/E) → Unit → QuotSpan ((p : (O : Subalgebra ℤ_[p] (PadicAlgCl p))) ^ ν)) :=
  {c ∈ selmerModule (tateTwist p E O e) (placesDividing E p ∪ Set.conjClosure S) ∅
    (QuotSpan (p ^ ν : ↑O)) |
    (∀ g : Gal(Ω/E), c (conjGal g) = c g) ∧ ∀ g ∈ shaLocalSet p E 1, c g = 0}

/-- The family indexed by two copies `J × Bool` of `J`, with value `τ j` at `(j, true)` and
`(conjGal (τ j))⁻¹` at `(j, false)`. The abbreviation keeps both evaluations computational. -/
noncomputable abbrev withConjInv (τ : J → Gal(Ω/E)) (k : J × Bool) : Gal(Ω/E) :=
  idOrConjInv k.2 (τ k.1)

/-- The `true` side gives the original element. -/
lemma withConjInv_true (τ : J → Gal(Ω/E)) (j : J) : withConjInv τ (j, true) = τ j := rfl

/-- The `false` side gives the inverse of the conjugate element. -/
lemma withConjInv_false (τ : J → Gal(Ω/E)) (j : J) :
    withConjInv τ (j, false) = (conjGal (τ j))⁻¹ := rfl

/-- A finite set of cyclotomic-kernel elements that, together with `a`, detects Selmer
cocycles unramified off `p`, with a Frobenius reading of the even classes at each point. -/
def IsTameFrobeniusTestSet (ν : ℕ) (φ : J → Gal(Ω/E)) (a : Gal(Ω/E))
    [LinearOrder J] [Fintype J] (t : ℕ) (ty : J →o {e : Fin t // 0 < (e : ℕ)})
    (h c : ℕ) (s : Finset Gal(Ω/E)) : Prop :=
    (∀ g ∈ s, cyclotomicChar Ω p g = 1) ∧
    (Fintype.card J + (s.card + 1)) * h ≤ c ∧
    (∀ (O : CoeffRing p) (e : ℕ),
      ∀ z ∈ selmerModule (tateTwist p E O e) (placesDividing E p) ∅ (QuotSpan (p ^ ν : ↑O)),
      z a = 0 → (∀ g ∈ s, z g = 0) → z = 0) ∧
    ∀ e : {e : Fin t // 0 < (e : ℕ)}, ∀ g ∈ s, ∃ j : J, ty j = e ∧
      ∀ O : CoeffRing p, ∀ z ∈ evenClasses O ∅ ν e, z (φ j) = 2 • z g

/-- A triangle of primes: places `w j` off `p`, with elements `τ j` and `φ j`, indexed by a finite
linear order `J`. The place `w j` serves the exponent `ty j`, where `0 < ty j < t` and `ty` is
monotone, and `a` is a fixed element of `Gal(Ω/E)`. In the application `a` generates this group
modulo the kernel of the cyclotomic character, and `φ j` is a Frobenius element at the place of the
tame generator `τ j`.
* `exists_test_points`: a finite set `s` of elements with trivial cyclotomic character, with
`(#J + #s + 1) * h ≤ c`, detects together with `a` the cocycles unramified off `p`; for each
exponent and each `g` in `s`, the even classes unramified off `p` take at some `φ j` of that
exponent twice their value at `g`.
* `prod_dvd`: the element `a` separates the powers `u ^ e`, `e < t`, of
`u = cyclotomicChar Ω p a⁻¹`, up to `p ^ h`. -/
structure IsPrimeTriangle (ν : ℕ) (w : J → FinPlace E) (τ φ : J → Gal(Ω/E)) (a : Gal(Ω/E))
    [LinearOrder J] [Fintype J] (t : ℕ) (ty : J →o {e : Fin t // 0 < (e : ℕ)}) (h c : ℕ) :
    Prop where
  /-- The `w j` are places off `p` with tame generators `τ j`, and the `φ j` fix the `p ^ ν`-th
  roots of unity (`GoodTwists.Selmer.IsTameGeneratorFamily`). -/
  isTameGeneratorFamily : IsTameGeneratorFamily ν w τ φ
  /-- There is a finite set `s` of test points with trivial cyclotomic character and
  `(#J + (#s + 1)) h ≤ c`. A locally constant cocycle in `O/p^ν(-e)` unramified off `p` that
  vanishes at `a` and on `s` is zero, for all `O` and `e`. For each exponent `e` and each `g` in `s`
  there is a `j` of exponent `e` with `z (φ j) = 2 z(g)` for all even classes `z` unramified off
  `p`. -/
  exists_test_points : ∃ s : Finset Gal(Ω/E), IsTameFrobeniusTestSet ν φ a t ty h c s
  /-- For `e < t` and `u = cyclotomicChar Ω p a⁻¹`, the product in `ℤ_[p]` of `u ^ e - u ^ k` over
  `k < t`, `k ≠ e`, divides `p ^ h`. -/
  prod_dvd (e : Fin t) :
    ∏ k ∈ ({e}ᶜ : Finset (Fin t)),
      ((cyclotomicChar Ω p a⁻¹ ^ (e : ℕ)).val - (cyclotomicChar Ω p a⁻¹ ^ (k : ℕ)).val) ∣ p ^ h
  /-- If an even class `z` of exponent `ty j` for the places `w` kills `τ i` for all `i < j`, and
  `φ i` for the `i < j` with the same exponent as `j`, then `p ^ h` kills `z (τ j)`. -/
  pow_smul_eq_zero (O : CoeffRing p) (j : J) : ∀ z ∈ evenClasses O (Set.range w) ν (ty j),
    (∀ i < j, z (τ i) = 0 ∧ (ty i = ty j → z (φ i) = 0)) → p ^ h • z (τ j) = 0
  /-- For `0 < e < t`, the element `4 (cyclotomicInv p E O a ^ e - 1)²` of `O` divides `p ^ h`. -/
  four_mul_sq_dvd (O : CoeffRing p) (e : {e : Fin t // 0 < (e : ℕ)}) :
    4 * (cyclotomicInv p E O a ^ (e : ℕ) - 1) ^ 2 ∣ (p ^ h : ↑O)

/-- Increasing the budget preserves the test set and all the prime relations. -/
lemma IsPrimeTriangle.mono_cost {ν : ℕ} {w : J → FinPlace E} {τ φ : J → Gal(Ω/E)}
    {a : Gal(Ω/E)} [LinearOrder J] [Fintype J] {t : ℕ}
    {ty : J →o {e : Fin t // 0 < (e : ℕ)}} {h c c₂ : ℕ}
    (h_tri : IsPrimeTriangle ν w τ φ a t ty h c) (h_le : c ≤ c₂) :
    IsPrimeTriangle ν w τ φ a t ty h c₂ := by
  obtain ⟨s, hs_ker, hs_cost, hs_detect, hs_read⟩ := h_tri.exists_test_points
  exact ⟨h_tri.isTameGeneratorFamily, ⟨s, hs_ker, hs_cost.trans h_le, hs_detect, hs_read⟩,
    h_tri.prod_dvd, h_tri.pow_smul_eq_zero, h_tri.four_mul_sq_dvd⟩

/-- Let `p` be a prime and `E` a CM field, embedded in the algebraic closure `Ω` of `ℚ`, that
contains the `5040`-th roots of unity. The value of the `p`-adic cyclotomic character at any element
`a` of `Gal(Ω/E)` is congruent to `1` modulo `4` in `ℤ_[p]`. -/
lemma four_dvd_cyclotomicChar_sub_one {p : ℕ} [ThePrime p] {E : Type} [Field E]
    [CMFieldWithRoot5040 E] (a : Gal(Ω/E)) :
    (2 ^ 2 : ℤ_[p]) ∣ (cyclotomicChar Ω p a).val - 1 := by
  obtain rfl | h_odd := (Fact.out : p.Prime).eq_two_or_odd'
  · -- `E` contains a primitive `5040`-th root of unity, which `a` fixes, and `4 ∣ 5040`.
    obtain ⟨ζ, hζ⟩ := HasPrimitiveRoot5040.exists_primitive_root (E := E)
    have h_fix : (cyclotomicCharMod Ω 5040 a).1 = (1 : ℕ) :=
      cyclotomicCharMod_eq_of_isPrimitiveRoot (hζ.map_of_injective (algebraMap E Ω).injective)
        (by simp)
    exact (pow_dvd_cyclotomicChar_sub_iff 2).2 (cyclotomicCharMod_eq_of_dvd (by norm_num) h_fix)
  · -- For odd `p`, `2` is a unit of `ℤ_[p]`.
    have h_unit : IsUnit ((2 : ℕ) : ℤ_[p]) :=
      isUnit_iff.2 (norm_natCast_eq_one_iff.2 (Nat.coprime_two_right.2 h_odd))
    exact (h_unit.pow 2).dvd

/-- The Tate twist `cyc^(-e)` with values in a `ℤ_[p]`-algebra `Λ` is trivial on the kernel of the
`p`-adic cyclotomic character `cyc`. -/
lemma tateTwist_eq_one_of_cyclotomicChar_eq_one {p : ℕ} [ThePrime p] {E Λ : Type} [Field E]
    [CMFieldWithRoot5040 E] [CommRing Λ] {e : ℕ} [Algebra ℤ_[p] Λ] {g : Gal(Ω/E)}
    (hg : cyclotomicChar Ω p g = 1) : tateTwist p E Λ e g = 1 := by
  simp [tateTwist, cyclotomicInv, hg]

/-- Let the places `w j` of `E` be off `p`, each `τ j` a generator of tame inertia at `w j`, and
each `φ j` an element fixing the `p ^ ν`-th roots of unity (`hw`). Then the inverse `p`-adic
cyclotomic character with values in `O` is trivial on `withConjInv τ`, and all its powers are
congruent to `1` modulo `p ^ ν` on `withConjInv φ`. -/
lemma IsTameGeneratorFamily.cyclotomicInv_withConjInv_eq_one_and_dvd {p : ℕ} [ThePrime p]
    {E J : Type} [Field E] [CMFieldWithRoot5040 E] {ν : ℕ} {w : J → FinPlace E} {τ φ : J → Gal(Ω/E)}
    (hw : IsTameGeneratorFamily ν w τ φ) (O : CoeffRing p) (k : J × Bool) :
    cyclotomicInv p E O (withConjInv τ k) = 1 ∧
    ∀ e : ℕ, (p ^ ν : ↑O) ∣ cyclotomicInv p E O (withConjInv φ k) ^ e - 1 := by
  -- The cyclotomic character is invariant under `conjGal`, so only `τ j` and `φ j` matter.
  obtain ⟨j, b⟩ := k
  obtain ⟨h_off, h_fix, A, hA, hτ⟩ := hw j
  refine ⟨?_, fun e ↦ ?_⟩
  · -- `τ j` lies in an inertia group at `w j`, which is not above `p`.
    have h_cyc_τ : cyclotomicChar Ω p (τ j) = 1 := by
      rw [← hτ]
      exact cyclotomicChar_eq_one_of_mem_inertiaAbove ⟨w j, h_off, A, hA, hA.tameGenerator.2⟩
    cases b with
    | false => simp [withConjInv_false, cyclotomicInv, h_cyc_τ]
    | true => simp [withConjInv_true, cyclotomicInv, h_cyc_τ]
  · -- `φ j` fixes the roots of unity of order `p ^ ν`.
    have h_mod : (cyclotomicCharMod Ω (p ^ ν) ((withConjInv φ (j, b))⁻¹ ^ e)).1 = (1 : ℕ) := by
      cases b with
      | false => simp_all [withConjInv_false, cyclotomicCharMod_prime_pow_eq]
      | true => simp_all [withConjInv_true, cyclotomicCharMod_prime_pow_eq]
    have h_dvd : (p : ℤ_[p]) ^ ν ∣ (cyclotomicChar Ω p ((withConjInv φ (j, b))⁻¹ ^ e)).val - (1 : ℕ) :=
      (pow_dvd_cyclotomicChar_sub_iff ν).2 h_mod
    simpa [cyclotomicInv] using map_dvd (algebraMap ℤ_[p] O) h_dvd

/-- Under the ramification hypotheses below, vanishing of `c (withConjInv τ i)` for every `i`
implies `c ∈ selmerModule ρ S L (QuotSpan (p ^ e))`.

Here `e` is the exponent of the coefficient modulus, and `ν` in `IsTameGeneratorFamily ν w τ φ`
is the exponent in the cyclotomic condition on `φ`. Let `E` be a CM field in the algebraic
closure `Ω` of `ℚ`, let the places `w j` be off the prime `p`, with generators `τ j` of tame inertia
(`hw`), and let the representation `ρ` over `Λ` be trivial on those elements of inertia groups off
`S` that have trivial `p`-adic cyclotomic character. The Selmer module `selmerModule ρ T L B`
consists of the locally constant cocycles `c` of `ρ` with values in `B ^ n` that are unramified off
`T` and obey the linear relations `∑ g, r g • c g = 0` for `r` in `L`. Let `c` be such a cocycle
modulo `p ^ e`, where `T` is contained in the union of `S`, the `w j` and their complex conjugates.
The arguments `withConjInv τ i` run over `τ j` and `(conjGal (τ j))⁻¹`, with `conjGal` denoting
conjugation by complex conjugation. -/
lemma IsTameGeneratorFamily.mem_selmerModule_of_tame_eq_zero {p : ℕ} [ThePrime p] {E Λ J : Type}
    [Field E] [CMFieldWithRoot5040 E] [CommRing Λ] {e ν : ℕ} {w : J → FinPlace E}
    {τ φ : J → Gal(Ω/E)} (hw : IsTameGeneratorFamily ν w τ φ) {n : Type} [Fintype n]
    [DecidableEq n] {ρ : Gal(Ω/E) →* Matrix n n Λ}
    {c : Gal(Ω/E) → n → QuotSpan ((p : Λ) ^ e)} {S T : Set (FinPlace E)}
    {L : Set (Gal(Ω/E) →₀ Matrix n n Λ)} (hc : c ∈ selmerModule ρ T L (QuotSpan (p ^ e : Λ)))
    (hτ_zero : ∀ i : J × Bool, c (withConjInv τ i) = 0)
    (hT : T ⊆ S ∪ Set.conjClosure (Set.range w))
    (hρ_inertia_cyc_ker : ∀ g ∈ inertiaAbove Sᶜ, cyclotomicChar Ω p g = 1 → ρ g = 1) :
    c ∈ selmerModule ρ S L (QuotSpan (p ^ e : Λ)) := by
  -- Only the places `v = w j` and `v = star (w j)` off `S` have to be removed.
  refine mem_selmerModule_of_eq_zero_on_inertiaAbove hc Set.Subset.rfl fun v hv ↦ ?_
  have hv_new : v ∈ Set.conjClosure (Set.range w) := (hT hv.1).resolve_left hv.2
  obtain ⟨j, hvj⟩ : ∃ j : J, v = w j ∨ v = star (w j) := by grind [star_star]
  obtain ⟨h_off, -, A, hA, hτ⟩ := hw j
  -- Such a place is not above `p` (`star_mem_placesDividing`), so the cyclotomic character and
  -- hence `ρ` are unramified there.
  have hv_off : v ∉ placesDividing E p := by grind
  have h_unram : ∀ g ∈ inertiaAbove {v}, ρ g = 1 := by
    rintro g ⟨v', rfl, B, hB, hgB⟩
    exact hρ_inertia_cyc_ker g ⟨v', hv.2, B, hB, hgB⟩
      (cyclotomicChar_eq_one_of_mem_inertiaAbove ⟨v', hv_off, B, hB, hgB⟩)
  -- By `conjSideDetects_spec`, for one of the two elements `withConjInv τ (j, b)` a cocycle
  -- that kills it vanishes on inertia above `v`; and `c` kills both.
  have h_torsion : ∀ x : QuotSpan (p ^ e : Λ), p ^ e • x = 0 := nsmul_quot_eq_zero dvd_rfl
  classical
  let b := conjDetectionSide (w j) v
  obtain ⟨-, h_side⟩ := conjSideDetects_spec h_torsion hA h_off h_unram hvj
  rw [hτ] at h_side
  exact (h_side c hc (hτ_zero (j, b))).1

end GoodTwists.Selmer

/-! ## Detecting even classes modulo p^ν -/

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer in
/-- An additive map to `ℤ/p^ν` carries a Tate-twisted Selmer cocycle to a continuous
cocycle for the cyclotomic character modulo `p ^ ν`. -/
lemma GoodTwists.Selmer.comp_mem_Z1_of_mem_selmerModule {p : ℕ} [ThePrime p] {E : Type}
    [Field E] [CMFieldWithRoot5040 E] {O : CoeffRing p} {S : Set (FinPlace E)} {ν e : ℕ}
    {c : Gal(Ω/E) → Unit → QuotSpan ((p : (O : Subalgebra ℤ_[p] (PadicAlgCl p))) ^ ν)}
    (hc : c ∈ selmerModule (tateTwist p E O e) S ∅ (QuotSpan (p ^ ν : ↑O)))
    (u : (Unit → QuotSpan ((p : (O : Subalgebra ℤ_[p] (PadicAlgCl p))) ^ ν)) →+ ZMod (p ^ ν)) :
    (fun g : Gal(Ω/E) ↦ u (c g)) ∈ Z1 (charRep (ZMod (p ^ ν)) (cyclotomicCharMod Ω (p ^ ν) ^ e)⁻¹) := by
  obtain ⟨h_cocycle, -, -, h_const⟩ := mem_selmerModule_iff.1 hc
  refine ⟨(IsLocallyConstant.comp h_const u).continuous, fun g g' ↦ ?_⟩
  -- The `p`-adic character acts on `ℤ/p ^ ν` through the one modulo `p ^ ν`; both are taken
  -- at `g⁻¹ ^ e`.
  have h_twist : u ((cyclotomicChar Ω p g⁻¹).val ^ e • c g') =
      (cyclotomicCharMod Ω (p ^ ν) (g ^ e)⁻¹).val * u (c g') := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, inv_pow,
      map_cyclotomicChar_smul u ν (fun y ↦ by simp [CharP.cast_eq_zero]), nsmul_eq_mul,
      ZMod.natCast_zmod_val]
  simpa [h_cocycle, tateTwist, cyclotomicInv, charRep, ← map_pow, ← map_inv, -map_smul] using
    h_twist

open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer in
/-- Let `c` be an even class of exponent `e`: a locally constant cocycle of `Gal(Ω/E)` in
`O / p ^ ν` for the `-e`-th power of the cyclotomic character, unramified outside `p`, `S` and their
conjugates, invariant under conjugation by complex conjugation, and zero on the kernel of the
cyclotomic character in the decomposition groups above `p`. If an element `b` of `O / p ^ ν` is
killed by every additive map `u` to `ℤ/p ^ ν` for which `u ∘ c` is a continuous cocycle (`ClassField.Z1`)
for the `-e`-th power of the cyclotomic character modulo `p ^ ν`, then `b = 0`. -/
lemma GoodTwists.Selmer.eq_zero_of_forall_mem_Z1_of_mem_evenClasses {p : ℕ} [ThePrime p] {E : Type}
    [Field E] [CMFieldWithRoot5040 E] {O : CoeffRing p} {S : Set (FinPlace E)} {ν e : ℕ}
    {b : Unit → QuotSpan ((p : (O : Subalgebra ℤ_[p] (PadicAlgCl p))) ^ ν)}
    {c : Gal(Ω/E) → Unit → QuotSpan ((p : (O : Subalgebra ℤ_[p] (PadicAlgCl p))) ^ ν)}
    (hc : c ∈ evenClasses (E := E) O S ν e)
    (h_hom_zero : ∀ u : (Unit → QuotSpan ((p : (O : Subalgebra ℤ_[p] (PadicAlgCl p))) ^ ν)) →+
        ZMod (p ^ ν),
      (fun g : Gal(Ω/E) ↦ u (c g)) ∈
          Z1 (charRep (ZMod (p ^ ν)) (cyclotomicCharMod Ω (p ^ ν) ^ e)⁻¹) →
        u b = 0) :
    b = 0 := by
  -- Characters with values in `ℚ/ℤ` separate points, and on an `p ^ ν`-torsion group each of them
  -- factors through `ℤ/p ^ ν`. So it is enough that `u b = 0` for all `u` to `ℤ/p ^ ν`.
  have h_torsion (x : Unit → QuotSpan (p ^ ν : ↑O)) : p ^ ν • x = 0 :=
    funext fun j ↦ nsmul_quot_eq_zero dvd_rfl (x j)
  refine QZ.eq_zero_of_forall_hom_eq_zero fun v ↦ ?_
  obtain ⟨u, rfl⟩ := (QZ.bijective_ofZMod_comp h_torsion).2 v
  have hu : u b = 0 := h_hom_zero u (GoodTwists.Selmer.comp_mem_Z1_of_mem_selmerModule hc.1 u)
  simp [hu]
