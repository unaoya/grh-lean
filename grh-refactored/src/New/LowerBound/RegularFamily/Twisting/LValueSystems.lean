module

public import AutomorphicTheory.ThetaLift.Chains.TameCharacterMeasures
public import New.LowerBound.RegularFamily.Twisting.ClassSums
public import KeyTheorems.GoodTwists.Selmer.StickelbergerSystems
public import New.ThetaLift.PairLifts.AlgebraicPart
public import New.ThetaLift.PairLifts.AlgebraicPartIntegrality

/-!
# The Stickelberger systems of the L-values

The integral measure of a ramified pair is mapped to the group rings of the class groups `Cl_Q`. Its
Euler factors give the norm relation, and its values at twists give the ratios of `L`-values. In
this file `ϑ` is the character of the system, `τ` a tame character and `ξ` a twist.

* `ClassField.CriticalPair.stickelbergerChar`: the character `ϑ` of the system.
* `New.Selmer.exists_stickelbergerSystem_β_le_and_norm_eq`: the system of a ramified pair and a
  sign.

Notions from other files:
* `GoodTwists.Selmer.StickelbergerSystem`: elements `Θ_Q` of the group rings of the class groups `Cl_Q`
  with a norm relation. Its number `β` is `v(1(Θ_∅)) + ∑_e 2 v(ϑ(g) - 1)`, over the exponents `e`,
  where `g` is the Galois element of the system and `v` is `ellVal`, the `p`-adic valuation
  truncated below at `0`.
* `badPlaces D.E (p * (D.M * D.N))`: for the data `D` (a number field `E` and primes `p₀`, `p₁`, `N`), the finite
  set of places of `E` dividing `p p₀ p₁ N`. A modulus is auxiliary if its places have prime norm
  and it is disjoint from this set, from the conjugate of this set and from its own conjugate.
* `New.Data.CriticalPair.ratio`: the ratio |L(z, (ντ^δ)⁻¹)| / |L(z, ν⁻¹)| for a tame character τ and
  a sign δ. Both L-functions omit the Euler factors at the chosen places and their conjugates; the
  numerator also omits those at the places of the modulus of τ and their conjugates.
* `CyclotomicTower.IsFromU1`: a Galois character `ψ` is a character for `Q` if `ψ(Art x) = η(x / x̄)` for an
  idele class character `η` of modulus `Q` that is trivial at the places over `p`.
* `ClassField.CriticalPair.IsTwistMeasure`: values, one for each tame character, that are an integral
  measure, take Euler factors when a place is added and give powers of the ratio at twists.

## Relation to the literature

See `New.GoodTwists.Twisting.TwistingTheorem` for related work.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open New Finset WeilData HeckeChar Data AlgHeckeChar AutChar HasWeight Unitary
open scoped NumberField

namespace ClassField.CriticalPair

open Fintype LevelPlaces ThetaLift.LValueData NumberField

/-- The denominator-cleared algebraic parts at common chosen places interpolate
the partial critical values with one nonzero factor. They are nonnegative and
form integral measures on twists of fixed modulus. -/
lemma integralAlgebraicPartAtLevel_measure_spec
    {P : Parameters} {s modulus pointUpper : ℕ} {weightUpper : ℝ}
    {I n : Type} [Fintype I] [Fintype n] [DecidableEq n]
    {allowed : Set (FinPlace (P.E s))} {pair : CriticalPair (P.E s) allowed pointUpper weightUpper}
    (H : pair.HasLiftRank n) (chosen : I → FinPlace (P.E s))
    (h_chosen : Set.range chosen = allowed)
    (h_apart : ∀ ϑ : ClassField.TameChar (P.E s) modulus,
      IsConjApart (Sum.elim chosen (Subtype.val : ↥ϑ.Q → FinPlace (P.E s))))
    (π : ℂ) (h_π : π ≠ 0) (M A : ℕ) [NeZero M] [NeZero A]
    (h_mod : ∀ ϑ : ClassField.TameChar (P.E s) modulus,
      ((ϑ.normQ * M : ℕ) : 𝓞 (P.E s)) ∈
        ((LevelPlaces.ofFamilyAndFinset chosen ϑ.Q (h_apart ϑ)).levelModulus 1).ideal)
    (h_source : ∀ g : Gf (P.E s) Unit, classAut stdRatPoints (levelOf (n := Unit) chosen ⊥) g = ⊥)
    (h_stab : ∀ K ≤ stdLevel (P.E s) n, ∀ g : Gf (P.E s) n,
      Nat.card (classAut stdRatPoints K g) ∣ A)
    (h_π_int : ∀ (p : ℕ) [Fact p.Prime], ∀ j : PadicPlace p, ‖j.ιₚ (star π)‖ ≤ 1) :
    let unram (ϑ : ClassField.TameChar (P.E s) modulus) :=
      pair.mul_tamePart_eq_one_of_subset ϑ (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q (h_apart ϑ))
        h_chosen.symm.subset (fun w hw ↦ ⟨⟨w, hw⟩, rfl⟩)
    let F (ϑ : ClassField.TameChar (P.E s) modulus) :=
      pair.integralAlgebraicPartAtLevel H ϑ (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q (h_apart ϑ))
        (unram ϑ) π M (Core.numInfPlaces (P.E s)) A
    pair.IsIntegralLValueMeasure F := by
  intro unram F
  let X (ϑ : ClassField.TameChar (P.E s) modulus) :=
    ClassField.CriticalPair.lValueData H ϑ (LevelPlaces.ofFamilyAndFinset chosen ϑ.Q (h_apart ϑ)) (unram ϑ)
  let denom := pair.liftDenominator M (Core.numInfPlaces (P.E s)) P.d
  have h_unram (ϑ : ClassField.TameChar (P.E s) modulus) (w : FinPlace (P.E s))
      (hw : w ∉ Set.range chosen ∪ ↑ϑ.Q) : pair.tamePart w * ϑ.tamePart w = 1 :=
    unram ϑ w (by simpa [LevelPlaces.ofFamilyAndFinset] using hw)
  have h_interp := ClassField.CriticalPair.integralLiftNormFactorAt_spec (P := P) (s := s)
    H chosen h_apart h_unram π M
    (Core.numInfPlaces (P.E s)) A (pair.liftNormalization_ne_zero h_π (card n))
    (pair.cast_groupOrder_mul_liftDenominator_sq_ne_zero M (Core.numInfPlaces (P.E s)) P.d A)
  refine ⟨⟨_, h_interp.1, fun ϑ ↦ ?_⟩, fun ϑ ↦ ?_, fun ϑ ↦ ?_⟩
  · simpa only [← h_chosen] using h_interp.2 ϑ
  · simp [F, ClassField.CriticalPair.integralAlgebraicPartAtLevel, ClassField.CriticalPair.algPartAtLevel]
  · let K := (X (ϑ.pow 0)).scaledPointKernel (P.vacuumScale s) (star π * P.jetScale s)
    have h_q : (∏ i : (X ϑ).TwistIndex, ((X ϑ).twistPlace i).q) = ϑ.normQ := prod_coe_sort _ _
    have h_den := pointKernelDenominator_eq_liftDenominator H (X (ϑ.pow 0)) (fun _ ↦ rfl) M P.d
    refine (X ϑ).isIntegralMeasure_of_norm_sq_eq_kernelPairing_sum K ϑ A denom
      (fun χ ↦ (‖pair.normalizedPairLiftAtLevel H χ (X χ).toLevelPlaces (X χ).unramified π‖ : ℂ) ^ 2)
      h_q (h_stab _ levelOf_le_stdLevel) ?_ ?_
    · intro p _ hp j g k
      have hp' : p.Coprime (ϑ.pow 0).normQ := hp
      exact (X (ϑ.pow 0)).weylGauge_smul_normalizedPointKernel_le_one (NeZero.ne M)
        (h_mod (ϑ.pow 0)) (dvd_of_eq h_den) hp' (h_π_int p j) g k
    · exact fun χ hQ ↦ norm_sq_normalizedPairLiftAtLevel_eq_sum H chosen h_apart h_unram π h_source ϑ hQ

end ClassField.CriticalPair

namespace New.Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer
open GoodTwists.Selmer

variable {P : Parameters} {D : Data P} {p : ℕ} [ThePrime p] [PadicIso p]

/-- A place outside the bad places lies away from `p` and from the allowed
support and its conjugate. Formerly `New.Selmer.not_isChosen_of_notMem_badPlaces`. -/
lemma _root_.GoodTwists.Selmer.notMem_allowed_of_notMem_badPlaces
    {E : Type} [Field E] [CMType E] {p N : ℕ} {prime : Fin 2 → ℕ}
    [NeZero (p * (prime 0 * prime 1 * N))]
    {allowed : Set (FinPlace E)} (h_allowed : allowed ⊆ placesAbovePrimes E prime)
    {v : FinPlace E} (hv : v ∉ badPlaces E (p * (prime 0 * prime 1 * N))) :
    (p : 𝓞 E) ∉ v.asIdeal ∧ v ∉ allowed ∧ star v ∉ allowed := by
  have h_bad : v ∉ placesDividing E p ∪ placesAbovePrimes E prime :=
    fun h ↦ hv (placesDividing_union_subset_badPlaces p prime N h)
  exact ⟨fun h ↦ h_bad (.inl h), fun h ↦ h_bad (.inr (h_allowed h)),
    fun h ↦ h_bad (.inr ((star_mem_placesAbovePrimes prime).1 (h_allowed h)))⟩

/-- A pair `pair = (ν, z)` consists of a character `ν` of `U(1)(𝔸)` and an integer `z`. For such a pair
and a sign `δ` this is `ϑ`: the `p`-adic Galois character (avatar) that class field theory attaches
to the algebraic Hecke character of `E` given by the base change of `ν ^ (-δ)`. -/
noncomputable def _root_.ClassField.CriticalPair.stickelbergerChar
    {E : Type} [Field E] [CMType E] [EmbeddedNumberField E] [WeilData E] {p : ℕ} [ThePrime p] [PadicIso p]
    {allowed : Set (FinPlace E)} {pointUpper : ℕ} {weightUpper : ℝ}
    (pair : ClassField.CriticalPair E allowed pointUpper weightUpper) (δ : ℤˣ) :
    Gal(Ω/E) →* (PadicAlgCl p)ˣ :=
  ((pair.hasWeight.zpow (-δ : ℤˣ)).toAlgebraic 0 0).avatar

/-- The algebraic character is unramified at a place whose two conjugate
places lie outside the allowed support. Formerly the bad-place criterion
`New.Selmer.charUnramifiedAt_zpow_neg_of_notMem_badPlaces`. -/
lemma _root_.ClassField.CriticalPair.charUnramifiedAt_zpow_neg_of_notMem_allowed
    {E : Type} [Field E] [CMType E] [WeilData E] {allowed : Set (FinPlace E)}
    {pointUpper : ℕ} {weightUpper : ℝ}
    (pair : ClassField.CriticalPair E allowed pointUpper weightUpper) (δ : ℤˣ)
    {v : FinPlace E} (hv : v ∉ allowed) (hstar : star v ∉ allowed) :
    CharUnramifiedAt ((pair.hasWeight.zpow (-δ : ℤˣ)).toAlgebraic 0 0).character v := by
  exact (pair.hasWeight.zpow (-δ : ℤˣ)).charUnramifiedAt_toAlgebraic (w := v)
    (by simp [pair.tamePart_eq_one, hv])
    (by simp [pair.tamePart_eq_one, hstar]) 0 0

/-- The Stickelberger character is trivial on inertia at the indicated places,
provided they avoid `p` and the support in both conjugate places. -/
lemma _root_.ClassField.CriticalPair.stickelbergerChar_eq_one_of_mem_inertiaAbove
    {E : Type} [Field E] [CMType E] [EmbeddedNumberField E] [WeilData E] {p : ℕ} [ThePrime p] [PadicIso p]
    {allowed S : Set (FinPlace E)} {pointUpper : ℕ} {weightUpper : ℝ}
    (pair : ClassField.CriticalPair E allowed pointUpper weightUpper) (δ : ℤˣ)
    (hgood : ∀ v ∈ S, (p : 𝓞 E) ∉ v.asIdeal ∧ v ∉ allowed ∧ star v ∉ allowed)
    {g : Gal(Ω/E)} (hg : g ∈ inertiaAbove S) :
    pair.stickelbergerChar (p := p) δ g = 1 := by
  obtain ⟨v, hv, A, hA, hg⟩ := hg
  obtain ⟨hv_p, hv_allowed, hv_star⟩ := hgood v hv
  -- The class of `g` is the local Artin symbol of a unit `x` at `v`.
  obtain ⟨x, hx_unit, hx⟩ := hA.exists_localArtin_eq (inv_mem hg) 0
  have hx_one : ((pair.hasWeight.zpow (-δ : ℤˣ)).toAlgebraic 0 0).character (locIdele v x) = 1 :=
    pair.charUnramifiedAt_zpow_neg_of_notMem_allowed δ hv_allowed hv_star x (by simpa using hx_unit)
  ext
  rw [ClassField.CriticalPair.stickelbergerChar, avatar_localArtin _ hA
    (.inl hv_p) hx,
    hx_one]
  simp

/-- A nontrivial residue character at a split place away from `p` is nontrivial
on the tame generator, and its value is a root of unity of order dividing the norm minus one. -/
lemma _root_.ClassField.CriticalPair.stickelbergerChar_tameGenerator_ne_one_and_pow_eq_one
    {E : Type} [Field E] [CMType E] [EmbeddedNumberField E] [WeilData E] {p : ℕ} [ThePrime p] [PadicIso p]
    {allowed : Set (FinPlace E)} {pointUpper : ℕ} {weightUpper : ℝ}
    {pair : ClassField.CriticalPair E allowed pointUpper weightUpper}
    {w : FinPlace E} (hw : w ∈ allowed) (hstar : star w ∉ allowed)
    (hℓ : w ∉ placesDividing E p) (hne : pair.tamePart w ≠ 1) (δ : ℤˣ) :
    pair.stickelbergerChar (p := p) δ w.isPlaceOver_placeOver.tameGenerator ≠ 1 ∧
      pair.stickelbergerChar (p := p) δ w.isPlaceOver_placeOver.tameGenerator ^ (w.q - 1) = 1 := by
  -- `x` is a local unit with Artin symbol the tame generator; its residue `γ` generates the units
  -- of the residue field.
  obtain ⟨x, hx_mem, hx_art, hx_gen, hx_unit⟩ :=
    w.isPlaceOver_placeOver.exists_isTameUnit
  set γ : (ResField w)ˣ := (LocInt w).unitGroupToResidueFieldUnits ⟨x, hx_mem⟩
  have h_base : pair.character.baseChange.finPart (locIdele w x) = pair.tamePart w γ :=
    pair.hasWeight.baseChange_finPart_locIdele (fun h ↦ hstar (h.substr hw))
      (pair.tamePart_eq_one _ hstar) hx_unit
  have h_value : (pair.stickelbergerChar (p := p) δ w.isPlaceOver_placeOver.tameGenerator).1 =
      ιℓ (pair.tamePart w γ) ^ (-δ).1 := by
    simp [ClassField.CriticalPair.stickelbergerChar,
      avatar_localArtin _ w.isPlaceOver_placeOver (.inl hℓ) hx_art,
      toAlgebraic, h_base]
  have hγ_ne : pair.tamePart w γ ≠ 1 := by simpa [MulChar.eq_iff hx_gen] using hne
  have hγ_pow : pair.tamePart w γ ^ (w.q - 1) = 1 := by
    simp [← map_pow, ← Units.val_pow_eq_pow_val, ← card_ResField, ← Nat.card_units]
  simp only [Ne, Units.ext_iff, Units.val_pow_eq_pow_val, h_value, Units.val_one]
  -- As `δ` is a sign, both claims follow from those for `pair.tamePart w γ`.
  fin_cases δ <;> simp [← map_pow, ιℓ.map_eq_one_iff, hγ_ne, hγ_pow]

/-- Let `pair = (ν, z)` be a pair, `δ` a sign and `τ` a tame character: a character of `U(1)(𝔸)` of
weight `0` with residue characters trivial outside a finite set `τ.Q` of places, its modulus. Let
`ϑ = pair.stickelbergerChar δ` and `ψ = τ.invAvatar` be the `p`-adic Galois characters (avatars)
attached to the base changes of `ν ^ (-δ)` and `τ⁻¹` to `E`. Let `v` be a place away from `p`, with `v` and its conjugate outside both supports, and let `φ` be an arithmetic Frobenius
element at a place `A` over `v`. Then `ϑ(φ) ψ(φ) = ι(y) ^ δ`, where `ι` is the fixed isomorphism of
`ℂ` with `ℚ̄_p` and `y` is the value of the base change to `E` of `ν τ ^ δ` at the chosen
uniformiser at `v`. -/
lemma _root_.ClassField.CriticalPair.stickelbergerChar_mul_invAvatar_frob
    {E : Type} [Field E] [CMType E] [EmbeddedNumberField E]
    {p level : ℕ} [ThePrime p] [PadicIso p] [WeilData E]
    {allowed : Set (FinPlace E)} {pointUpper : ℕ} {weightUpper : ℝ}
    (pair : ClassField.CriticalPair E allowed pointUpper weightUpper)
    (δ : ℤˣ) (τ : ClassField.TameChar E level) {v : FinPlace E}
    (hvℓ : (p : 𝓞 E) ∉ v.asIdeal) (hv : v ∉ allowed) (hv' : star v ∉ allowed)
    (hvQ : v ∉ τ.Q) (hv'Q : star v ∉ τ.Q) {A : ClosurePlace}
    (hA : IsPlaceOver A v) {φ : Gal(Ω/E)} (hφ : IsFrob A v.q φ) :
    (pair.stickelbergerChar δ φ : PadicAlgCl p) * τ.invAvatar φ =
      ιℓ ((pair.character * τ.toAutChar ^ δ.1).baseChange.atUniformizer v) ^ δ.1 := by
  -- After this substitution `φ` is a geometric Frobenius element, where the avatar is known.
  obtain ⟨φ, rfl⟩ := inv_surjective φ
  have h_unr_τ : CharUnramifiedAt (τ.hasWeight.inv.toAlgebraic 0 0).character v :=
    τ.hasWeight.inv.charUnramifiedAt_toAlgebraic
      (by simp [τ.tamePart_eq_one, hvQ]) (by simp [τ.tamePart_eq_one, hv'Q]) 0 0
  have h_ν : (pair.stickelbergerChar (p := p) δ φ⁻¹ : PadicAlgCl p) =
      (ιℓ (heckeCoeff ((pair.hasWeight.zpow (-δ : ℤˣ)).toAlgebraic 0 0).character ∅ v))⁻¹ := by
    rw [ClassField.CriticalPair.stickelbergerChar,
      ← avatar_frob _ hA hvℓ (pair.charUnramifiedAt_zpow_neg_of_notMem_allowed δ hv hv') hφ]
    simp
  have h_τ : τ.invAvatar (p := p) φ⁻¹ =
      (ιℓ (heckeCoeff (τ.hasWeight.inv.toAlgebraic 0 0).character ∅ v))⁻¹ := by
    simp [ClassField.TameChar.invAvatar, avatar_frob _ hA hvℓ h_unr_τ hφ]
  rw [h_ν, h_τ]
  simp [heckeCoeff, toAlgebraic, mul_zpow, ← _root_.zpow_mul]

/-- Take the class of the finite part of the given norm-one adele. Formerly `New.Selmer.finiteUnitaryClass`. -/
noncomputable def _root_.GoodTwists.Selmer.finiteUnitaryClass
    {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E] (I : Finset (FinPlace E)) : unitary (𝔸 E) →* U1ClassGroup I :=
  (QuotientGroup.mk' _).comp
    (Unitary.map ⟨MonoidHom.snd _ _, by simp⟩).toMonoidHom

/-- A Hilbert–90 representative gives the same class as the finite part.
Formerly `New.Selmer.finiteUnitaryClass_eq_divStarClass`. -/
lemma _root_.GoodTwists.Selmer.finiteUnitaryClass_eq_divStarClass
    {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E] (I : Finset (FinPlace E)) {x : unitary (𝔸 E)}
    {y : (𝔸f E)ˣ}
    (hy : ((x / divStar (finIdeleIncl y) : unitary (𝔸 E)) : 𝔸 E).snd = 1) :
    finiteUnitaryClass I x = divStarClass I y := by
  let f : unitary (𝔸 E) →* unitary (𝔸f E) :=
    (Unitary.map ⟨MonoidHom.snd _ _, by simp⟩).toMonoidHom
  have h : f (x / divStar (finIdeleIncl y)) = 1 := Subtype.ext hy
  rw [map_div, div_eq_one] at h
  exact congrArg (QuotientGroup.mk' _) h

/-- Every tame character has the corresponding base-change value on a Hilbert–90 representative.
Formerly `New.Selmer.finPart_baseChange_eq_of_snd_eq_one`. -/
lemma _root_.ClassField.TameChar.finPart_baseChange_eq_of_snd_eq_one
    {E : Type} [Field E] [CMType E] {level : ℕ} (x : unitary (𝔸 E)) {y : (𝔸f E)ˣ}
    (hy : ((x / divStar (finIdeleIncl y) : unitary (𝔸 E)) : 𝔸 E).snd = 1)
    (τ : ClassField.TameChar E level) : τ.toAutChar.1 x = (τ.toAutChar.baseChange.finPart y).1 := by
  -- `τ` is trivial on `x / divStar y`, whose finite part is `1`, as its weight is `0`.
  have h_one : (τ.toAutChar.1 (x / divStar (finIdeleIncl y))).1 = 1 := by
    simpa using
      eq_of_mem_integralU1 τ.tamePart_eq_one τ.hasWeight.2 _ (mem_integralU1_of_snd_eq_one _ hy)
  change (τ.toAutChar.1 x).1 = (τ.toAutChar.1 (divStar (finIdeleIncl y))).1
  simpa [field] using h_one

/-- Raise a tame character to a power with a prescribed allowed support.
Formerly `New.Data.TameChar.zpowOfAuxiliary`. -/
noncomputable abbrev _root_.ClassField.TameChar.zpowAt
    {E : Type} [Field E] [CMType E] {level : ℕ}
    (τ : ClassField.TameChar E level) (δ : ℤˣ) {I : Finset (FinPlace E)}
    (h_star : ∀ w ∈ I, star w ∉ I) (h_coprime : level.Coprime (∏ w ∈ I, w.q))
    (hτ : ∀ v : FinPlace E, v ∉ I → τ.tamePart v = 1) : ClassField.TameChar E level :=
  ⟨I, (⟨(τ.toAutChar, τ.tamePart), τ.hasWeight, hτ⟩ : tameChars I) ^ δ.1, h_star, h_coprime⟩

/-- Read the supplied integral measure as a sum of classes of finite norm-one ideles.
Formerly `New.Selmer.measureAtAuxiliaryModulus`. -/
noncomputable def _root_.GoodTwists.Selmer.measureOfUnitaryPoints
    {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E] {p : ℕ} [ThePrime p] (I : Finset (FinPlace E)) (δ : ℤˣ)
    {J : Type} [Fintype J] (u : J → unitary (𝔸 E)) (α : J → intQpBar p) :
    MonoidAlgebra (intQpBar p) (U1ClassGroup I) :=
  ∑ j, .single (finiteUnitaryClass I (u j ^ (-δ.1))) (α j)

/-- Let `F` be a function on tame characters `τ` that is an integral measure: on each modulus `I` it
is `τ ↦ ∑ j, α j τ(u j)` for finitely many points `u j` and coefficients `α j` that are integral
away from the norm of `I`. Write `Cl_I` for `U1ClassGroup I`, the finite ideles `x` of `E` with
`x x̄ = 1` modulo those in `Eˣ` and the units `≡ 1` at `I`, and `ι` for the isomorphism of `ℂ` with
`ℚ̄_p`. There are elements `Θ_I` of the group rings of the `Cl_I` such that `Θ_∅` has the value
`ι F(1)` at the trivial character and the following holds. Let `I` be auxiliary: its places have
prime norm, and it is disjoint from the places dividing `p * level`, their conjugates and its own
conjugate. Let the residue characters of `τ` be trivial outside `I`, and let `ψ`, the `p`-adic
Galois character of `τ⁻¹`, be a character for `I` (`IsFromU1`): `ψ(Art x) = η(x / x̄)` for an idele
class character `η` of modulus `I` trivial at the places over `p`. Then `ψ(Θ_I) = ι F(τ ^ δ)`, where
`τ ^ δ` is regarded as a tame character of modulus `I` (`ClassField.TameChar.zpowAt`).
Formerly `New.Selmer.exists_groupRingEval_eq_of_isIntegralMeasure`. -/
lemma _root_.GoodTwists.Selmer.exists_groupRingEval_eq_of_isIntegralMeasure
    {E : Type} [Field E] [CMType E] [EmbeddedNumberField E] [WeilData E]
    {p level : ℕ} [ThePrime p] [PadicIso p] [NeZero (p * level)]
    {F : ClassField.TameChar E level → ℂ}
    (hF : ∀ τ : ClassField.TameChar E level, τ.IsIntegralMeasure F) (δ : ℤˣ) :
    ∃ Θ : ∀ I : Finset (FinPlace E), MonoidAlgebra (intQpBar p) (U1ClassGroup I),
      groupRingEval (1 : Gal(Ω/E) →* PadicAlgCl p) (Θ ∅) = ιℓ (F .one) ∧
      ∀ (I : Finset (FinPlace E)) (hI : IsAuxiliary (badPlaces E (p * level)) I) (τ : ClassField.TameChar E level)
        (hτ : ∀ v : FinPlace E, v ∉ I → τ.tamePart v = 1),
        IsFromU1 (placesDividing E p) I τ.invAvatar →
          groupRingEval τ.invAvatar (Θ I) = ιℓ (F (ClassField.TameChar.zpowAt τ δ
          (fun w hw ↦ (hI w hw).2.2.1) (coprime_prod_q_of_isAuxiliary hI).2 hτ)) := by
  classical
  -- At an auxiliary modulus `I`, the measure is given by points `u j` and coefficients `α j`.
  have h_meas (I : Finset (FinPlace E)) (hI : IsAuxiliary (badPlaces E (p * level)) I) :
      ∃ (J : Type) (_ : Fintype J) (u : J → unitary (𝔸 E)) (α : J → ℂ),
        (∀ j, α j ∈ Seesaw.integralAway (∏ v ∈ I, v.q)) ∧
        ∀ τ : ClassField.TameChar E level, τ.Q = I → F τ = ∑ j, α j * τ.toAutChar.1 (u j) :=
    hF ⟨I, 1, fun w hw ↦ (hI w hw).2.2.1, (coprime_prod_q_of_isAuxiliary hI).2⟩
  choose J _ u α hα h_sum using h_meas
  -- The coefficients are integral at `ιℓ`, since the places of `I` have norm prime to `p`.
  have hα_int (I : Finset (FinPlace E)) (hI : IsAuxiliary (badPlaces E (p * level)) I) (j : J I hI) :
      ‖ιℓ (α I hI j)‖ ≤ 1 := by
    simpa using hα I hI j p (coprime_prod_q_of_isAuxiliary hI).1 (complexToCp ιℓ)
  -- `Θ I` is the image of the combination of points under `u ↦ u ^ (-δ)`.
  let Θ (I : Finset (FinPlace E)) : MonoidAlgebra (intQpBar p) (U1ClassGroup I) :=
    if hI : IsAuxiliary (badPlaces E (p * level)) I then
      measureOfUnitaryPoints I δ (u I hI) (fun j ↦ ⟨ιℓ (α I hI j), hα_int I hI j⟩)
    else 0
  have hΘ (I : Finset (FinPlace E)) (hI : IsAuxiliary (badPlaces E (p * level)) I)
      (ψ : Gal(Ω/E) →* PadicAlgCl p) : groupRingEval ψ (Θ I) =
        ∑ j, ιℓ (α I hI j) * ψ (galoisLift (finiteUnitaryClass I (u I hI j ^ (-δ.1)))) := by
    simp only [Θ, dite_eq_left hI, measureOfUnitaryPoints, groupRingEval_sum_single]
    rfl
  refine ⟨Θ, ?_, fun I hI τ hτ hψ ↦ ?_⟩
  · simp [hΘ ∅ (nofun : IsAuxiliary (badPlaces E (p * level)) ∅), h_sum ∅ nofun]
  · have h_lift (z : (𝔸f E)ˣ) : τ.invAvatar (galoisLift (divStarClass I z)) =
        ιℓ (τ.toAutChar.baseChange.finPart z)⁻¹ :=
      (hψ.apply_galoisLift (Quotient.out_eq _).symm).trans
        (invAvatar_eq_of_artinMap_eq (Quotient.out_eq _).symm)
    have h_char (j : J I hI) :
        τ.invAvatar (galoisLift (finiteUnitaryClass I (u I hI j ^ (-δ.1)))) =
          ιℓ ((ClassField.TameChar.zpowAt τ δ
          (fun w hw ↦ (hI w hw).2.2.1) (coprime_prod_q_of_isAuxiliary hI).2 hτ).toAutChar.1 (u I hI j)).1 := by
      obtain ⟨y, hy⟩ := exists_snd_div_divStar_finIdeleIncl_eq_one (u I hI j)
      have h_class : finiteUnitaryClass I (u I hI j ^ (-δ.1)) = divStarClass I (y ^ (-δ.1)) := by
        rw [map_zpow, finiteUnitaryClass_eq_divStarClass I hy, map_zpow]
      let τδ := τ.zpowAt δ (fun w hw ↦ (hI w hw).2.2.1)
        (coprime_prod_q_of_isAuxiliary hI).2 hτ
      have hy' := ClassField.TameChar.finPart_baseChange_eq_of_snd_eq_one (u I hI j) hy τδ
      change τ.invAvatar (galoisLift (finiteUnitaryClass I (u I hI j ^ (-δ.1)))) =
        ιℓ (τδ.toAutChar.1 (u I hI j)).1
      rw [h_class, h_lift, hy']
      simp [τδ, ClassField.TameChar.zpowAt, ClassField.TameChar.toAutChar]
    rw [hΘ I hI, h_sum I hI _ rfl]
    simp only [map_sum, map_mul, h_char]

/-- The valuation of the difference from one on the tame generator is bounded by
the valuation of the norm minus one, by the root-of-unity estimate. -/
lemma _root_.ClassField.CriticalPair.ellVal_stickelbergerChar_tameGenerator_sub_one_le
    {E : Type} [Field E] [CMType E] [EmbeddedNumberField E] [WeilData E] {p : ℕ} [ThePrime p] [PadicIso p]
    {allowed : Set (FinPlace E)} {pointUpper : ℕ} {weightUpper : ℝ}
    {pair : ClassField.CriticalPair E allowed pointUpper weightUpper}
    {w : FinPlace E} (hw : w ∈ allowed) (hstar : star w ∉ allowed)
    (hℓ : w ∉ placesDividing E p) (hne : pair.tamePart w ≠ 1) (δ : ℤˣ) :
    ellVal (pair.stickelbergerChar δ w.isPlaceOver_placeOver.tameGenerator - 1 : PadicAlgCl p) ≤
      ellVal (w.q - 1 : PadicAlgCl p) := by
  obtain ⟨hϑ_ne, hϑ_pow⟩ :=
    ClassField.CriticalPair.stickelbergerChar_tameGenerator_ne_one_and_pow_eq_one
      (pair := pair) hw hstar hℓ hne δ
  -- Distinct roots of unity of order dividing `n` are at distance at least `‖n‖`.
  rw [← Nat.cast_pred w.one_lt_q.pos]
  exact ellVal_le_ellVal (norm_natCast_le_norm_sub_of_pow_eq_one (congrArg Units.val hϑ_pow)
    (one_pow _) (Units.val_eq_one.not.2 hϑ_ne))

open scoped Classical in
/-- Let `pair = (ν, z)` be a pair, and let `F` be a twist measure of `pair` with Euler exponents `K`: a
function on tame characters which, when a place `v` is added to the modulus of `τ`, is multiplied by
the factors `1 - y ^ (±1) (N v) ^ (-e)`, `e ∈ K`, with `y` the value of `ν τ` at `v`. Let `δ` be a
sign, `v` a place outside the modulus `Q` of `τ` such that `Q` and `insert v Q` are auxiliary, and
`φ` an arithmetic Frobenius element at a place over `v`. Then, in passing from modulus `Q` to
`insert v Q`, the value `ι F(τ ^ δ)` is multiplied by the product of `1 - a ^ (±1) (N v) ^ (-e)`
over `e ∈ K` and both signs. Here `a = ϑ(φ) ψ(φ)`, where `ϑ = pair.stickelbergerChar δ` and
`ψ = τ.invAvatar` are the `p`-adic Galois characters attached to `ν ^ (-δ)` and `τ⁻¹`. -/
lemma _root_.GoodTwists.Selmer.apply_insert_eq_mul_eulerFactor
    {E : Type} [Field E] [CMType E] [EmbeddedNumberField E] [WeilData E]
    {p level : ℕ} [ThePrime p] [PadicIso p] [NeZero (p * level)]
    {allowed : Set (FinPlace E)} {pointUpper : ℕ} {weightUpper : ℝ}
    (h_outside : ∀ v ∉ badPlaces E (p * level),
      v ∉ placesDividing E p ∧ v ∉ allowed ∧ star v ∉ allowed)
    {pair : ClassField.CriticalPair E allowed pointUpper weightUpper} {K : Finset ℕ} {m : ℕ}
    {F : (ClassField.TameChar E level) → ℂ} (hF : pair.IsTwistMeasure K m F) (δ : ℤˣ) (τ : (ClassField.TameChar E level)) {v : FinPlace E}
    (hv : v ∉ τ.Q) (hQ : IsAuxiliary (badPlaces E (p * level)) τ.Q)
    (hQ_insert : IsAuxiliary (badPlaces E (p * level)) (insert v τ.Q))
    (hτ : ∀ u : FinPlace E, u ∉ insert v τ.Q → τ.tamePart u = 1)
    {A : ClosurePlace} (hA : IsPlaceOver A v) {φ : Gal(Ω/E)} (hφ : IsFrob A v.q φ) :
    ιℓ (F (ClassField.TameChar.zpowAt τ δ
          (fun w hw ↦ (hQ_insert w hw).2.2.1) (coprime_prod_q_of_isAuxiliary hQ_insert).2 hτ)) =
      ιℓ (F (ClassField.TameChar.zpowAt τ δ
          (fun w hw ↦ (hQ w hw).2.2.1) (coprime_prod_q_of_isAuxiliary hQ).2 τ.tamePart_eq_one)) *
        eulerFactor (K.toList.map Nat.cast)
          ((pair.stickelbergerChar δ φ : PadicAlgCl p) * τ.invAvatar φ) v.q := by
  obtain ⟨hv_bad, -, hv_star, -⟩ := hQ_insert v (mem_insert_self v τ.Q)
  have h_insert : F (ClassField.TameChar.zpowAt τ δ
          (fun w hw ↦ (hQ_insert w hw).2.2.1) (coprime_prod_q_of_isAuxiliary hQ_insert).2 hτ) =
      F (ClassField.TameChar.zpowAt τ δ
          (fun w hw ↦ (hQ w hw).2.2.1) (coprime_prod_q_of_isAuxiliary hQ).2 τ.tamePart_eq_one) * ∏ l ∈ K, ∏ ε : ℤˣ,
        (1 - (pair.character * τ.toAutChar ^ δ.1).baseChange.atUniformizer v ^ ε.val / v.q ^ l) :=
    hF.apply_insert _ _ v hv rfl rfl rfl
  obtain ⟨hv_p, hv_allowed, hv_star_allowed⟩ := h_outside v hv_bad
  rw [h_insert, map_mul, pair.stickelbergerChar_mul_invAvatar_frob δ τ hv_p hv_allowed hv_star_allowed hv
    (notMem_mono (subset_insert v τ.Q) hv_star) hA hφ, eulerFactor_zpow_units]
  simp [eulerFactor, div_eq_mul_inv]

/-- Let `pair = (ν, z)` be a pair and `F` a twist measure of `pair` with parameter `m`: at a twist `ξ` of
modulus `Q` it has the value `F(1) (N Q) ^ m r(ξ) ^ (m + 1)`, where
`r(ξ) = |L(z, (ν ξ)⁻¹)| / |L(z, ν⁻¹)|` is the ratio of `L`-values without Euler factors at the
chosen places and, above, at `Q`. A twist is a tame character whose residue characters are
nontrivial at every place of the modulus. If `Q` is auxiliary, then `N Q` is an `p`-adic unit, and
the norm of `ι F(ξ ^ δ)` is that of `ι F(1)` times the `(m + 1)`-th power of that of `pair.ratio ξ.toTameChar δ`,
the ratio `r(ξ ^ δ)`. -/
lemma _root_.GoodTwists.Selmer.norm_apply_twist
    {E : Type} [Field E] [CMType E] [EmbeddedNumberField E] [WeilData E]
    {p level : ℕ} [ThePrime p] [PadicIso p] [NeZero (p * level)]
    {allowed : Set (FinPlace E)} {pointUpper : ℕ} {weightUpper : ℝ}
    {pair : ClassField.CriticalPair E allowed pointUpper weightUpper} {K : Finset ℕ} {m : ℕ} {F : (ClassField.TameChar E level) → ℂ}
    (hF : pair.IsTwistMeasure K m F) (δ : ℤˣ) (ξ : (ClassField.Twist E level))
    (hξ : IsAuxiliary (badPlaces E (p * level)) ξ.Q) :
    ‖ιℓ (F (ClassField.TameChar.zpowAt ξ.toTameChar δ
          (fun w hw ↦ (hξ w hw).2.2.1) (coprime_prod_q_of_isAuxiliary hξ).2 ξ.tamePart_eq_one))‖ =
      ‖ιℓ (F .one)‖ * ‖ιℓ (pair.ratio ξ.toTameChar δ)‖ ^ (m + 1) := by
  -- `ξ ^ δ` is again a twist.
  have h_ne : ∀ u ∈ ξ.Q, (ClassField.TameChar.zpowAt ξ.toTameChar δ
          (fun w hw ↦ (hξ w hw).2.2.1) (coprime_prod_q_of_isAuxiliary hξ).2 ξ.tamePart_eq_one).tamePart u ≠ 1 := by
    fin_cases δ <;>
      simpa [ClassField.TameChar.zpowAt, ClassField.TameChar.tamePart, ClassField.Twist.tamePart]
        using ξ.tamePart_ne_one
  rw [hF.apply_twist ⟨_, h_ne⟩]
  -- The norm of the modulus is an `p`-adic unit. `-Nat.cast_prod` and `-map_div₀` keep it and the
  -- ratio in one piece.
  simp [(coprime_prod_q_of_isAuxiliary hξ).1.norm_natCast_eq_one, ClassField.CriticalPair.ratio, ClassField.TameChar.toAutChar, -Nat.cast_prod, -map_div₀]

open scoped Classical in
/-- Assemble the system from the elements realizing the prescribed twist measure. -/
noncomputable def _root_.GoodTwists.Selmer.stickelbergerOfTwistMeasure
    {E : Type} [Field E] [CMType E] [EmbeddedNumberField E] [WeilData E]
    {p level : ℕ} [ThePrime p] [PadicIso p] [NeZero (p * level)]
    {allowed : Set (FinPlace E)} {pointUpper : ℕ} {weightUpper : ℝ}
    (h_outside : ∀ v ∉ badPlaces E (p * level),
      v ∉ placesDividing E p ∧ v ∉ allowed ∧ star v ∉ allowed)
    {w : FinPlace E} (hw : w ∈ allowed) (hw_star : star w ∉ allowed)
    (hℓ : w ∉ placesDividing E p)
    {pair : ClassField.CriticalPair E allowed pointUpper weightUpper}
    (hw_ne : pair.tamePart w ≠ 1) (δ : ℤˣ)
    {F : (ClassField.TameChar E level) → ℂ} {K : Finset ℕ} {m : ℕ} (hF : pair.IsTwistMeasure K m F)
    (Θ : ∀ I : Finset (FinPlace E), MonoidAlgebra (intQpBar p) (U1ClassGroup I))
    (hΘ_one : groupRingEval (1 : Gal(Ω/E) →* PadicAlgCl p) (Θ ∅) = ιℓ (F .one))
    (hΘ : ∀ (I : Finset (FinPlace E)) (hI : IsAuxiliary (badPlaces E (p * level)) I) (τ : (ClassField.TameChar E level))
      (hτ : ∀ v : FinPlace E, v ∉ I → τ.tamePart v = 1),
      IsFromU1 (placesDividing E p) I τ.invAvatar →
        groupRingEval τ.invAvatar (Θ I) = ιℓ (F (ClassField.TameChar.zpowAt τ δ
          (fun w hw ↦ (hI w hw).2.2.1) (coprime_prod_q_of_isAuxiliary hI).2 hτ))) :
    StickelbergerSystem p (badPlaces E (p * level)) w.isPlaceOver_placeOver.tameGenerator where
  twistChar := pair.stickelbergerChar δ
  continuous_twistChar := continuous_avatar _
  unramified := fun _ ↦ pair.stickelbergerChar_eq_one_of_mem_inertiaAbove δ h_outside
  twistChar_apply_ne_one :=
    (pair.stickelbergerChar_tameGenerator_ne_one_and_pow_eq_one hw hw_star hℓ hw_ne δ).1
  exponents := K.toList.map Nat.cast
  element := Θ
  one_element_empty_ne_zero := by simpa [hΘ_one] using hF.apply_one_ne_zero
  element_insert Q v hv hQ_insert ψ hψ A hA φ hφ := by
    have hQ : IsAuxiliary (badPlaces E (p * level)) Q := hQ_insert.mono (subset_insert v Q)
    obtain ⟨τ, rfl, rfl⟩ := exists_tameChar_invAvatar_eq
      (fun w hw ↦ (hQ w hw).2.2.1) (coprime_prod_q_of_isAuxiliary hQ).2 hψ
    have hτ : ∀ u ∉ insert v τ.Q, τ.tamePart u = 1 := by simp +contextual [τ.tamePart_eq_one]
    rw [hΘ _ hQ_insert τ hτ (hψ.mono (coe_subset.2 (subset_insert v τ.Q))),
      hΘ _ hQ τ τ.tamePart_eq_one hψ]
    exact GoodTwists.Selmer.apply_insert_eq_mul_eulerFactor h_outside hF δ τ hv hQ hQ_insert hτ hA hφ

/-- An integral twist measure with at most two Euler exponents gives a Stickelberger
system with a bound at the chosen tame generator and the prescribed norms at twists. -/
theorem _root_.GoodTwists.Selmer.exists_stickelbergerSystem_β_le_and_norm_eq_of_twistMeasure
    {E : Type} [Field E] [CMType E] [EmbeddedNumberField E] [WeilData E]
    {p level : ℕ} [ThePrime p] [PadicIso p] [NeZero (p * level)]
    {allowed : Set (FinPlace E)} {pointUpper : ℕ} {weightUpper : ℝ}
    (h_outside : ∀ v ∉ badPlaces E (p * level),
      v ∉ placesDividing E p ∧ v ∉ allowed ∧ star v ∉ allowed)
    {w : FinPlace E} (hw : w ∈ allowed) (hw_star : star w ∉ allowed)
    (hℓ : w ∉ placesDividing E p)
    {pair : ClassField.CriticalPair E allowed pointUpper weightUpper}
    (hw_ne : pair.tamePart w ≠ 1) (δ : ℤˣ)
    {F : TameChar E level → ℂ} {K : Finset ℕ} {m : ℕ}
    (hF : pair.IsTwistMeasure K m F) (h_card : #K ≤ 2) :
    ∃ Y : StickelbergerSystem p (badPlaces E (p * level)) w.isPlaceOver_placeOver.tameGenerator,
      Y.β ≤ ellVal (groupRingEval (1 : Gal(Ω/E) →* PadicAlgCl p) (Y.element ∅)) +
        4 * ellVal (w.q - 1 : PadicAlgCl p) ∧
      ∀ ξ : Twist E level, IsAuxiliary (badPlaces E (p * level)) ξ.Q →
        IsFromU1 (placesDividing E p) ξ.Q ξ.invAvatar →
        ‖groupRingEval ξ.invAvatar (Y.element ξ.Q)‖ =
          ‖groupRingEval (1 : Gal(Ω/E) →* PadicAlgCl p) (Y.element ∅)‖ *
            ‖ιℓ (pair.ratio ξ.toTameChar δ)‖ ^ (m + 1) := by
  classical
  obtain ⟨Θ, hΘ_one, hΘ⟩ := exists_groupRingEval_eq_of_isIntegralMeasure hF.isIntegralMeasure δ
  let Y := GoodTwists.Selmer.stickelbergerOfTwistMeasure h_outside hw hw_star hℓ hw_ne δ hF Θ hΘ_one hΘ
  refine ⟨Y, ?_, fun ξ hξ hψ ↦ ?_⟩
  · change
      ellVal (groupRingEval (1 : Gal(Ω/E) →* PadicAlgCl p) (Θ ∅)) +
        (K.toList.map (Nat.cast : ℕ → ℤ)).length *
          (2 * ellVal (pair.stickelbergerChar δ w.isPlaceOver_placeOver.tameGenerator - 1 :
            PadicAlgCl p)) ≤
      ellVal (groupRingEval (1 : Gal(Ω/E) →* PadicAlgCl p) (Θ ∅)) +
        4 * ellVal (w.q - 1 : PadicAlgCl p)
    refine add_le_add le_rfl ?_
    calc ((K.toList.map (Nat.cast : ℕ → ℤ)).length : ENNReal) *
          (2 * ellVal (pair.stickelbergerChar δ w.isPlaceOver_placeOver.tameGenerator - 1 :
            PadicAlgCl p))
        ≤ 2 * (2 * ellVal (w.q - 1 : PadicAlgCl p)) := by
          gcongr
          · simpa using h_card
          · exact pair.ellVal_stickelbergerChar_tameGenerator_sub_one_le hw hw_star hℓ hw_ne δ
      _ = 4 * ellVal (w.q - 1 : PadicAlgCl p) := by ring
  · simp only [Y, GoodTwists.Selmer.stickelbergerOfTwistMeasure, hΘ_one,
      hΘ ξ.Q hξ ξ ξ.tamePart_eq_one hψ, GoodTwists.Selmer.norm_apply_twist hF δ ξ hξ]

/-- The critical-point measures give a Stickelberger system. The norm formula
uses the square at point one and the first power at all higher critical points.
Formerly `New.Selmer.exists_stickelbergerSystem_β_le_and_norm_eq` checked the Euler exponents
of both measures for the standard family. -/
theorem _root_.GoodTwists.Selmer.exists_stickelbergerSystem_of_criticalTwistMeasures
    {E : Type} [Field E] [CMType E] [EmbeddedNumberField E] [WeilData E]
    {p level : ℕ} [ThePrime p] [PadicIso p] [NeZero (p * level)]
    {allowed : Set (FinPlace E)} {pointUpper : ℕ} {weightUpper : ℝ}
    (h_outside : ∀ v ∉ badPlaces E (p * level),
      v ∉ placesDividing E p ∧ v ∉ allowed ∧ star v ∉ allowed)
    {w : FinPlace E} (hw : w ∈ allowed) (hw_star : star w ∉ allowed)
    (hℓ : w ∉ placesDividing E p)
    {pair : ClassField.CriticalPair E allowed pointUpper weightUpper}
    (hw_ne : pair.tamePart w ≠ 1) (δ : ℤˣ)
    (atLargerPoint : 2 ≤ pair.z → TameChar E level → ℂ) (atOne : TameChar E level → ℂ)
    (h_larger : ∀ hz, pair.IsTwistMeasure {pair.z} 0 (atLargerPoint hz))
    (h_one : pair.z = 1 → pair.IsTwistMeasure {0, 1} 1 atOne) :
    ∃ Y : StickelbergerSystem p (badPlaces E (p * level)) w.isPlaceOver_placeOver.tameGenerator,
      Y.β ≤ ellVal (groupRingEval (1 : Gal(Ω/E) →* PadicAlgCl p) (Y.element ∅)) +
        4 * ellVal (w.q - 1 : PadicAlgCl p) ∧
      ∀ ξ : Twist E level, IsAuxiliary (badPlaces E (p * level)) ξ.Q →
        IsFromU1 (placesDividing E p) ξ.Q ξ.invAvatar →
        ‖groupRingEval ξ.invAvatar (Y.element ξ.Q)‖ =
          ‖groupRingEval (1 : Gal(Ω/E) →* PadicAlgCl p) (Y.element ∅)‖ *
            ‖ιℓ (pair.ratio ξ.toTameChar δ)‖ ^ (if pair.z = 1 then 2 else 1) := by
  have h_measure := pair.criticalTwistMeasure_spec atLargerPoint atOne h_larger h_one
  have h_card : #(if pair.z = 1 then {0, 1} else {pair.z} : Finset ℕ) ≤ 2 := by
    split_ifs
    · exact card_le_two
    · simp
  have h_exponent : (if pair.z = 1 then 1 else 0) + 1 = if pair.z = 1 then 2 else 1 := by
    split_ifs <;> rfl
  simpa only [h_exponent] using
    exists_stickelbergerSystem_β_le_and_norm_eq_of_twistMeasure h_outside hw hw_star hℓ hw_ne δ
      h_measure h_card

omit [PadicIso p] in
/-- Let `‖x‖ = ‖x₀‖ ‖r‖ ^ i` with `x₀ ≠ 0` integral and `i ≥ 1`. If `v(x) ≤ v(x₀) + c`, then
`v(r) ≤ c`, where `v` is the valuation `ellVal`. -/
lemma ellVal_le_of_norm_eq_mul_pow {x x₀ r : PadicAlgCl p} {i : ℕ} {c : ENNReal} (hi : i ≠ 0)
    (hx₀ : x₀ ≠ 0) (hx₀_int : ‖x₀‖ ≤ 1) (hx : ‖x‖ = ‖x₀‖ * ‖r‖ ^ i)
    (h_le : ellVal x ≤ ellVal x₀ + c) : ellVal r ≤ c := by
  obtain hr | hr := le_total ‖r‖ 1
  · have h_eq : ellVal x = ellVal x₀ + i * ellVal r := by
      rw [ellVal_congr_norm (y := x₀ * r ^ i) (by simp [hx]), ← ellVal_pow]
      simpa using ellVal_val_mul (⟨x₀, hx₀_int⟩ : intQpBar p) ((⟨r, hr⟩ : intQpBar p) ^ i)
    rw [h_eq, ENNReal.add_le_add_iff_left (ellVal_eq_top_iff.not.2 hx₀)] at h_le
    calc ellVal r ≤ i * ellVal r :=
          le_mul_of_one_le_left zero_le (mod_cast Nat.one_le_iff_ne_zero.2 hi)
      _ ≤ c := h_le
  · -- `ellVal` is truncated at `0`, so it vanishes on elements of norm at least `1`.
    calc ellVal r ≤ ellVal (1 : PadicAlgCl p) := ellVal_le_ellVal (norm_one.trans_le hr)
      _ ≤ c := by simp [ellVal]

/-- A norm identity for evaluations of a Stickelberger system bounds the valuation
of its ratio factor. Formerly `New.Selmer.exists_stickelbergerSystem_ellVal_ratio_le`
applied this estimate to the standard critical ratios. -/
lemma _root_.GoodTwists.Selmer.exists_stickelbergerSystem_ellVal_le_of_norm_eq
    {E : Type} [Field E] [CMType E] [EmbeddedNumberField E] [WeilData E]
    {p level : ℕ} [ThePrime p] [PadicIso p]
    {bad : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {F : Twist E level → PadicAlgCl p}
    {exponent : ℕ} {bound : ENNReal} (h_exponent : exponent ≠ 0)
    (h_system : ∃ Y : StickelbergerSystem p bad g₀,
      Y.β ≤ ellVal (groupRingEval (1 : Gal(Ω/E) →* PadicAlgCl p) (Y.element ∅)) + bound ∧
      ∀ ξ, IsAuxiliary bad ξ.Q → IsFromU1 (placesDividing E p) ξ.Q ξ.invAvatar →
        ‖groupRingEval ξ.invAvatar (Y.element ξ.Q)‖ =
          ‖groupRingEval (1 : Gal(Ω/E) →* PadicAlgCl p) (Y.element ∅)‖ * ‖F ξ‖ ^ exponent) :
    ∃ Y : StickelbergerSystem p bad g₀,
      ∀ ξ, IsAuxiliary bad ξ.Q → IsFromU1 (placesDividing E p) ξ.Q ξ.invAvatar → ∀ c : ENNReal,
        ellVal (groupRingEval ξ.invAvatar (Y.element ξ.Q)) ≤ Y.β + c →
        ellVal (F ξ) ≤ bound + c := by
  obtain ⟨Y, hβ, h_norm⟩ := h_system
  refine ⟨Y, fun ξ hξ hψ c h_le ↦ ellVal_le_of_norm_eq_mul_pow h_exponent
    Y.one_element_empty_ne_zero (Y.norm_groupRingEval_one_element_le_one ∅) (h_norm ξ hξ hψ) ?_⟩
  exact h_le.trans (by grw [hβ, add_assoc])

/-- The two critical-point measures construct a Stickelberger system whose
norm identity bounds the valuation of the critical ratio. -/
lemma _root_.GoodTwists.Selmer.exists_stickelbergerSystem_ellVal_le_of_criticalTwistMeasures
    {E : Type} [Field E] [CMType E] [EmbeddedNumberField E] [WeilData E]
    {p level : ℕ} [ThePrime p] [PadicIso p] [NeZero (p * level)]
    {allowed : Set (FinPlace E)} {pointUpper : ℕ} {weightUpper : ℝ}
    (h_outside : ∀ v ∉ badPlaces E (p * level),
      v ∉ placesDividing E p ∧ v ∉ allowed ∧ star v ∉ allowed)
    {w : FinPlace E} (hw : w ∈ allowed) (hw_star : star w ∉ allowed)
    (hℓ : w ∉ placesDividing E p)
    {pair : CriticalPair E allowed pointUpper weightUpper}
    (hw_ne : pair.tamePart w ≠ 1) (δ : ℤˣ)
    (atLargerPoint : 2 ≤ pair.z → TameChar E level → ℂ) (atOne : TameChar E level → ℂ)
    (h_larger : ∀ hz, pair.IsTwistMeasure {pair.z} 0 (atLargerPoint hz))
    (h_one : pair.z = 1 → pair.IsTwistMeasure {0, 1} 1 atOne) :
    ∃ Y : StickelbergerSystem p (badPlaces E (p * level)) w.isPlaceOver_placeOver.tameGenerator,
      ∀ ξ : Twist E level, IsAuxiliary (badPlaces E (p * level)) ξ.Q →
        IsFromU1 (placesDividing E p) ξ.Q ξ.invAvatar → ∀ c : ENNReal,
        ellVal (groupRingEval ξ.invAvatar (Y.element ξ.Q)) ≤ Y.β + c →
        ellVal (ιℓ (pair.ratio ξ.toTameChar δ)) ≤ 4 * ellVal (w.q - 1 : PadicAlgCl p) + c :=
  GoodTwists.Selmer.exists_stickelbergerSystem_ellVal_le_of_norm_eq
    (exponent := if pair.z = 1 then 2 else 1) (by split_ifs <;> simp)
    (GoodTwists.Selmer.exists_stickelbergerSystem_of_criticalTwistMeasures
      h_outside hw hw_star hℓ hw_ne δ atLargerPoint atOne h_larger h_one)

end New.Selmer
