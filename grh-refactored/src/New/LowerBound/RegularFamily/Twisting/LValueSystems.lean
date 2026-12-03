module

public import New.LowerBound.RegularFamily.Twisting.ClassSums
public import KeyTheorems.GoodTwists.Selmer.StickelbergerSystems

/-!
# The Stickelberger systems of the L-values

The integral measure of a ramified pair is mapped to the group rings of the class groups `Cl_Q`. Its
Euler factors give the norm relation, and its values at twists give the ratios of `L`-values. In
this file `ϑ` is the character of the system, `τ` a tame character and `ξ` a twist.

* `New.Data.CriticalPair.stickelbergerChar`: the character `ϑ` of the system.
* `New.Selmer.exists_stickelbergerSystem_β_le_and_norm_eq`: the system of a ramified pair and a
  sign.

Notions from other files:
* `GoodTwists.Selmer.StickelbergerSystem`: elements `Θ_Q` of the group rings of the class groups `Cl_Q`
  with a norm relation. Its number `β` is `v(1(Θ_∅)) + ∑_e 2 v(ϑ(g) - 1)`, over the exponents `e`,
  where `g` is the Galois element of the system and `v` is `ellVal`, the `p`-adic valuation
  truncated below at `0`.
* `admissibleBadPlaces D p`: for the data `D` (a number field `E` and primes `p₀`, `p₁`, `N`), the finite
  set of places of `E` dividing `p p₀ p₁ N`. A modulus is auxiliary if its places have prime norm
  and it is disjoint from this set, from the conjugate of this set and from its own conjugate.
* `New.Data.CriticalPair.ratio`: the ratio |L(z, (ντ^δ)⁻¹)| / |L(z, ν⁻¹)| for a tame character τ and
  a sign δ. Both L-functions omit the Euler factors at the chosen places and their conjugates; the
  numerator also omits those at the places of the modulus of τ and their conjugates.
* `CyclotomicTower.IsFromU1`: a Galois character `ψ` is a character for `Q` if `ψ(Art x) = η(x / x̄)` for an
  idele class character `η` of modulus `Q` that is trivial at the places over `p`.
* `New.Data.CriticalPair.IsTwistMeasure`: values, one for each tame character, that are an integral
  measure, take Euler factors when a place is added and give powers of the ratio at twists.

## Relation to the literature

See `New.GoodTwists.Twisting.TwistingTheorem` for related work.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

open New Finset WeilData HeckeChar Data AlgHeckeChar AutChar HasWeight Unitary
open scoped NumberField

namespace New.Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer
open GoodTwists.Selmer

variable {P : Parameters} {D : Data P} {p : ℕ} [ThePrime p] [PadicIso p]

omit [PadicIso p] in
/-- Let `p₀`, `p₁` and `N` be the three primes of the data `D` and `E` its number field. A place `v`
of `E` outside `admissibleBadPlaces D p`, the finite set of places dividing `p p₀ p₁ N`, does not lie over
`p`, and neither `v` nor its conjugate is chosen (the chosen places divide a fixed integer of norm
`p₀ p₁`). -/
lemma not_isChosen_of_notMem_badPlaces {v : FinPlace D.E} (hv : v ∉ admissibleBadPlaces D p) :
    (p : 𝓞 D.E) ∉ v.asIdeal ∧ ¬D.IsChosen v ∧ ¬D.IsChosen (star v) := by
  have h_bad : v ∉ placesDividing D.E p ∪ placesAboveM D :=
    fun h ↦ hv (placesDividing_union_subset_admissibleBadPlaces D p h)
  exact ⟨fun h ↦ h_bad (.inl h), fun h ↦ h_bad (.inr h.mem_placesAboveM),
    fun h ↦ h_bad (.inr (star_mem_placesAboveM.1 h.mem_placesAboveM))⟩

/-- A pair `pair = (ν, z)` consists of a character `ν` of `U(1)(𝔸)` and an integer `z`. For such a pair
and a sign `δ` this is `ϑ`: the `p`-adic Galois character (avatar) that class field theory attaches
to the algebraic Hecke character of `E` given by the base change of `ν ^ (-δ)`. -/
noncomputable def _root_.New.Data.CriticalPair.stickelbergerChar (pair : D.CriticalPair) (δ : ℤˣ) :
    AbsGal D →* (PadicAlgCl p)ˣ :=
  ((pair.hasWeight.zpow (-δ : ℤˣ)).toAlgebraic 0 0).avatar

omit [PadicIso p] in
/-- Let `pair = (ν, z)` be a pair, so that the residue characters of `ν` are trivial outside the chosen
places, and `δ` a sign. The algebraic Hecke character of the base change of `ν ^ (-δ)` to the field
`E` of the data `D` is unramified at every place outside `admissibleBadPlaces D p`, the places dividing
`p p₀ p₁ N`, where `p₀`, `p₁` and `N` are the three primes of `D`. -/
lemma charUnramifiedAt_zpow_neg_of_notMem_badPlaces (pair : D.CriticalPair) (δ : ℤˣ) {v : FinPlace D.E}
    (hv : v ∉ admissibleBadPlaces D p) :
    CharUnramifiedAt ((pair.hasWeight.zpow (-δ : ℤˣ)).toAlgebraic 0 0).character v := by
  obtain ⟨-, hv_not_chosen, hv_star_not_chosen⟩ := not_isChosen_of_notMem_badPlaces hv
  exact (pair.hasWeight.zpow _).charUnramifiedAt_toAlgebraic
    (by simp [pair.tamePart_eq_one, hv_not_chosen])
    (by simp [pair.tamePart_eq_one, hv_star_not_chosen]) 0 0

/-- Let `p` be a prime, `pair = (ν, z)` a pair and `δ` a sign, and let `ϑ = pair.stickelbergerChar δ` be
the `p`-adic Galois character attached to the base change of `ν ^ (-δ)` to the field `E` of the data
`D`. Then `ϑ` is trivial on the inertia groups at all places outside `admissibleBadPlaces D p`, the places
dividing `p p₀ p₁ N`, where `p₀`, `p₁` and `N` are the three primes of `D`. -/
lemma stickelbergerChar_eq_one_of_mem_inertiaAbove (pair : D.CriticalPair) (δ : ℤˣ) {g : AbsGal D}
    (hg : g ∈ inertiaAbove (admissibleBadPlaces D p : Set (FinPlace D.E))ᶜ) :
    pair.stickelbergerChar (p := p) δ g = 1 := by
  obtain ⟨v, hv, A, hA, hg⟩ := hg
  -- The class of `g` is the local Artin symbol of a unit `x` at `v`.
  obtain ⟨x, hx_unit, hx⟩ := hA.exists_localArtin_eq (inv_mem hg) 0
  have hx_one : ((pair.hasWeight.zpow (-δ : ℤˣ)).toAlgebraic 0 0).character (locIdele v x) = 1 :=
    charUnramifiedAt_zpow_neg_of_notMem_badPlaces pair δ hv x (by simpa using hx_unit)
  ext
  rw [CriticalPair.stickelbergerChar, avatar_localArtin _ hA
    (.inl (not_isChosen_of_notMem_badPlaces hv).1) hx,
    hx_one]
  simp

/-- Let `pair = (ν, z)` be a ramified pair: the residue characters of `ν` are nontrivial exactly at the
chosen places, which divide a fixed integer of norm `p₀ p₁`. Let `w` be a chosen place not above
`p`, let `δ` be a sign and let `ϑ = pair.stickelbergerChar δ` be the `p`-adic Galois character attached
to the base change of `ν ^ (-δ)`. At the tame generator of `w` (an inertia element) the value of
`ϑ` is not `1` and is a root of unity of order dividing `N w - 1`, with `N w` the norm of `w`. -/
lemma stickelbergerChar_tameGenerator_ne_one_and_pow_eq_one {w : FinPlace D.E} (hw : D.IsChosen w)
    (hℓ : w ∉ placesDividing D.E p) {pair : D.CriticalPair} (hp : pair.IsRamified) (δ : ℤˣ) :
    pair.stickelbergerChar (p := p) δ w.isPlaceOver_placeOver.tameGenerator ≠ 1 ∧
      pair.stickelbergerChar (p := p) δ w.isPlaceOver_placeOver.tameGenerator ^ (w.q - 1) = 1 := by
  -- `x` is a local unit with Artin symbol the tame generator; its residue `γ` generates the units
  -- of the residue field.
  obtain ⟨x, hx_mem, hx_art, hx_gen, hx_unit⟩ :=
    w.isPlaceOver_placeOver.exists_isTameUnit
  set γ : (ResField w)ˣ := (LocInt w).unitGroupToResidueFieldUnits ⟨x, hx_mem⟩
  have h_base : pair.character.baseChange.finPart (locIdele w x) = pair.tamePart w γ :=
    pair.hasWeight.baseChange_finPart_locIdele (fun h ↦ hw.not_star (h.substr hw))
      (pair.tamePart_eq_one _ hw.not_star) hx_unit
  have h_value : (pair.stickelbergerChar (p := p) δ w.isPlaceOver_placeOver.tameGenerator).1 =
      ιℓ (pair.tamePart w γ) ^ (-δ).1 := by
    simp [CriticalPair.stickelbergerChar,
      avatar_localArtin _ w.isPlaceOver_placeOver (.inl hℓ) hx_art,
      toAlgebraic, h_base]
  have hγ_ne : pair.tamePart w γ ≠ 1 := by simpa [MulChar.eq_iff hx_gen] using (hp w).2 hw
  have hγ_pow : pair.tamePart w γ ^ (w.q - 1) = 1 := by
    simp [← map_pow, ← Units.val_pow_eq_pow_val, ← card_ResField, ← Nat.card_units]
  simp only [Ne, Units.ext_iff, Units.val_pow_eq_pow_val, h_value, Units.val_one]
  -- As `δ` is a sign, both claims follow from those for `pair.tamePart w γ`.
  fin_cases δ <;> simp [← map_pow, ιℓ.map_eq_one_iff, hγ_ne, hγ_pow]

/-- Let `pair = (ν, z)` be a pair, `δ` a sign and `τ` a tame character: a character of `U(1)(𝔸)` of
weight `0` with residue characters trivial outside a finite set `τ.Q` of places, its modulus. Let
`ϑ = pair.stickelbergerChar δ` and `ψ = τ.invAvatar` be the `p`-adic Galois characters (avatars)
attached to the base changes of `ν ^ (-δ)` and `τ⁻¹` to `E`. Let `v` be a place not dividing
`p p₀ p₁ N`, with `v` and its conjugate outside `τ.Q`, and let `φ` be an arithmetic Frobenius
element at a place `A` over `v`. Then `ϑ(φ) ψ(φ) = ι(y) ^ δ`, where `ι` is the fixed isomorphism of
`ℂ` with `ℚ̄_p` and `y` is the value of the base change to `E` of `ν τ ^ δ` at the chosen
uniformiser at `v`. -/
lemma stickelbergerChar_mul_invAvatar_frob (pair : D.CriticalPair) (δ : ℤˣ) (τ : D.TameChar)
    {v : FinPlace D.E}
    (hv : v ∉ admissibleBadPlaces D p) (hvQ : v ∉ τ.Q) (hv'Q : star v ∉ τ.Q) {A : ClosurePlace}
    (hA : IsPlaceOver A v) {φ : AbsGal D} (hφ : IsFrob A v.q φ) :
    (pair.stickelbergerChar δ φ : PadicAlgCl p) * τ.invAvatar φ =
      ιℓ ((pair.character * τ.toAutChar ^ δ.1).baseChange.atUniformizer v) ^ δ.1 := by
  have hvℓ : (p : 𝓞 D.E) ∉ v.asIdeal := (not_isChosen_of_notMem_badPlaces hv).1
  -- After this substitution `φ` is a geometric Frobenius element, where the avatar is known.
  obtain ⟨φ, rfl⟩ := inv_surjective φ
  have h_unr_τ : CharUnramifiedAt (τ.hasWeight.inv.toAlgebraic 0 0).character v :=
    τ.hasWeight.inv.charUnramifiedAt_toAlgebraic
      (by simp [τ.tamePart_eq_one, hvQ]) (by simp [τ.tamePart_eq_one, hv'Q]) 0 0
  have h_ν : (pair.stickelbergerChar (p := p) δ φ⁻¹ : PadicAlgCl p) =
      (ιℓ (heckeCoeff ((pair.hasWeight.zpow (-δ : ℤˣ)).toAlgebraic 0 0).character ∅ v))⁻¹ := by
    rw [CriticalPair.stickelbergerChar,
      ← avatar_frob _ hA hvℓ (charUnramifiedAt_zpow_neg_of_notMem_badPlaces pair δ hv) hφ]
    simp
  have h_τ : τ.invAvatar (p := p) φ⁻¹ =
      (ιℓ (heckeCoeff (τ.hasWeight.inv.toAlgebraic 0 0).character ∅ v))⁻¹ := by
    simp [TameChar.invAvatar, avatar_frob _ hA hvℓ h_unr_τ hφ]
  rw [h_ν, h_τ]
  simp [heckeCoeff, toAlgebraic, mul_zpow, ← _root_.zpow_mul]

/-- Take the class of the finite part of the given norm-one adele. -/
noncomputable def finiteUnitaryClass (I : Finset (FinPlace D.E)) : unitary (𝔸 D.E) →* U1ClassGroup I :=
  (QuotientGroup.mk' _).comp
    (Unitary.map ⟨MonoidHom.snd _ _, by simp⟩).toMonoidHom

/-- A Hilbert–90 representative gives the same class as the finite part. -/
lemma finiteUnitaryClass_eq_divStarClass (I : Finset (FinPlace D.E)) {x : unitary (𝔸 D.E)}
    {y : (𝔸f D.E)ˣ}
    (hy : ((x / divStar (finIdeleIncl y) : unitary (𝔸 D.E)) : 𝔸 D.E).snd = 1) :
    finiteUnitaryClass I x = divStarClass I y := by
  let f : unitary (𝔸 D.E) →* unitary (𝔸f D.E) :=
    (Unitary.map ⟨MonoidHom.snd _ _, by simp⟩).toMonoidHom
  have h : f (x / divStar (finIdeleIncl y)) = 1 := Subtype.ext hy
  rw [map_div, div_eq_one] at h
  exact congrArg (QuotientGroup.mk' _) h

/-- Every tame character has the corresponding base-change value on a Hilbert–90 representative. -/
lemma finPart_baseChange_eq_of_snd_eq_one (x : unitary (𝔸 D.E)) {y : (𝔸f D.E)ˣ}
    (hy : ((x / divStar (finIdeleIncl y) : unitary (𝔸 D.E)) : 𝔸 D.E).snd = 1)
    (τ : D.TameChar) : τ.toAutChar.1 x = (τ.toAutChar.baseChange.finPart y).1 := by
  -- `τ` is trivial on `x / divStar y`, whose finite part is `1`, as its weight is `0`.
  have h_one : (τ.toAutChar.1 (x / divStar (finIdeleIncl y))).1 = 1 := by
    simpa using
      eq_of_mem_integralU1 τ.tamePart_eq_one τ.hasWeight.2 _ (mem_integralU1_of_snd_eq_one _ hy)
  change (τ.toAutChar.1 x).1 = (τ.toAutChar.1 (divStar (finIdeleIncl y))).1
  simpa [field] using h_one

omit [PadicIso p] in
/-- The power `τ ^ δ` of a tame character `τ`, as a tame character of modulus `I`, where `I` is an
auxiliary set outside which the residue characters of `τ` are trivial. -/
noncomputable abbrev _root_.New.Data.TameChar.zpowOfAuxiliary (τ : D.TameChar) (δ : ℤˣ)
    {I : Finset (FinPlace D.E)} (hI : IsAuxiliary (admissibleBadPlaces D p) I)
    (hτ : ∀ v : FinPlace D.E, v ∉ I → τ.tamePart v = 1) : D.TameChar :=
  tameCharOfAuxiliary I hI (⟨(τ.toAutChar, τ.tamePart), τ.hasWeight, hτ⟩ ^ δ.1)

/-- Read the supplied integral measure as a sum of classes of finite norm-one ideles. -/
noncomputable def measureAtAuxiliaryModulus (I : Finset (FinPlace D.E)) (δ : ℤˣ)
    {J : Type} [Fintype J] (u : J → unitary (𝔸 D.E)) (α : J → intQpBar p) :
    MonoidAlgebra (intQpBar p) (U1ClassGroup I) :=
  ∑ j, .single (finiteUnitaryClass I (u j ^ (-δ.1))) (α j)

/-- Let `F` be a function on tame characters `τ` that is an integral measure: on each modulus `I` it
is `τ ↦ ∑ j, α j τ(u j)` for finitely many points `u j` and coefficients `α j` that are integral
away from the norm of `I`. Write `Cl_I` for `U1ClassGroup I`, the finite ideles `x` of `E` with
`x x̄ = 1` modulo those in `Eˣ` and the units `≡ 1` at `I`, and `ι` for the isomorphism of `ℂ` with
`ℚ̄_p`. There are elements `Θ_I` of the group rings of the `Cl_I` such that `Θ_∅` has the value
`ι F(1)` at the trivial character and the following holds. Let `I` be auxiliary: its places have
prime norm, and it is disjoint from the places dividing `p p₀ p₁ N`, their conjugates and its own
conjugate. Let the residue characters of `τ` be trivial outside `I`, and let `ψ`, the `p`-adic
Galois character of `τ⁻¹`, be a character for `I` (`IsFromU1`): `ψ(Art x) = η(x / x̄)` for an idele
class character `η` of modulus `I` trivial at the places over `p`. Then `ψ(Θ_I) = ι F(τ ^ δ)`, where
`τ ^ δ` is regarded as a tame character of modulus `I` (`zpowOfAuxiliary`). -/
lemma exists_groupRingEval_eq_of_isIntegralMeasure {F : D.TameChar → ℂ}
    (hF : ∀ τ : D.TameChar, τ.IsIntegralMeasure F) (δ : ℤˣ) :
    ∃ Θ : ∀ I : Finset (FinPlace D.E), MonoidAlgebra (intQpBar p) (U1ClassGroup I),
      groupRingEval (1 : AbsGal D →* PadicAlgCl p) (Θ ∅) = ιℓ (F .one) ∧
      ∀ (I : Finset (FinPlace D.E)) (hI : IsAuxiliary (admissibleBadPlaces D p) I) (τ : D.TameChar)
        (hτ : ∀ v : FinPlace D.E, v ∉ I → τ.tamePart v = 1),
        IsFromU1 (placesDividing D.E p) I τ.invAvatar →
          groupRingEval τ.invAvatar (Θ I) = ιℓ (F (τ.zpowOfAuxiliary δ hI hτ)) := by
  classical
  -- At an auxiliary modulus `I`, the measure is given by points `u j` and coefficients `α j`.
  have h_meas (I : Finset (FinPlace D.E)) (hI : IsAuxiliary (admissibleBadPlaces D p) I) :
      ∃ (J : Type) (_ : Fintype J) (u : J → unitary (𝔸 D.E)) (α : J → ℂ),
        (∀ j, α j ∈ Seesaw.integralAway (∏ v ∈ I, v.q)) ∧
        ∀ τ : D.TameChar, τ.Q = I → F τ = ∑ j, α j * τ.toAutChar.1 (u j) :=
    hF (tameCharOfAuxiliary I hI 1)
  choose J _ u α hα h_sum using h_meas
  -- The coefficients are integral at `ιℓ`, since the places of `I` have norm prime to `p`.
  have hα_int (I : Finset (FinPlace D.E)) (hI : IsAuxiliary (admissibleBadPlaces D p) I) (j : J I hI) :
      ‖ιℓ (α I hI j)‖ ≤ 1 := by
    simpa using hα I hI j p (coprime_prod_q_of_isAuxiliary hI).1 (complexToCp ιℓ)
  -- `Θ I` is the image of the combination of points under `u ↦ u ^ (-δ)`.
  let Θ (I : Finset (FinPlace D.E)) : MonoidAlgebra (intQpBar p) (U1ClassGroup I) :=
    if hI : IsAuxiliary (admissibleBadPlaces D p) I then
      measureAtAuxiliaryModulus I δ (u I hI) (fun j ↦ ⟨ιℓ (α I hI j), hα_int I hI j⟩)
    else 0
  have hΘ (I : Finset (FinPlace D.E)) (hI : IsAuxiliary (admissibleBadPlaces D p) I)
      (ψ : AbsGal D →* PadicAlgCl p) : groupRingEval ψ (Θ I) =
        ∑ j, ιℓ (α I hI j) * ψ (galoisLift (finiteUnitaryClass I (u I hI j ^ (-δ.1)))) := by
    simp only [Θ, dite_eq_left hI, measureAtAuxiliaryModulus, groupRingEval_sum_single]
    rfl
  refine ⟨Θ, ?_, fun I hI τ hτ hψ ↦ ?_⟩
  · simp [hΘ ∅ (nofun : IsAuxiliary (admissibleBadPlaces D p) ∅), h_sum ∅ nofun,
      toAutChar_one_and_toTwist_one_and_Q_one]
  · have h_lift (z : (𝔸f D.E)ˣ) : τ.invAvatar (galoisLift (divStarClass I z)) =
        ιℓ (τ.toAutChar.baseChange.finPart z)⁻¹ :=
      (hψ.apply_galoisLift (Quotient.out_eq _).symm).trans
        (invAvatar_eq_of_artinMap_eq (Quotient.out_eq _).symm)
    have h_char (j : J I hI) :
        τ.invAvatar (galoisLift (finiteUnitaryClass I (u I hI j ^ (-δ.1)))) =
          ιℓ ((τ.zpowOfAuxiliary δ hI hτ).toAutChar.1 (u I hI j)).1 := by
      obtain ⟨y, hy⟩ := exists_snd_div_divStar_finIdeleIncl_eq_one (u I hI j)
      have h_class : finiteUnitaryClass I (u I hI j ^ (-δ.1)) = divStarClass I (y ^ (-δ.1)) := by
        rw [map_zpow, finiteUnitaryClass_eq_divStarClass I hy, map_zpow]
      have hy' := finPart_baseChange_eq_of_snd_eq_one (u I hI j) hy
      rw [h_class, h_lift, hy']
      simp
    rw [hΘ I hI, h_sum I hI _ rfl]
    simp only [map_sum, map_mul, h_char]

/-- Let `pair = (ν, z)` be a ramified pair (the residue characters of `ν` are nontrivial exactly at the
chosen places), `δ` a sign, `w` a chosen place not above `p` and `ϑ = pair.stickelbergerChar δ`, the
`p`-adic Galois character attached to the base change of `ν ^ (-δ)`. At the tame generator `g₀` of
`w` the valuation `ellVal` of `ϑ(g₀) - 1` is at most that of `N w - 1`, with `N w` the norm of
`w`. -/
lemma ellVal_stickelbergerChar_tameGenerator_sub_one_le {w : FinPlace D.E} (hw : D.IsChosen w)
    (hℓ : w ∉ placesDividing D.E p) {pair : D.CriticalPair} (hp : pair.IsRamified) (δ : ℤˣ) :
    ellVal (pair.stickelbergerChar δ w.isPlaceOver_placeOver.tameGenerator - 1 : PadicAlgCl p) ≤
      ellVal (w.q - 1 : PadicAlgCl p) := by
  obtain ⟨hϑ_ne, hϑ_pow⟩ := stickelbergerChar_tameGenerator_ne_one_and_pow_eq_one hw hℓ hp δ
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
lemma apply_insert_eq_mul_eulerFactor {pair : D.CriticalPair} {K : Finset ℕ} {m : ℕ}
    {F : D.TameChar → ℂ} (hF : pair.IsTwistMeasure K m F) (δ : ℤˣ) (τ : D.TameChar) {v : FinPlace D.E}
    (hv : v ∉ τ.Q) (hQ : IsAuxiliary (admissibleBadPlaces D p) τ.Q)
    (hQ_insert : IsAuxiliary (admissibleBadPlaces D p) (insert v τ.Q))
    (hτ : ∀ u : FinPlace D.E, u ∉ insert v τ.Q → τ.tamePart u = 1)
    {A : ClosurePlace} (hA : IsPlaceOver A v) {φ : AbsGal D} (hφ : IsFrob A v.q φ) :
    ιℓ (F (τ.zpowOfAuxiliary δ hQ_insert hτ)) =
      ιℓ (F (τ.zpowOfAuxiliary δ hQ τ.tamePart_eq_one)) *
        eulerFactor (K.toList.map Nat.cast)
          ((pair.stickelbergerChar δ φ : PadicAlgCl p) * τ.invAvatar φ) v.q := by
  obtain ⟨hv_bad, -, hv_star, -⟩ := hQ_insert v (mem_insert_self v τ.Q)
  have h_insert : F (τ.zpowOfAuxiliary δ hQ_insert hτ) =
      F (τ.zpowOfAuxiliary δ hQ τ.tamePart_eq_one) * ∏ l ∈ K, ∏ ε : ℤˣ,
        (1 - (pair.character * τ.toAutChar ^ δ.1).baseChange.atUniformizer v ^ ε.val / v.q ^ l) :=
    hF.apply_insert _ _ v hv rfl rfl rfl
  rw [h_insert, map_mul, stickelbergerChar_mul_invAvatar_frob pair δ τ hv_bad hv
    (notMem_mono (subset_insert v τ.Q) hv_star) hA hφ, eulerFactor_zpow_units]
  simp [eulerFactor, div_eq_mul_inv]

/-- Let `pair = (ν, z)` be a pair and `F` a twist measure of `pair` with parameter `m`: at a twist `ξ` of
modulus `Q` it has the value `F(1) (N Q) ^ m r(ξ) ^ (m + 1)`, where
`r(ξ) = |L(z, (ν ξ)⁻¹)| / |L(z, ν⁻¹)|` is the ratio of `L`-values without Euler factors at the
chosen places and, above, at `Q`. A twist is a tame character whose residue characters are
nontrivial at every place of the modulus. If `Q` is auxiliary, then `N Q` is an `p`-adic unit, and
the norm of `ι F(ξ ^ δ)` is that of `ι F(1)` times the `(m + 1)`-th power of that of `pair.ratio ξ δ`,
the ratio `r(ξ ^ δ)`. -/
lemma norm_apply_twist {pair : D.CriticalPair} {K : Finset ℕ} {m : ℕ} {F : D.TameChar → ℂ}
    (hF : pair.IsTwistMeasure K m F) (δ : ℤˣ) (ξ : D.Twist)
    (hξ : IsAuxiliary (admissibleBadPlaces D p) ξ.Q) :
    ‖ιℓ (F (ξ.toTameChar.zpowOfAuxiliary δ hξ ξ.tamePart_eq_one))‖ =
      ‖ιℓ (F .one)‖ * ‖ιℓ (pair.ratio ξ δ)‖ ^ (m + 1) := by
  -- `ξ ^ δ` is again a twist.
  have h_ne : ∀ u ∈ ξ.Q, (ξ.toTameChar.zpowOfAuxiliary δ hξ ξ.tamePart_eq_one).tamePart u ≠ 1 := by
    fin_cases δ <;> simpa using ξ.tamePart_ne_one
  rw [hF.apply_twist ⟨_, h_ne⟩]
  -- The norm of the modulus is an `p`-adic unit. `-Nat.cast_prod` and `-map_div₀` keep it and the
  -- ratio in one piece.
  simp [(coprime_prod_q_of_isAuxiliary hξ).1.norm_natCast_eq_one, CriticalPair.ratio,
    -Nat.cast_prod,
    -map_div₀]

open scoped Classical in
/-- Assemble the system from the elements realizing the prescribed twist measure. -/
noncomputable def stickelbergerOfTwistMeasure {w : FinPlace D.E} (hw : D.IsChosen w)
    (hℓ : w ∉ placesDividing D.E p) {pair : D.CriticalPair} (hp : pair.IsRamified) (δ : ℤˣ)
    {F : D.TameChar → ℂ} {K : Finset ℕ} {m : ℕ} (hF : pair.IsTwistMeasure K m F)
    (Θ : ∀ I : Finset (FinPlace D.E), MonoidAlgebra (intQpBar p) (U1ClassGroup I))
    (hΘ_one : groupRingEval (1 : AbsGal D →* PadicAlgCl p) (Θ ∅) = ιℓ (F .one))
    (hΘ : ∀ (I : Finset (FinPlace D.E)) (hI : IsAuxiliary (admissibleBadPlaces D p) I) (τ : D.TameChar)
      (hτ : ∀ v : FinPlace D.E, v ∉ I → τ.tamePart v = 1),
      IsFromU1 (placesDividing D.E p) I τ.invAvatar →
        groupRingEval τ.invAvatar (Θ I) = ιℓ (F (τ.zpowOfAuxiliary δ hI hτ))) :
    StickelbergerSystem p (admissibleBadPlaces D p) w.isPlaceOver_placeOver.tameGenerator where
  twistChar := pair.stickelbergerChar δ
  continuous_twistChar := continuous_avatar _
  unramified := fun _ ↦ stickelbergerChar_eq_one_of_mem_inertiaAbove pair δ
  twistChar_apply_ne_one := (stickelbergerChar_tameGenerator_ne_one_and_pow_eq_one hw hℓ hp δ).1
  exponents := K.toList.map Nat.cast
  element := Θ
  one_element_empty_ne_zero := by simpa [hΘ_one] using hF.apply_one_ne_zero
  element_insert Q v hv hQ_insert ψ hψ A hA φ hφ := by
    have hQ : IsAuxiliary (admissibleBadPlaces D p) Q := hQ_insert.mono (subset_insert v Q)
    obtain ⟨τ, rfl, rfl⟩ := exists_tameChar_invAvatar_eq hQ hψ
    have hτ : ∀ u ∉ insert v τ.Q, τ.tamePart u = 1 := by simp +contextual [τ.tamePart_eq_one]
    rw [hΘ _ hQ_insert τ hτ (hψ.mono (coe_subset.2 (subset_insert v τ.Q))),
      hΘ _ hQ τ τ.tamePart_eq_one hψ]
    exact apply_insert_eq_mul_eulerFactor hF δ τ hv hQ hQ_insert hτ hA hφ

/-- Let `D` be the data, `p` a prime with an isomorphism `ιℓ` of `ℂ` with `ℚ̄_p` (`PadicIso p`), `δ`
a sign, and `pair = (ν, z)` a ramified pair: the residue characters of the character `ν` of `U(1)(𝔸)`
are nontrivial exactly at the chosen places, which divide a fixed integer of norm `p₀ p₁`. Let `w`
be a chosen place not above `p` and `g₀` its tame generator, an inertia element.

Then there is a Stickelberger system for `admissibleBadPlaces D p` and `g₀`: a Galois character `ϑ`, exponents
`e`, and for every finite set `Q` of places an element `Θ_Q` of the group ring of the class group
`Cl_Q` of `U(1)` of modulus `Q`, such that adding a place to `Q` multiplies the values by Euler
factors in `ϑ` and the `e`. Its number `β = v(1(Θ_∅)) + ∑_e 2 v(ϑ(g₀) - 1)`, with `v = ellVal` the
`p`-adic valuation truncated below at `0`, is at most `v(1(Θ_∅)) + 4 v(N w - 1)`.

Let `ξ` be a twist (a weight `0` character of `U(1)(𝔸)` with residue characters nontrivial exactly
at a finite set `Q`, its modulus). Suppose that `Q` is auxiliary and that `ψ`, the `p`-adic Galois
character of `ξ⁻¹`, is a character for `Q`. Let `r = pair.ratio ξ δ`, the ratio
`|L(z, (ν ξ^δ)⁻¹)| / |L(z, ν⁻¹)|` without Euler factors at chosen places and, above, at `Q`. Then
`‖ψ(Θ_Q)‖ = ‖1(Θ_∅)‖ ‖ιℓ(r)‖ ^ i`, where `i = 2` if `z = 1` and `i = 1` otherwise. -/
theorem exists_stickelbergerSystem_β_le_and_norm_eq {w : FinPlace D.E} (hw : D.IsChosen w)
    (hℓ : w ∉ placesDividing D.E p) {pair : D.CriticalPair} (hp : pair.IsRamified) (δ : ℤˣ) :
    ∃ Y : StickelbergerSystem p (admissibleBadPlaces D p) w.isPlaceOver_placeOver.tameGenerator,
      Y.β ≤ ellVal (groupRingEval (1 : AbsGal D →* PadicAlgCl p) (Y.element ∅)) +
        4 * ellVal (w.q - 1 : PadicAlgCl p) ∧
      ∀ ξ : D.Twist, IsAuxiliary (admissibleBadPlaces D p) ξ.Q →
        IsFromU1 (placesDividing D.E p) ξ.Q ξ.invAvatar →
        ‖groupRingEval ξ.invAvatar (Y.element ξ.Q)‖ =
          ‖groupRingEval (1 : AbsGal D →* PadicAlgCl p) (Y.element ∅)‖ *
            ‖ιℓ (pair.ratio ξ δ)‖ ^ (if pair.z = 1 then 2 else 1) := by
  classical
  -- The elements come from an integral measure `F`, the norm relation from its Euler factors and
  -- the norms at twists from its values there.
  set K : Finset ℕ := if pair.z = 1 then {0, 1} else {pair.z} with hK
  let F := CriticalPair.criticalTwistMeasure pair
  obtain ⟨-, hF : pair.IsTwistMeasure K (if pair.z = 1 then 1 else 0) F⟩ :=
    CriticalPair.criticalTwistMeasure_spec hp
  obtain ⟨Θ, hΘ_one, hΘ⟩ := exists_groupRingEval_eq_of_isIntegralMeasure (p := p)
    hF.isIntegralMeasure δ
  let Y := stickelbergerOfTwistMeasure hw hℓ hp δ hF Θ hΘ_one hΘ
  refine ⟨Y, ?_, fun ξ hξ hψ ↦ ?_⟩
  · -- The bound for `β`: there are at most two exponents.
    have h_card : #K ≤ 2 := by
      rw [hK]
      split_ifs
      · exact card_le_two
      · simp
    change
      ellVal (groupRingEval (1 : AbsGal D →* PadicAlgCl p) (Θ ∅)) +
        (K.toList.map (Nat.cast : ℕ → ℤ)).length *
          (2 * ellVal (pair.stickelbergerChar δ w.isPlaceOver_placeOver.tameGenerator - 1 :
            PadicAlgCl p)) ≤
      ellVal (groupRingEval (1 : AbsGal D →* PadicAlgCl p) (Θ ∅)) +
        4 * ellVal (w.q - 1 : PadicAlgCl p)
    refine add_le_add le_rfl ?_
    calc ((K.toList.map (Nat.cast : ℕ → ℤ)).length : ENNReal) *
          (2 * ellVal (pair.stickelbergerChar δ w.isPlaceOver_placeOver.tameGenerator - 1 :
            PadicAlgCl p))
        ≤ 2 * (2 * ellVal (w.q - 1 : PadicAlgCl p)) := by
          gcongr
          · simpa using h_card
          · exact ellVal_stickelbergerChar_tameGenerator_sub_one_le hw hℓ hp δ
      _ = 4 * ellVal (w.q - 1 : PadicAlgCl p) := by ring
  · -- The norms at twists.
    have h_exp : (if pair.z = 1 then 1 else 0) + 1 = if pair.z = 1 then 2 else 1 := by
      split_ifs <;> rfl
    simp only [Y, stickelbergerOfTwistMeasure, hΘ_one, hΘ ξ.Q hξ ξ ξ.tamePart_eq_one hψ, norm_apply_twist hF δ ξ hξ, h_exp]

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

/-- Let `D` be the data, `p` a prime with an isomorphism `ιℓ` of `ℂ` with `ℚ̄_p` (`PadicIso p`), and
`v = ellVal` the `p`-adic valuation truncated below at `0`. Let `δ` be a sign, `pair = (ν, z)` a
ramified pair (residue characters of `ν` nontrivial exactly at the chosen places) and `w` a chosen
place not above `p`.

There is a Stickelberger system, with number `β = v(1(Θ_∅)) + ∑_e 2 v(ϑ(g₀) - 1)` (`e` over the
Euler exponents, `g₀` the tame generator of `w`), with the following property. Let `ξ` be a twist
(residue characters nontrivial exactly at its modulus `Q`) such that `Q` is auxiliary and the Galois
character `ψ` of `ξ⁻¹` is a character for `Q`. If `v(ψ(Θ_Q)) ≤ β + c`, then
`v(ιℓ(r)) ≤ 4 v(w.q - 1) + c`, where `w.q` is the norm of `w`, for the ratio
`r = |L(z, (ν ξ^δ)⁻¹)| / |L(z, ν⁻¹)|` of `L`-values without Euler factors at chosen places and,
above, at `Q` (`pair.ratio ξ δ`). -/
lemma exists_stickelbergerSystem_ellVal_ratio_le {w : FinPlace D.E} (hw : D.IsChosen w)
    (hℓ : w ∉ placesDividing D.E p) {pair : D.CriticalPair} (hp : pair.IsRamified) (δ : ℤˣ) :
    ∃ Y : StickelbergerSystem p (admissibleBadPlaces D p) w.isPlaceOver_placeOver.tameGenerator,
      ∀ ξ : D.Twist, IsAuxiliary (admissibleBadPlaces D p) ξ.Q →
        IsFromU1 (placesDividing D.E p) ξ.Q ξ.invAvatar → ∀ c : ENNReal,
        ellVal (groupRingEval ξ.invAvatar (Y.element ξ.Q)) ≤ Y.β + c →
        ellVal (ιℓ (pair.ratio ξ δ)) ≤ 4 * ellVal (w.q - 1 : PadicAlgCl p) + c := by
  obtain ⟨Y, hβ, hY⟩ := exists_stickelbergerSystem_β_le_and_norm_eq hw hℓ hp δ
  refine ⟨Y, fun ξ hξ hψ c h_le ↦ ellVal_le_of_norm_eq_mul_pow (by split_ifs <;> simp)
    Y.one_element_empty_ne_zero (Y.norm_groupRingEval_one_element_le_one ∅) (hY ξ hξ hψ) ?_⟩
  exact h_le.trans (by grw [hβ, add_assoc])

end New.Selmer
