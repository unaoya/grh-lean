module

public import New.LowerBound.RegularFamily.LevelGroupOrders
public import NumberTheory.NumberFields.ClassField.Places.LargeResidueField
public import New.LowerBound.RegularFamily.LocalExponents
public import KeyTheorems.GoodTwists.Selmer.AuxiliaryTwists
public import KeyTheorems.GoodTwists.Selmer.DivisibleTwists
public import New.LowerBound.RegularFamily.Twisting.LValueSystems
public import New.LowerBound.RegularFamily.Twisting.MainSummands

/-!
# The twisting theorem

The general twisting theorem is applied to the Selmer data of finitely many representations of
main-summand type and to the Stickelberger systems of the ramified pairs, and the Galois character
it gives is read as the `p`-adic avatar of a tame character.

* `GoodTwists.Selmer.SelmerDatum.TwistedLengthLe.hasDivisibleSelmerLengthLe`: a bound for the twisted
  Selmer group of a datum bounds the crystalline Selmer group of the twisted representation.
* `New.Selmer.exists_mFoldTwist_hasDivisibleSelmerLengthLe`: one tame character whose first `D.m`
  powers have small ramification, short Selmer groups on the main summands, and ratios of `L`-values
  of small valuation.

Notions from other files:
* `GoodTwists.Selmer.HasDivisibleSelmerLengthLe`: a bound for the length of the Selmer group of a twisted
  representation with coefficients in `Frac(O) / O`.
* `GoodTwists.Selmer.IsConjSelfDualWithInertiaBounds`: the hypotheses on an `p`-adic representation of the Galois group
  of `D.E` under which its Selmer groups are estimated.
* `GoodTwists.Selmer.SelmerDatum`: a lattice `T` with Galois action, local conditions and an inertial
  element that acts by a scalar.
* `twistRamificationAllowance`, `twistedSelmerLengthBound`, and `inverseRatioValuationBound`:
  the geometric, Selmer length and inverse-ratio allowances at each prime.
* `New.Data.MFoldTwist`: a tame character whose tame part has non-trivial `n`-th power at every
  place of its modulus `Q`, for `1 ≤ n ≤ D.m`.
* `New.Data.CriticalPair.ratio`: the ratio `|L(z, (νϑ^s)⁻¹)| / |L(z, ν⁻¹)|` for a sign `s`, without
  the Euler factors at the chosen places, the modulus and their conjugates.

## Relation to the literature

For finitely many main summands of Galois representations of lifts, one finite-order anticyclotomic
twist ramified at new primes makes, for each of its first m powers, all Selmer groups short and the
ratios of twisted to untwisted Hecke values barely divisible by p. This limits congruences. Twists
of p-power order at new primes that kill a Selmer group or keep L-values barely divisible are known
in the literature. Related work: Mazur–Rubin, Diophantine stability, 2018; Kriz–Nordentoft,
Horizontal p-adic L-functions, 2023; Hida, Non-vanishing modulo p of Hecke L-values, 2004.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open GoodTwists

namespace New.Selmer
open ClassField.Selmer CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer ThetaLift.Selmer
open GoodTwists.Selmer

open Filter Real

open scoped NNReal ENNReal

section Lemmas

open Matrix Module Finsupp Finset CoeffRing Subalgebra RingHom

/-- If the image of a complex number `x` under `ιℓ : ℂ ≃ ℚ̄_p` has `p`-adic valuation at most `c`,
then the image of `x⁻¹` has norm at most `p ^ c`. -/
lemma norm_inv_le_exp_of_ellVal_le {p : ℕ} [ThePrime p] {ι : PadicIso p} {x : ℂ} {c : ℝ≥0}
    (h_val : ellVal (ιℓ x : PadicAlgCl p) ≤ c) :
    ‖(ιℓ x⁻¹ : PadicAlgCl p)‖ ≤ exp (c * log p) := by
  have hℓ : (0 : ℝ) < p := Nat.cast_pos.2 (NeZero.pos p)
  have h_norm : (p : ℝ) ^ (-(c : ℝ)) ≤ ‖(ιℓ x : PadicAlgCl p)‖ := ellVal_le_iff.1 h_val
  rw [rpow_neg hℓ.le] at h_norm
  rw [map_inv₀, norm_inv, mul_comm, ← rpow_def_of_pos hℓ]
  exact inv_le_of_inv_le₀ (rpow_pos_of_pos hℓ c) h_norm

/-- For a tame character `τ` and `j : ℕ`, `(τ.pow j).invAvatar`, the `p`-adic Galois character
attached to the inverse of `τ ^ j`, is the `j`-th power of `τ.invAvatar`. -/
lemma invAvatar_pow {p : ℕ} [ThePrime p] {P : Parameters} {D : Data P} [PadicIso p]
    (τ : D.TameChar) (j : ℕ) :
    (τ.pow j).invAvatar = (τ.invAvatar : AbsGal D →* PadicAlgCl p) ^ j := by
  ext g
  -- Both sides are computed on Artin symbols, which exhaust the abelianised Galois group.
  obtain ⟨x, hx⟩ := artinMap_surjective (AbsGal D) g
  simp [Data.TameChar.pow, invAvatar_eq_of_artinMap_eq hx]

/-- Let `τ` be a character of `U(1)(𝔸)` of weight `0` for the CM field `D.E` whose tame part, a
character `τ.tamePart w` of the residue field at each finite place `w`, is supported on `τ.Q`. Let
`τ.invAvatar` be the `p`-adic Galois character that class field theory and the fixed isomorphism
`ℂ ≃ ℚ̄_p` attach to the base change of `τ⁻¹` to `D.E`. If it is non-trivial at an element `g` of an
inertia group above a place `w` of `τ.Q`, then the tame part of `τ` at `w` is non-trivial. -/
lemma tamePart_ne_one_of_invAvatar_ne_one {p : ℕ} [ThePrime p] {P : Parameters} {D : Data P}
    [PadicIso p] (τ : D.TameChar) {w : FinPlace D.E}
    (hw : w ∈ τ.Q) {g : AbsGal D} (hg : g ∈ inertiaAbove ({w} : Set (FinPlace D.E)))
    (h_ne : (τ.invAvatar : AbsGal D →* PadicAlgCl p) g ≠ 1) : τ.tamePart w ≠ 1 := by
  intro h_triv
  obtain ⟨w', hw', A, hA, hgA⟩ := hg
  obtain rfl : w' = w := hw'
  have h_unr : CharUnramifiedAt τ.toAutChar.baseChange.finPart w' :=
    τ.hasWeight.charUnramifiedAt h_triv (τ.tamePart_eq_one (star w') (τ.star_notMem w' hw))
  apply h_ne
  refine hA.of_artinAt_units hgA (P := fun g' ↦ τ.invAvatar g' = 1) (fun x hx g' h_art ↦ ?_)
  have h_global : artinMap (AbsGal D) (locIdele w' x) = g' := by
    rw [artinMap_locIdele, h_art]
  simp [invAvatar_eq_of_artinMap_eq h_global, h_unr x hx]

open IsDiscreteValuationRing in
/-- Let `D` be admissible data, with CM field `D.E` and primes `p₀, p₁`, and let `admissibleBadPlaces D p` be
the places dividing `p p₀ p₁ D.N`. Fix an isomorphism `ℂ ≃ ℚ̄_p` and finitely many `p`-adic
representations `R i` of the Galois group of `D.E` that satisfy `IsConjSelfDualWithInertiaBounds`. Let `w` be a
chosen place, that is, one dividing the factor `D.piM` of `p₀ p₁`, prime to `p`. Let
`c = (4 f + 3) · D.r · v(D.chosenGroupOrder)`, where `f = D.f` is the number of infinite places of
`D.E`, `v` is the `p`-adic valuation and `D.chosenGroupOrder` is the product of the orders of
`GL (D.r * D.t)` over the residue fields of the chosen places. Over some coefficient ring `O` every
`R i` has a lattice that carries a Selmer datum `T i` for the bad places and a generator `g₀` of
tame inertia at `w`. It is unramified outside `p p₀ p₁` and its local conditions are the crystalline
ones. Its error term `(T i).β`, a sum of a global term and of local terms among which is the
valuation of `det((T i).ρ g₀ - 1)`, is at most `c` when `O / p` is given length `1`. Finally
`IsTorsionLevel T (c + 2)` holds: `c + 2` exceeds each such `β` by more than `1`, and the residue
field of `O` has more than `2 rank(T i) len(O / p ^ (c + 2)) + 1` elements. -/
lemma exists_selmerData_isTorsionLevel {p : ℕ} [ThePrime p] {P : Parameters} {D : Data P}
    [PadicIso p] {I : Type} [Finite I] {r : I → Type}
    [∀ i : I, Fintype (r i)] [∀ i : I, DecidableEq (r i)] {R : ∀ i : I, GalRep p D.E (r i)}
    (hR : ∀ i : I, ∃ (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ), AdmissibleMainSummandLike D t J (R i))
    {w : FinPlace D.E} (hw : D.IsChosen w) (hwℓ : w ∈ placesAboveM D \ placesDividing D.E p)
    {c : ℕ} (hc : c = (4 * D.f + 3) * D.r * padicValNat p D.chosenGroupOrder) :
    ∃ (O : CoeffRing p) (T : ∀ i : I,
        SelmerDatum p (admissibleBadPlaces D p) w.isPlaceOver_placeOver.tameGenerator O (r i)),
      (∀ i : I, IsLatticeIn (R i) (T i).ρ) ∧
      (∀ i : I, ((T i).places : Set (FinPlace D.E)) = placesDividing D.E p ∪ placesAboveM D) ∧
      (∀ i : I, (T i).localRelations = crysRelations (T i).ρ) ∧
      (∀ i : I, O.normLength (T i).β ≤ c) ∧
      IsTorsionLevel T (c + 2) := by
  choose t J h_main using hR
  have h_rank (i : I) : Fintype.card (r i) ≤ D.r := (h_main i).rank_mem.2
  -- All large rings carry the data, and arbitrarily large ones have a large residue field.
  have h_large : ∀ᶠ O : CoeffRing p in atTop, ∀ i : I,
      ∃ T : SelmerDatum p (admissibleBadPlaces D p) w.isPlaceOver_placeOver.tameGenerator O (r i),
        IsLatticeIn (R i) T.ρ ∧
        ↑T.places = placesDividing D.E p ∪ placesAboveM D ∧
        T.localRelations = crysRelations T.ρ ∧
        O.normLength T.β ≤
          (4 * D.f + 3) * Fintype.card (r i) * padicValNat p D.chosenGroupOrder :=
    eventually_all.2 fun i ↦ (h_main i).eventually_exists_selmerDatum hw hwℓ
  obtain ⟨O, h_card, h_data⟩ :=
    ((frequently_lt_card_residueField p (2 * D.r * (c + 2))).and_eventually h_large).exists
  choose T h_lattice h_places h_crys hβ using h_data
  have hβ_le (i : I) : O.normLength (T i).β ≤ c := by
    grw [hβ i, h_rank i]
    simp [hc]
  have hβ_lt (i : I) : O.normLength (T i).β + 1 < (c + 2 : ℕ) := by
    grw [hβ_le i]
    exact_mod_cast (c + 1).lt_succ_self
  have h_room (i : I) : 2 * Fintype.card (r i) * addVal O (p ^ (c + 2)) + 1 ≤
      (2 * D.r * (c + 2) : ℕ) * addVal O p + 1 := by
    rw [addVal_pow, nsmul_eq_mul, ← mul_assoc]
    gcongr
    exact_mod_cast Nat.mul_le_mul_right (c + 2) (Nat.mul_le_mul_left 2 (h_rank i))
  exact ⟨O, T, h_lattice, h_places, h_crys, hβ_le, hβ_lt, fun i ↦ (h_room i).trans_lt h_card⟩

end Lemmas

/-- The twisting theorem. Let `D` be admissible data for the parameters `P` (a modulus and the field
`K = ℚ(√-d)`), with CM field `D.E`, primes `p₀, p₁` and level `D.N`. The bad places are those
dividing `p p₀ p₁ D.N`; the chosen places are those dividing the factor `D.piM` of `p₀ p₁` from `K`.
Fix an isomorphism `ιℓ : ℂ ≃ ℚ̄_p` (the datum `ι`) and finitely many `p`-adic representations `R i`
of the Galois group of `D.E` that satisfy `AdmissibleMainSummandLike D t J` for some `t` and `J`:
`R^c ≅ R^∨(1 - t)`, `J` gives the jumps at the complex embeddings, the image is large and inertia
above `p₀ p₁` is controlled. Let
`ε = 2 ^ (-p)` and `e'_p = (4 D.f + 3) D.r v(D.chosenGroupOrder) + ε`, with `v` the `p`-adic
valuation. Then there is a character `τ` of `U(1)(𝔸)` of weight `0`, tamely ramified on a finite set
`Q` of places, such that each power `ξ = τ ^ j` with `1 ≤ j ≤ D.m` is ramified at every place of
`Q = ξ.Q` (`D.MFoldTwist`) and satisfies:
* the `p`-adic Galois character `ψ = ξ.invAvatar` attached to `ξ⁻¹` is anticyclotomic and trivial
  above `p`; the places of `Q` have prime norm, and `Q`, `Q̄` and the bad places are pairwise
  disjoint; `∑ v(ψ γ_w - 1) ≤ ε` for some tame inertia generators `γ_w`, `w ∈ Q`;
* for each `i` there are an inertial element `γ` away from `p` and a scalar `ζ`, with `ζ - 1` a
  unit, such that over all large coefficient rings `O` the element `γ` acts by `ζ` on a lattice in
  `ψ R i`, and the module of cocycles with coefficients in `Frac(O) / O` that are unramified outside
  `p p₀ p₁`, `Q`, `Q̄`, crystalline above `p` and zero at `γ` has length at most `e'_p` (`O / p` has
  length `1`);
* for each pair `pair = (ν, z)` of a character `ν` of `U(1)(𝔸)` of weight `-c` and an integer
  `1 ≤ z ≤ D.t` with `z ≤ c ≤ 4 D.b`, the tame part of `ν` being non-trivial exactly at the chosen
  places, and each sign `s = ±1`, the image under `ιℓ` of `|L(z, (ν ξ^s)⁻¹)| / |L(z, ν⁻¹)|` has
  valuation at most `4 v(q - 1) + ε`, where `q` is the level prime chosen away from `p`. The Euler factors at the chosen places, in the numerator also at `Q`,
  and at their conjugates are omitted. -/
theorem exists_mFoldTwist_hasDivisibleSelmerLengthLe {P : Parameters} (D : Data P) (p : ℕ)
    [ThePrime p] (ι : PadicIso p) {I : Type} [Finite I] {r : I → Type} [∀ i : I, Fintype (r i)]
    [∀ i : I, DecidableEq (r i)] {R : ∀ i : I, GalRep p D.E (r i)}
    (hR : ∀ i : I, ∃ (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ), AdmissibleMainSummandLike D t J (R i)) :
    ∃ τ : D.MFoldTwist, ∀ j : D.LiftIndex,
      let ξ : D.Twist := τ.powTwist j
      -- The ramification is auxiliary and small.
      IsAuxTwist (admissibleBadPlaces D p) ξ.Q ξ.invAvatar (twistRamificationAllowance p) ∧
      -- The Selmer groups of the twisted representations are short.
      (∀ i : I, ∃ (γ : AbsGal D) (ζ : intQpBar p),
        HasDivisibleSelmerLengthLe (placesAboveM D) ξ.invAvatar (R i) ξ.Q γ ζ (twistedSelmerLengthBound p D)) ∧
      -- The ratios of `L`-values have small valuation.
      ∀ (pair : D.CriticalPair) (s : ℤˣ), pair.IsRamified →
        ellVal (ιℓ (pair.ratio ξ s)) ≤ inverseRatioValuationBound p D := by
  -- Apply the general theorem for the bad places and the tame generator at a chosen place `w₀`
  -- that is prime to `p`, with `ε = 2 ^ (-p)`.
  let w₀ := offPrimeChosenPlace D p
  let i₀ := offPrimeLevelIndex D p
  have ⟨hw₀, hw₀ℓ, hq⟩ := offPrimeChosenPlace_spec D p
  obtain ⟨hw₀_above, hw₀_notMem⟩ := hw₀ℓ
  have hS₀ : placesDividing D.E p ⊆ admissibleBadPlaces D p :=
    Set.subset_union_left.trans (placesDividing_union_subset_admissibleBadPlaces D p)
  let g₀ : AbsGal D := w₀.isPlaceOver_placeOver.tameGenerator
  have hg₀ : g₀ ∈ inertiaAbove (admissibleBadPlaces D p \ placesDividing D.E p) :=
    ⟨w₀, ⟨placesDividing_union_subset_admissibleBadPlaces D p (.inr hw₀_above), hw₀_notMem⟩,
      placeOver w₀, w₀.isPlaceOver_placeOver, Subtype.property _⟩
  have hm : 1 ≤ D.m := D.nat_le_of_hasLogBound
  have h_one : 1 ∈ D.LiftIndex := ⟨le_rfl, hm⟩
  let c : ℕ := (4 * D.f + 3) * D.r * padicValNat p D.chosenGroupOrder
  let ε := twistRamificationAllowance p
  have hε : 0 < ε := by unfold ε twistRamificationAllowance; positivity
  have h_allowance : (twistedSelmerLengthBound p D : ℝ≥0∞) = c + ε := by
    simp [twistedSelmerLengthBound, c, ε]
  obtain ⟨O, T, h_lattice, h_places, h_crys, hβ_le, h_level⟩ :
      ∃ (O : CoeffRing p) (T : ∀ i : I, SelmerDatum p (admissibleBadPlaces D p) g₀ O (r i)),
        (∀ i : I, IsLatticeIn (R i) (T i).ρ) ∧
        (∀ i : I, ((T i).places : Set (FinPlace D.E)) = placesDividing D.E p ∪ placesAboveM D) ∧
        (∀ i : I, (T i).localRelations = crysRelations (T i).ρ) ∧
        (∀ i : I, O.normLength (T i).β ≤ c) ∧
        IsTorsionLevel T (c + 2) :=
    exists_selmerData_isTorsionLevel hR hw₀ ⟨hw₀_above, hw₀_notMem⟩ rfl
  have h_systems (k : {pair : D.CriticalPair // pair.IsRamified} × ℤˣ) :
      ∃ Y : StickelbergerSystem p (admissibleBadPlaces D p) g₀, ∀ ξ : D.Twist,
        IsAuxiliary (admissibleBadPlaces D p) ξ.Q → IsFromU1 (placesDividing D.E p) ξ.Q ξ.invAvatar →
        ∀ b : ℝ≥0∞, ellVal (groupRingEval ξ.invAvatar (Y.element ξ.Q)) ≤ Y.β + b →
          ellVal (ιℓ ((k.1 : D.CriticalPair).ratio ξ k.2)) ≤
            4 * ellVal (w₀.q - 1 : PadicAlgCl p) + b :=
    exists_stickelbergerSystem_ellVal_ratio_le hw₀ hw₀_notMem k.1.property k.2
  choose Y hY using h_systems
  obtain ⟨Q, ψ, g, hQ, hψ⟩ : ∃ (Q : Finset (FinPlace D.E)) (ψ : AbsGal D →* PadicAlgCl p)
      (g : Q → AbsGal D),
      IsAuxiliary (admissibleBadPlaces D p) Q ∧ ∀ j ∈ D.LiftIndex, IsSmallTwist T Y ε Q (ψ ^ j) g :=
    exists_anticyclotomic_twist T Y hS₀ hg₀ h_level hm hε
  -- `ψ` is the avatar of the inverse of a tame character `τ`, an `m`-fold twist because
  -- `ψ, …, ψ ^ m` ramify at all primes of `Q`.
  have hψ_U1 : IsFromU1 (placesDividing D.E p) Q ψ := by simpa using (hψ 1 h_one).isFromU1
  obtain ⟨τ, rfl, rfl⟩ : ∃ τ : D.TameChar, τ.Q = Q ∧ ψ = τ.invAvatar :=
    exists_tameChar_invAvatar_eq hQ hψ_U1
  have h_pow : ∀ j ∈ D.LiftIndex, IsSmallTwist T Y ε τ.Q (τ.pow j).invAvatar g := by
    simpa only [invAvatar_pow] using hψ
  have h_ram : ∀ j ∈ D.LiftIndex, ∀ w ∈ τ.Q, τ.tamePart w ^ j ≠ 1 := by
    intro j hj w hw
    obtain ⟨hg, h_ne⟩ := (h_pow j hj).ramification_spec ⟨w, hw⟩
    exact tamePart_ne_one_of_invAvatar_ne_one (τ.pow j) hw hg h_ne
  let τ' : D.MFoldTwist :=
    { toTameChar := τ, tamePart_ne_one := by simpa using h_ram 1 h_one, pow_ne_one := h_ram }
  refine ⟨τ', fun ⟨j, hj⟩ ↦ ?_⟩
  have h_small : IsSmallTwist T Y ε τ.Q (τ.pow j).invAvatar g := h_pow j hj
  refine ⟨?_, fun i ↦ ?_, fun pair s hp ↦ ?_⟩
  · exact h_small.isAuxTwist hS₀ hQ
  · have h_length : (T i).TwistedLengthLe τ.Q (τ.pow j).invAvatar (twistedSelmerLengthBound p D) := by
      refine (h_small.length_le i).mono ?_
      grw [h_allowance, hβ_le i]
    exact ⟨(T i).γ, O.toIntQpBar (T i).ζ, h_length.hasDivisibleSelmerLengthLe (h_lattice i)
      (h_places i) (h_crys i) hQ h_small.isFromU1⟩
  · calc
      ellVal (ιℓ (pair.ratio (τ.pow j) s)) ≤ 4 * ellVal (w₀.q - 1 : PadicAlgCl p) + ε :=
        hY (⟨pair, hp⟩, s) (τ'.powTwist ⟨j, hj⟩) hQ h_small.isFromU1 ε
          (h_small.ellVal_value_le (⟨pair, hp⟩, s))
      _ = inverseRatioValuationBound p D := by
        have h_prime := (D.levelPrime_prime i₀).one_lt
        have h_cast : ((D.levelPrime i₀ - 1 : ℕ) : PadicAlgCl p) =
            (D.levelPrime i₀ : PadicAlgCl p) - 1 := by
          rw [Nat.cast_sub h_prime.le, Nat.cast_one]
        rw [hq, ← h_cast, ellVal_natCast (Nat.sub_ne_zero_of_lt h_prime)]
        simp [inverseRatioValuationBound, i₀, ε]

end New.Selmer

open New Selmer Submodule Data GaloisRep Polynomial Multiset Finset Real

open ClassField.Selmer CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer ThetaLift.Selmer in
/-- **The twisting theorem for two families of main summands.** Let `p` be a prime,
`ι : ℂ ≃ ℚ̄_p`, `ε = 2 ^ (-p)`, and `e = (4 f + 3) r v_p(D.chosenGroupOrder) + ε`, where
`f` is the number of infinite places of `D.E` and `D.chosenGroupOrder` the order of a product of
general linear groups over residue fields. Let `R a` and `R₁ b` be finitely many Galois
representations of rank `r` and one, each satisfying the conditions `IsConjSelfDualWithInertiaBounds` on main
summands for some self-duality parameter `t` and some multisets `J` of Hodge–Tate jumps. There is a
twist `τ`, whose tame part has nontrivial powers up to `m` at each place of its modulus
(`MFoldTwist`), such that each power `ϑ = τ ^ j`, `1 ≤ j ≤ m`, has the following properties, where
`ψ = ϑ.invAvatar` is the `p`-adic Galois character of `ϑ⁻¹`.
* The modulus `ϑ.Q` is auxiliary for the places dividing `p p₀ p₁ N`, for the two level primes
  `p₀, p₁` and the level `N` (`badPlaces`): its places have prime norm, avoid these places and
  their conjugates, and no two are conjugate. The character `ψ` comes from the norm-one torus, and
  the valuations of `ψ σ - 1`, for tame generators `σ` at the places of `ϑ.Q`, sum to at most `ε`
  (`IsAuxTwist`).
* For each given representation, some Galois element `γ` acts on a lattice in its twist by `ψ` as a
  scalar `ζ`, and the crystalline Selmer group of that lattice with coefficients in `Frac O / O`
  has length at most `e`, normalised so that `O / p` has length one, for all large coefficient
  rings `O` (`HasDivisibleSelmerLengthLe`).
* For each pair `pair = (ν, z)` ramified exactly at the chosen places and each sign `s`, the inverse of
  `pair.ratio ϑ s = |L(z, (ν ϑ ^ s)⁻¹)| / |L(z, ν⁻¹)|`, a ratio of partial `L`-values, has norm at most
  `p ^ (4 v_p(q - 1) + ε)` at `ι`, for the level prime `q` chosen away from `p`. -/
lemma New.Selmer.exists_mFoldTwist_selmerLengthLe_inv_ratio_le {P : Parameters} (D : Data P) {p : ℕ}
    [ThePrime p] (ι : PadicIso p) {A B : Type} [Finite A] [Finite B]
    {R : A → GalRep p D.E D.RowIndex} {R₁ : B → GalRep p D.E Unit}
    (hR : ∀ a : A, ∃ (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ), AdmissibleMainSummandLike D t J (R a))
    (hR₁ : ∀ b : B, ∃ (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ), AdmissibleMainSummandLike D t J (R₁ b)) :
    ∃ τ : D.MFoldTwist, ∀ j : D.LiftIndex,
      let ϑ : D.Twist := τ.powTwist j
      IsAuxTwist (admissibleBadPlaces D p) ϑ.Q ϑ.invAvatar (twistRamificationAllowance p) ∧
      (∀ a : A, ∃ (γ : AbsGal D) (ζ : intQpBar p),
        HasDivisibleSelmerLengthLe (placesAboveM D) ϑ.invAvatar (R a) ϑ.Q γ ζ (twistedSelmerLengthBound p D)) ∧
      (∀ b : B, ∃ (γ : AbsGal D) (ζ : intQpBar p),
        HasDivisibleSelmerLengthLe (placesAboveM D) ϑ.invAvatar (R₁ b) ϑ.Q γ ζ (twistedSelmerLengthBound p D)) ∧
      ∀ (pair : D.CriticalPair) (s : ℤˣ), pair.IsRamified →
        ‖ι.ιℓ (pair.ratio ϑ s)⁻¹‖ ≤ exp (inverseRatioValuationBound p D * log p) := by
  -- join the families over `A ⊕ B`; `SummandCoordIndex` is the index type `D.RowIndex` on the left
  -- summand and `Unit` on the right
  let r (i : A ⊕ B) : Type := SummandCoordIndex D.RowIndex (t := 1) (i.getRight?.map 0)
  let S : ∀ i : A ⊕ B, GalRep p D.E (r i)
    | .inl a => R a
    | .inr b => R₁ b
  have hS : ∀ i : A ⊕ B, ∃ (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ), AdmissibleMainSummandLike D t J (S i) :=
    Sum.forall.2 ⟨hR, hR₁⟩
  obtain ⟨τ, hτ⟩ := exists_mFoldTwist_hasDivisibleSelmerLengthLe D p ι hS
  refine ⟨τ, fun j ↦ ?_⟩
  obtain ⟨h_aux, h_divisible, h_ratio⟩ := hτ j
  exact ⟨h_aux, fun a ↦ h_divisible (.inl a), fun b ↦ h_divisible (.inr b),
    fun pair s hp ↦ norm_inv_le_exp_of_ellVal_le (h_ratio pair s hp)⟩
