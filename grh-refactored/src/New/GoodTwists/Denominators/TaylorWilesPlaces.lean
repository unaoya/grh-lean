module

public import New.GoodTwists.Denominators.HeckeStrings
public import New.GoodTwists.Denominators.RibetElement
public import New.GoodTwists.FirstOrder.TrianglePrimes
public import New.GoodTwists.LiftRepresentations.BaseLevelOfLabel
public import New.ThetaLift.DescentPairSplitPlaces

/-!
# Taylor–Wiles places for lift representations

Select a triangle of places and the factors of the Hecke polynomials needed for the
weak lifts that are congruent to the specified eigensystem.
-/

@[expose] public section

namespace New.Selmer

open Polynomial Fintype Module Filter Patching Isotypic Real LinearMap LevelPlaces.LevelForm
  Submodule IsLiftSetting NeZero OddPart PadicInt Units

/-- At large primes the cyclotomic power-difference ideal contains one. -/
lemma one_mem_cyclotomicPowerDifferenceIdeal {P : Parameters} (D : Data P) {ℓ : ℕ} [ThePrime ℓ]
    (hℓ : D.halfGap ^ 2 < ℓ) (a : ℕ) (ha : a ∈ Set.Ioo 0 D.t) :
    1 ∈ cyclotomicPowerDifferenceIdeal (cyclotomicChar Ω ℓ : AbsGal D →* _) a := by
  -- Take `γ` in an inertia group of `ℚ` at `ℓ` whose cyclotomic character reduces to a generator
  -- `b` of `(ZMod ℓ)ˣ`.
  obtain ⟨b, hb⟩ : ∃ b : (ZMod ℓ)ˣ, orderOf b = Nat.card (ZMod ℓ)ˣ :=
    IsCyclic.exists_ofOrder_eq_natCard
  let A : ClosurePlace := (intQpBar ℓ).comap (IsAlgClosed.lift : Ω →ₐ[ℚ] PadicAlgCl ℓ).toRingHom
  have hA : A.valuation ℓ < 1 := valuation_comap_intQpBar_lt_one _
  obtain ⟨γ, hγ, hγb⟩ : ∃ γ ∈ inertiaGroup Gal(Ω/ℚ) A,
      (cyclotomicChar Ω ℓ γ).val = (b : ZMod ℓ).val :=
    exists_inertia_cyclotomicChar_eq hA (ZMod.val_coe_unit_coprime b).symm
  -- `E` lies in the cyclotomic field of level `D.cyclotomicConductor`, prime to `ℓ`, so `γ` fixes
  -- `E`.
  have h_cond : D.cyclotomicConductor ≤ D.halfGap ^ 2 := D.nat_le_of_hasLogBound
  have h_coprime : ℓ.Coprime D.cyclotomicConductor :=
    Nat.coprime_of_lt_prime (NeZero.ne _) (h_cond.trans_lt hℓ) Fact.out
  have h_fixes (x : D.E) : γ (algebraMap D.E Ω x) = algebraMap D.E Ω x :=
    D.algebraMap_mem_cycloField x
      ⟨γ, cyclotomicCharMod_eq_one_of_mem_inertiaGroup hγ (h_coprime.valuation_eq_one hA)⟩
  let σ : AbsGal D := {γ with commutes' := h_fixes}
  -- `σ` and `γ` are the same ring automorphism of `Ω`.
  have hσb : (cyclotomicChar Ω ℓ σ).val = (b : ZMod ℓ).val := hγb
  obtain ⟨ha_pos, ha_lt⟩ := ha
  refine mem_cyclotomicPowerDifferenceIdeal_of_dvd _ a σ (IsUnit.dvd (IsUnit.of_map toZMod _ ?_))
  -- `b` has order `ℓ - 1` and `0 < a < t ≤ halfGap ^ 2 < ℓ`, so `b ^ a ≠ 1`.
  have h_order : orderOf (b : ZMod ℓ) = ℓ - 1 := by
    rw [orderOf_units, hb, Nat.card_units, Nat.card_zmod]
  have ht : D.t ≤ D.halfGap ^ 2 := D.nat_le_of_hasLogBound
  have h_ne : (b : ZMod ℓ) ^ a ≠ 1 := pow_ne_one_of_lt_orderOf ha_pos.ne' (by lia)
  simpa [hσb, sub_eq_zero] using h_ne

/-- The cyclotomic power-difference ideal contains the ℓ-part of the chosen group order. -/
lemma pow_padicValNat_mem_cyclotomicPowerDifferenceIdeal {P : Parameters} (D : Data P) (ℓ : ℕ)
    [ThePrime ℓ] (a : ℕ) (ha : a ∈ Set.Ioo 0 D.t) :
    (ℓ : ℤ_[ℓ]) ^ padicValNat ℓ D.chosenGroupOrder ∈
      cyclotomicPowerDifferenceIdeal (cyclotomicChar Ω ℓ : AbsGal D →* _) a := by
  -- Take a Frobenius at a place `v` of norm `D.levelPrime i` not above `ℓ`.
  let v := offPrimeChosenPlace D ℓ
  let i := offPrimeLevelIndex D ℓ
  obtain ⟨-, ⟨-, hv⟩, hq⟩ := offPrimeChosenPlace_spec D ℓ
  obtain ⟨φ, hφ⟩ : ∃ φ : AbsGal D, IsFrob (placeOver v) v.q φ :=
    v.isPlaceOver_placeOver.exists_isFrob (AbsGal D)
  have h_cyc : (cyclotomicChar Ω ℓ φ).val = D.levelPrime i := by
    rw [hφ.cyclotomicChar_eq ℓ (v.isPlaceOver_placeOver.valuation_natCast_eq_one_iff.2 hv), hq]
  obtain ⟨ha_pos, ha_lt⟩ := ha
  refine mem_cyclotomicPowerDifferenceIdeal_of_dvd _ a φ ?_
  have h_dvd : D.levelPrime i ^ a - 1 ∣ D.chosenGroupOrder :=
    levelPrime_pow_sub_one_dvd_chosenGroupOrder D ⟨ha_pos, ha_lt.le.trans D.nat_le_of_hasLogBound⟩
  calc (cyclotomicChar Ω ℓ φ ^ a).val - 1
      = ((D.levelPrime i ^ a - 1 : ℕ) : ℤ_[ℓ]) := by simp [h_cyc, NeZero.pos]
    _ ∣ (D.chosenGroupOrder : ℤ_[ℓ]) := Nat.cast_dvd_cast h_dvd
    _ ∣ ℓ ^ padicValNat ℓ D.chosenGroupOrder := by
      -- a nonzero `ℓ`-adic integer is a unit times the power of `ℓ` given by its valuation
      have h_ne : (D.chosenGroupOrder : ℤ_[ℓ]) ≠ 0 := NeZero.out
      simpa [PadicInt.valuation] using (unitCoeff_spec h_ne).dvd

/-- The loss exponent is the valuation of the chosen group order at small primes and zero
above the size threshold. -/
noncomputable def cyclotomicLossExponent {P : Parameters} (D : Data P) (ℓ : ℕ) : ℕ :=
  if ℓ ≤ D.halfGap ^ 2 then padicValNat ℓ D.chosenGroupOrder else 0

/-- The loss exponent is bounded by the valuation of the group order and vanishes at large
primes. -/
lemma cyclotomicLossExponent_spec {P : Parameters} (D : Data P) (ℓ : ℕ) :
    cyclotomicLossExponent D ℓ ≤ padicValNat ℓ D.chosenGroupOrder ∧
      (ℓ ≤ D.halfGap ^ 2 ∨ cyclotomicLossExponent D ℓ = 0) := by
  by_cases h : ℓ ≤ D.halfGap ^ 2 <;> simp [cyclotomicLossExponent, h]

/-- Every supplied cyclotomic generator satisfies the divisibility at the explicit loss exponent. -/
lemma cyclotomicChar_generator_pow_sub_one_dvd {P : Parameters} (D : Data P) (ℓ : ℕ) [ThePrime ℓ]
    {γ : AbsGal D} (hγ : (cyclotomicChar Ω ℓ).IsGeneratorModKer γ) :
    ∀ a ∈ Set.Ioo 0 D.t,
      (cyclotomicChar Ω ℓ γ ^ a).val - 1 ∣ ℓ ^ cyclotomicLossExponent D ℓ := by
  intro a ha
  apply Ideal.mem_span_singleton.1
  rw [← cyclotomicPowerDifferenceIdeal_spec hγ (continuous_cyclotomicChar ℓ)]
  by_cases hℓ : ℓ ≤ D.halfGap ^ 2
  · simpa only [cyclotomicLossExponent, ite_eq_left hℓ] using
      pow_padicValNat_mem_cyclotomicPowerDifferenceIdeal D ℓ a ha
  · simpa only [cyclotomicLossExponent, ite_eq_right hℓ, pow_zero] using
      one_mem_cyclotomicPowerDifferenceIdeal D (lt_of_not_ge hℓ) a ha

/-- A generator of the cyclotomic image exists and satisfies the explicit loss bound. -/
lemma exists_cyclotomicGenerator_pow_sub_one_dvd {P : Parameters} (D : Data P) (ℓ : ℕ)
    [ThePrime ℓ] :
    ∃ γ : AbsGal D, (cyclotomicChar Ω ℓ).IsGeneratorModKer γ ∧
      ∀ a ∈ Set.Ioo 0 D.t,
        (cyclotomicChar Ω ℓ γ ^ a).val - 1 ∣ ℓ ^ cyclotomicLossExponent D ℓ := by
  have h_four : (2 ^ 2 : ℤ_[ℓ]) = 4 := by norm_num
  obtain ⟨γ, hγ⟩ : ∃ γ : AbsGal D, (cyclotomicChar Ω ℓ).IsGeneratorModKer γ :=
    exists_isGeneratorModKer (continuous_cyclotomicChar ℓ) fun g ↦ by
      simpa [h_four] using four_dvd_cyclotomicChar_sub_one g
  exact ⟨γ, hγ, cyclotomicChar_generator_pow_sub_one_dvd D ℓ hγ⟩

/-- The system `x` (an isotypic space of forms for the descent pair `O`) is a weak lift: at every
Galois element the characteristic polynomial of its normalised representation has the root `1`. -/
def IsWeakLift {E : Type} [Field E] [CMType E] [WeilData E] [EmbeddedNumberField E] {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {r n : Type}
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] (O : DescentPair E r n)
    (x : Isotypic (stdSpace E n) (O.columnCount, O.detExp)) : Prop :=
  ∀ g : Gal(Ω/E), (normalisedRep O x.galRep g).val.charpoly.IsRoot 1

/-- The form `v` of the descent pair `O` is a nonzero form of the isotypic space `x`. -/
structure IsNonzeroIn {E : Type} [Field E] [CMType E] [WeilData E] [EmbeddedNumberField E] {r n : Type} [Fintype r] [DecidableEq r]
    [Fintype n] [DecidableEq n] {O : DescentPair E r n} (v : O.FormV)
    (x : Isotypic (stdSpace E n) (O.columnCount, O.detExp)) : Prop where
  /-- The algebraic form `v.toSmoothForm` of `v` lies in `x`. -/
  mem : v.toSmoothForm ∈ x.val
  /-- The algebraic form `v.toSmoothForm` of `v` is not zero. -/
  ne_zero : v.toSmoothForm ≠ 0
/-- The system `x` lifts a row `R` (`IsMainSummandLike`: a representation of rank `r` with the
properties of a main summand): the trace of its normalised representation is that of `R` twisted
by `ϑ.invAvatar` plus the powers `e < O.rankDiff` of the inverse cyclotomic character. The twist
has a lattice on which some `γ` acts by a scalar `y` and, if `x = x₀`, its Selmer group with
divisible coefficients has length at most `sel`. The abbreviation exposes a single
existential tuple for construction and elimination in the projection lemmas. -/
abbrev IsLiftWithTwistedLattice {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] (O : DescentPair D.E r n)
    (ϑ : D.Twist) (sel : ENNReal)
    (x₀ x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)) : Prop :=
  ∃ (wt : (D.E →+* ℂ) → Multiset ℤ) (R : GalRep ℓ D.E r),
    AdmissibleMainSummandLike (n := r) D O.rankDiff wt R ∧
    HasLiftTrace ϑ.invAvatar R O.rankDiff (normalisedRep O x.galRep) ∧
    ∃ (γ : Gal(Ω/D.E)) (y : intQpBar ℓ), HasTwistedLattice ϑ.invAvatar R γ y ∧
      (x = x₀ → HasDivisibleSelmerLengthLe (placesAboveM D) ϑ.invAvatar R ϑ.Q γ y sel)


/-- Let `ϑ` be an auxiliary twist of the data `D`, with ramification at most `ram` (`IsAuxTwist`):
the places of `ϑ.Q` and their conjugates avoid `admissibleBadPlaces D ℓ`, and `ϑ.invAvatar`, the `ℓ`-adic
Galois character of `ϑ⁻¹`, is anticyclotomic with modulus `ϑ.Q`. Then `ϑ.invAvatar` kills the
inertia groups at the places in `placesAboveM D`, those above the two primes `D.levelPrime i`. -/
lemma invAvatar_eq_one_of_mem_inertiaAbove {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] {ϑ : D.Twist} {ram : ENNReal}
    (hϑ : IsAuxTwist (admissibleBadPlaces D ℓ) ϑ.Q ϑ.invAvatar ram) {γ : AbsGal D}
    (hγ : γ ∈ inertiaAbove (placesAboveM D)) : ϑ.invAvatar γ = 1 := by
  obtain ⟨v, hv, h_inertia⟩ := hγ
  obtain ⟨h_aux : IsAuxiliary (admissibleBadPlaces D ℓ) ϑ.Q,
    h_anti : IsFromU1 (placesDividing D.E ℓ) ϑ.Q ϑ.invAvatar, -⟩ := hϑ
  -- The place `v` is bad, and neither a place of an auxiliary set nor its conjugate is.
  have h_bad : v ∈ admissibleBadPlaces D ℓ := placesDividing_union_subset_admissibleBadPlaces D ℓ (.inr hv)
  have h_off : v ∉ Set.conjClosure (ϑ.Q : Set (FinPlace D.E)) := by
    rintro (h_mem | h_mem_star)
    · obtain ⟨h_notMem : v ∉ admissibleBadPlaces D ℓ, -⟩ := h_aux v h_mem
      exact h_notMem h_bad
    · obtain ⟨-, -, -, h_notMem : star (star v) ∉ admissibleBadPlaces D ℓ⟩ := h_aux (star v) h_mem_star
      exact h_notMem (by rwa [star_star])
  exact h_anti.eq_one_of_mem_inertiaAbove γ ⟨v, h_off, h_inertia⟩

/-- Let `ϑ` be an auxiliary twist of ramification at most `ram` and `B` base data whose systems, the
Hecke eigenspaces of level `![]`, have normalised Galois representations with integral
characteristic polynomials. Let `R` be a row of weights `wt` (`IsMainSummandLike`). For every `ν`
and `g` there is `δ` with trivial cyclotomic character such that, along the filter `mostFrobeniiAt`
at `δ ^ ℓ ^ ν * g`, a place `y.place` with Frobenius `y.frob` satisfies: (a) the place avoids
`admissibleBadPlaces D ℓ` and is off the base level; (b) if the system `x` is a weak lift and its polynomial
at the Frobenius is congruent to `∏ (X - cyclotomicInv φ ^ i)`, `φ = y.frob`, `i < O.rankDiff`,
times some `S` with `1 ≤ ‖S 1‖`, then its Hecke polynomial at the place, with the variable rescaled
by `normalizingAvatar O φ` read in `ℂ` by the fixed isomorphism `ιℓ`, is the chain `∏ (X - q ^ i)`,
`q` the norm of the place, times a divisor of an integral `e` with `e 1 = 1`; (c) the characteristic
polynomial of the twist of `R` by `ϑ.invAvatar` at the Frobenius has a value of norm at least `1` at
`1`. -/
lemma exists_eventually_hasRootChain_mostFrobeniiAt {P : Parameters} {D : Data P} {ℓ : ℕ}
    [ThePrime ℓ]
    [PadicIso ℓ] {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Nonempty n]
    {O : DescentPair D.E r n} {ϑ : D.Twist} {ram : ENNReal}
    (hϑ : IsAuxTwist (admissibleBadPlaces D ℓ) ϑ.Q ϑ.invAvatar ram)
    (B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp) D.chosenGroupOrder)
    (h_int : ∀ (x : B.Eigensystem ![]) (g : Gal(Ω/D.E)) (i : ℕ),
      ‖(normalisedRep O x.val.galRep g).val.charpoly.coeff i‖ ≤ 1)
    {wt : (D.E →+* ℂ) → Multiset ℤ} {R : GalRep ℓ D.E r} (hR : AdmissibleMainSummandLike D O.rankDiff wt R)
    (ν : ℕ) (g : AbsGal D) :
    ∃ δ : Gal(Ω/D.E), cyclotomicChar Ω ℓ δ = 1 ∧
      ∀ᶠ y : FrobeniusDatum D.E in mostFrobeniiAt D.E (δ ^ ℓ ^ ν * g),
        -- (a)
        y.place ∉ admissibleBadPlaces D ℓ ∧
        B.IsOffLevel ![] y.place ∧
        -- (b)
        (∀ x : B.Eigensystem ![], IsWeakLift O x.val →
          ∀ S : (PadicAlgCl ℓ)[X], 1 ≤ ‖S.eval 1‖ →
          (∀ k : ℕ, ‖(normalisedRep O x.val.galRep y.frob).val.charpoly.coeff k -
            (S * ∏ i ∈ Finset.range O.rankDiff,
              (X - C (cyclotomicInv ℓ D.E (PadicAlgCl ℓ) y.frob ^ i))).coeff k‖ < 1) →
          ∃ e : EllAdicIntegers[X],
            HasRootChain (x.val.heckePolyAt y.place) (e.map (algebraMap EllAdicIntegers ℂ))
              y.place.q (ιℓ.symm (normalizingAvatar O y.frob).val)⁻¹ O.rankDiff ∧
            e.eval 1 = 1) ∧
        -- (c)
        1 ≤ ‖(ϑ.invAvatar y.frob • (R y.frob).val).charpoly.eval 1‖ := by
  -- The inertial `γ` acts on `R` by a scalar `y` of residually large order and is killed by the
  -- twist and by the cyclotomic character.
  obtain ⟨γ, ⟨v, ⟨hv_above, hv_off⟩, h_inertia⟩, y, hγy, hy⟩ :
      ∃ γ ∈ inertiaAbove (placesAboveM D \ placesDividing D.E ℓ),
      ∃ y : PadicAlgCl ℓ, (R γ : Matrix r r (PadicAlgCl ℓ)) = y • 1 ∧
        ∀ a j : ℕ, j ∈ Set.Icc 1 (4 * card r + 2) → ‖(y ^ ℓ ^ a) ^ j - 1‖ = 1 := by
    simpa only [pow_mul] using hR.exists_scalar_inertia
  have h_twist : ϑ.invAvatar γ = 1 :=
    invAvatar_eq_one_of_mem_inertiaAbove hϑ ⟨v, hv_above, h_inertia⟩
  have h_cyc : cyclotomicChar Ω ℓ γ = 1 :=
    cyclotomicChar_eq_one_of_mem_inertiaAbove ⟨v, hv_off, h_inertia⟩
  -- Multiplying by a suitable power of `γ` moves the eigenvalues of the twist `T` away from `1`.
  let T (φ : AbsGal D) : Matrix r r (PadicAlgCl ℓ) := ϑ.invAvatar φ • (R φ).val
  have hT_cont : Continuous T := by
    obtain ⟨-, h_anti : IsFromU1 (placesDividing D.E ℓ) ϑ.Q ϑ.invAvatar, -⟩ := hϑ
    exact h_anti.isLocallyConstant.continuous.smul (continuous_val.comp hR.continuous)
  have hT_scale (i : ℕ) : T ((γ ^ i) ^ ℓ ^ ν * g) = (y ^ ℓ ^ ν) ^ i • T g := by
    simp [T, h_twist, hγy, _root_.smul_pow, smul_comm (ϑ.invAvatar g), pow_right_comm y]
  let i := rootAvoidingIndex (T g).charpoly (y ^ ℓ ^ ν)
  have hi : ∀ᶠ φ : AbsGal D in nhds ((γ ^ i) ^ ℓ ^ ν * g),
      1 ≤ ‖(T φ).charpoly.eval 1‖ :=
    eventually_rootAvoidingIndex_spec hT_cont _ hT_scale (hy ν)
  let F : Filter (FrobeniusDatum D.E) := mostFrobeniiAt D.E ((γ ^ i) ^ ℓ ^ ν * g)
  have hF : F ≤ mostFrobenii D.E := inf_le_left
  have h_good : ∀ᶠ z : FrobeniusDatum D.E in F, z.place ∉ admissibleBadPlaces D ℓ :=
    hF (eventually_mostFrobenii (admissibleBadPlaces D ℓ).eventually_cofinite_notMem fun _ hz ↦ hz)
  have h_offLevel : ∀ᶠ z : FrobeniusDatum D.E in F, B.IsOffLevel ![] z.place :=
    hF (eventually_mostFrobenii B.eventually_isOffLevel fun _ hz ↦ hz)
  have h_away : ∀ᶠ z : FrobeniusDatum D.E in F, 1 ≤ ‖(T z.frob).charpoly.eval 1‖ :=
    mem_inf_of_right (preimage_mem_comap hi)
  refine ⟨γ ^ i, by simp [h_cyc], h_good.and (h_offLevel.and (.and ?_ h_away))⟩
  -- (b) concerns finitely many systems `x`.
  refine eventually_all.2 fun x ↦ eventually_imp_distrib_left.2 fun h_weak ↦ ?_
  obtain ⟨f, ⟨hf, -⟩, hf_ne⟩ := x.prop
  exact hF (eventually_exists_hasRootChain hf hf_ne h_weak (h_int x))

/-- The auxiliary places of the Taylor–Wiles method. Let the types `c` form a lift setting for the
pair of hermitian spaces `O` and the auxiliary twist `ϑ` of ramification at most `ram`, and let the
systems of the base data `B` have integral characteristic polynomials. Let `x₀` lift the row `R` of
weights `wt`: the trace of its normalised representation is that of the twist of `R` plus the powers
`cyclotomicInv ^ e`, `e < O.rankDiff` (`HasLiftTrace`). Let `g₁` generate the Galois group of `D.E`
topologically modulo the kernel of the cyclotomic character, let `u ^ a - 1` divide `ℓ ^ h` in `ℤ_ℓ`
for `0 < a < D.t = 5 * D.r`, where `u` is the cyclotomic character of `g₁`, and let
`ℓ ≤ D.halfGap ^ 2` (`D.halfGap = D.r ^ 8`) or `h = 0`. Then there are a finite linear order `J` and
a monotone map `exponent` to the exponents `0 < e < O.rankDiff` such that for each `ν > 0` some
places `Q` of norm `1` modulo `ℓ ^ ν`, indexed by `J`, satisfy: (a) they form a triangle for the
generator `g₁⁻¹` (`IsPrimeTriangle`): the Frobenius elements of exponent `e` and finitely many test
points detect the Galois cohomology classes of twist `-e` unramified off `ℓ`, the powers `u ^ e`
being separated up to `ℓ ^ (D.halfGap * h)`, with total loss `D.halfGap ^ 22 * h`; (b) they avoid
`admissibleBadPlaces D ℓ` and are off the base level, so are unramified for the forms of `B`; (c) for every
weak lift `x` of base level congruent to `x₀`, the Hecke polynomial at the place of index `j` and
norm `q`, with the variable rescaled by the normalising character, is the chain `∏ (X - q ^ i)`,
`i < O.rankDiff`, times a divisor of an integral `e j` that has value `1` at `1` and does not depend
on `x`. -/
lemma exists_taylorWilesPlaces_hasRootChain {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Nonempty n]
    {O : DescentPair D.E r n} {ϑ : D.Twist}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]} (hc : AdmissibleLiftSetting O c ϑ)
    {ram : ENNReal} (hϑ : IsAuxTwist (admissibleBadPlaces D ℓ) ϑ.Q ϑ.invAvatar ram)
    (B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp) D.chosenGroupOrder)
    (h_int : ∀ (x : B.Eigensystem ![]) (g : Gal(Ω/D.E)) (i : ℕ),
      ‖(normalisedRep O x.val.galRep g).val.charpoly.coeff i‖ ≤ 1)
    {x₀ : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)} {wt : (D.E →+* ℂ) → Multiset ℤ}
    {R : GalRep ℓ D.E r} (hR : AdmissibleMainSummandLike D O.rankDiff wt R)
    (h_trace : HasLiftTrace ϑ.invAvatar R O.rankDiff (normalisedRep O x₀.galRep))
    {h : ℕ} {g₁ : AbsGal D} (hℓ : ℓ ≤ D.halfGap ^ 2 ∨ h = 0)
    (hg₁_gen : (cyclotomicChar Ω ℓ).IsGeneratorModKer g₁)
    (hg₁ : ∀ a ∈ Set.Ioo 0 D.t, (cyclotomicChar Ω ℓ g₁ ^ a).val - 1 ∣ ℓ ^ h) :
    ∃ (J : Type) (_ : Fintype J) (_ : LinearOrder J)
      (exponent : J →o {e : Fin O.rankDiff // 0 < (e : ℕ)}),
      ∀ ν > (0 : ℕ), ∃ Q : TaylorWilesPlaces D.E J (ℓ ^ ν),
      -- (a)
      IsPrimeTriangle ν Q.place (fun j : J ↦ (Q.frobData j).isPlaceOver.tameGenerator)
        (fun j : J ↦ (Q.frobData j).frob) g₁⁻¹ O.rankDiff exponent (D.halfGap * h)
        (D.halfGap ^ 22 * h) ∧
      -- (b)
      (∀ j : J, Q.place j ∉ admissibleBadPlaces D ℓ) ∧
      (∀ j : J, B.IsOffLevel ![] (Q.place j)) ∧
      -- (c)
      ∃ e : J → EllAdicIntegers[X], (∀ j : J, (e j).eval 1 = 1) ∧
        ∀ (j : J) (x : B.Eigensystem ![]),
        (∀ (g : Gal(Ω/D.E)) (k : ℕ), ‖(normalisedRep O x.val.galRep g).val.charpoly.coeff k -
          (normalisedRep O x₀.galRep g).val.charpoly.coeff k‖ < 1) →
        IsWeakLift O x.val →
        HasRootChain (x.val.heckePolyAt (Q.place j)) ((e j).map (algebraMap EllAdicIntegers ℂ))
          (Q.place j).q (ιℓ.symm (normalizingAvatar O (Q.frobData j).frob).val)⁻¹ O.rankDiff := by
  -- Apply `exists_isPrimeTriangle` to the set `W` of
  -- `exists_eventually_hasRootChain_mostFrobeniiAt`, and take for `e j` the product of the
  -- polynomials that `W` gives for the finitely many `x`.
  let χ (x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)) (g : Gal(Ω/D.E)) :
    (PadicAlgCl ℓ)[X] :=
    (normalisedRep O x.galRep g).val.charpoly
  let chain (g : Gal(Ω/D.E)) : (PadicAlgCl ℓ)[X] :=
    ∏ i ∈ Finset.range O.rankDiff, (X - C (cyclotomicInv ℓ D.E (PadicAlgCl ℓ) g ^ i))
  let twisted (g : Gal(Ω/D.E)) : (PadicAlgCl ℓ)[X] := (ϑ.invAvatar g • (R g).val).charpoly
  let Near : Type := {x : B.Eigensystem ![] //
    (∀ (g : Gal(Ω/D.E)) (k : ℕ), ‖(χ x g).coeff k - (χ x₀ g).coeff k‖ < 1) ∧ IsWeakLift O x.val}
  let HasShape (x : B.Eigensystem ![]) (y : FrobeniusDatum D.E) (e : EllAdicIntegers[X]) : Prop :=
    HasRootChain (x.val.heckePolyAt y.place) (e.map (algebraMap EllAdicIntegers ℂ)) y.place.q
      (ιℓ.symm (normalizingAvatar O y.frob).val)⁻¹ O.rankDiff
  let W : Set (FrobeniusDatum D.E) := {y | y.place ∉ admissibleBadPlaces D ℓ ∧ B.IsOffLevel ![] y.place ∧
    (∀ x : B.Eigensystem ![], IsWeakLift O x.val → ∀ S : (PadicAlgCl ℓ)[X], 1 ≤ ‖S.eval 1‖ →
      (∀ k : ℕ, ‖(χ x y.frob).coeff k - (S * chain y.frob).coeff k‖ < 1) →
      ∃ e : EllAdicIntegers[X], HasShape x y e ∧ e.eval 1 = 1) ∧
    1 ≤ ‖(twisted y.frob).eval 1‖}
  have hW (ν : ℕ) (g : AbsGal D) : ∃ δ : Gal(Ω/D.E), cyclotomicChar Ω ℓ δ = 1 ∧
      W ∈ mostFrobeniiAt D.E (δ ^ ℓ ^ ν * g) :=
    exists_eventually_hasRootChain_mostFrobeniiAt hϑ B h_int hR ν g
  obtain ⟨-, h_rank⟩ : card r ≤ D.r ∧ O.rankDiff ≤ D.t := hc.rank_le
  have h_gap : D.cyclotomicConductor + O.rankDiff < D.halfGap := by
    grw [h_rank]
    exact D.nat_lt_of_hasLogBound
  have h_inf_places : 4 ≤ D.f :=
    calc 4 ≤ D.m ^ 22 := D.nat_le_of_hasLogBound
      _ ≤ D.f := D.f_mem_Icc.1
  obtain ⟨J, hJ_fin, hJ_ord, exponent, h_places⟩ := exists_isPrimeTriangle O.rankDiff
    D.algebraMap_mem_cycloField h_gap hg₁_gen
    (fun a ha ↦ hg₁ a (Set.Ioo_subset_Ioo_right h_rank ha)) hℓ h_inf_places hW
  refine ⟨J, hJ_fin, hJ_ord, exponent, fun ν hν ↦ ?_⟩
  obtain ⟨Q, h_triangle, hQ : ∀ j : J, Q.frobData j ∈ W⟩ := h_places ν hν
  -- The polynomials of `x₀` are those of the twist of `R` times the chain, as the traces of all
  -- powers agree.
  have hx₀ (g : AbsGal D) : χ x₀ g = twisted g * chain g := by
    refine charpoly_eq_mul_of_trace_pow_add _ _ _ fun k ↦ ?_
    simpa [_root_.smul_pow, pow_right_comm] using h_trace (g ^ k)
  have h_good (j : J) : Q.place j ∉ admissibleBadPlaces D ℓ := by
    obtain ⟨h_notMem, -⟩ := hQ j
    exact h_notMem
  have h_offLevel (j : J) : B.IsOffLevel ![] (Q.place j) := by
    obtain ⟨-, h_off, -⟩ := hQ j
    exact h_off
  -- So the condition in `W` applies with `S` the polynomial of the twist.
  have h_shape (j : J) (x : Near) :
      ∃ e : EllAdicIntegers[X], HasShape x.val (Q.frobData j) e ∧ e.eval 1 = 1 := by
    obtain ⟨-, -, h_hecke, h_away⟩ := hQ j
    obtain ⟨h_congr, h_weak⟩ := x.prop
    refine h_hecke x h_weak (twisted (Q.frobData j).frob) h_away fun k ↦ ?_
    rw [← hx₀]
    exact h_congr _ k
  choose e h_string he using h_shape
  have : Fintype Near := Fintype.ofFinite Near
  refine ⟨Q, h_triangle, h_good, h_offLevel, fun j ↦ ∏ x : Near, e j x,
    by simp [eval_prod, he], fun j x h_congr h_weak ↦ ?_⟩
  obtain ⟨S, hS, h_dvd⟩ := h_string j ⟨x, h_congr, h_weak⟩
  exact ⟨S, hS, h_dvd.trans (Polynomial.map_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ _)))⟩

end New.Selmer
