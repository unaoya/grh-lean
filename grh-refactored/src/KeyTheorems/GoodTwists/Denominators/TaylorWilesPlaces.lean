module

public import KeyTheorems.GoodTwists.Denominators.HeckeStrings
public import KeyTheorems.GoodTwists.Denominators.RibetElement
public import KeyTheorems.GoodTwists.PrimeTriangles.TrianglePrimes
public import KeyTheorems.GoodTwists.LiftRepresentations.BaseLevelOfLabel
public import AutomorphicTheory.ThetaLift.DescentPair.DescentPairSplitPlaces

/-!
# Taylor–Wiles places for lift representations

Select a triangle of places and the factors of the Hecke polynomials needed for the
weak lifts that are congruent to the specified eigensystem.

## Relation to the literature

Source: new. Choice of a triangle of places and of factors of Hecke polynomials for the weak lifts,
shown for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section


open Rows

open GoodTwists

namespace GoodTwists.Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer ThetaLift.Selmer

open Polynomial Fintype Module Filter Patching Isotypic Real LinearMap LevelPlaces.LevelForm
  Submodule IsLiftSetting NeZero OddPart PadicInt Units

/-- The ideal of `a`-th power differences of the cyclotomic character contains `1` if
`0 < a < p - 1` and `E` lies in a cyclotomic field of conductor prime to `p`. -/
lemma one_mem_cyclotomicPowerDifferenceIdeal {E : Type} [Field E] [EmbeddedNumberField E]
    {p N : ℕ} [ThePrime p] [NeZero N]
    (h_cyclotomic : ∀ x : E, algebraMap E Ω x ∈ cycloField N)
    (h_coprime : p.Coprime N) {a : ℕ} (ha_pos : 0 < a) (ha_lt : a < p - 1) :
    1 ∈ cyclotomicPowerDifferenceIdeal (cyclotomicChar Ω p : Gal(Ω/E) →* _) a := by
  -- Take `γ` in an inertia group of `ℚ` at `p` whose cyclotomic character reduces to a generator
  -- `b` of `(ZMod p)ˣ`.
  obtain ⟨b, hb⟩ : ∃ b : (ZMod p)ˣ, orderOf b = Nat.card (ZMod p)ˣ :=
    IsCyclic.exists_ofOrder_eq_natCard
  let A : ClosurePlace := (intQpBar p).comap (IsAlgClosed.lift : Ω →ₐ[ℚ] PadicAlgCl p).toRingHom
  have hA : A.valuation p < 1 := valuation_comap_intQpBar_lt_one _
  obtain ⟨γ, hγ, hγb⟩ : ∃ γ ∈ inertiaGroup Gal(Ω/ℚ) A,
      (cyclotomicChar Ω p γ).val = (b : ZMod p).val :=
    exists_inertia_cyclotomicChar_eq hA (ZMod.val_coe_unit_coprime b).symm
  have h_fixes (x : E) : γ (algebraMap E Ω x) = algebraMap E Ω x :=
    h_cyclotomic x
      ⟨γ, cyclotomicCharMod_eq_one_of_mem_inertiaGroup hγ (h_coprime.valuation_eq_one hA)⟩
  let σ : Gal(Ω/E) := {γ with commutes' := h_fixes}
  -- `σ` and `γ` are the same ring automorphism of `Ω`.
  have hσb : (cyclotomicChar Ω p σ).val = (b : ZMod p).val := hγb
  refine mem_cyclotomicPowerDifferenceIdeal_of_dvd _ a σ (IsUnit.dvd (IsUnit.of_map toZMod _ ?_))
  have h_order : orderOf (b : ZMod p) = p - 1 := by
    rw [orderOf_units, hb, Nat.card_units, Nat.card_zmod]
  have h_ne : (b : ZMod p) ^ a ≠ 1 := pow_ne_one_of_lt_orderOf ha_pos.ne' (by rwa [h_order])
  simpa [hσb, sub_eq_zero] using h_ne

/-- If a cyclotomic character value is `q` and `q ^ a - 1` divides `N`, then
`p ^ padicValNat p N` belongs to the ideal of `a`-th power differences. -/
lemma pow_padicValNat_mem_cyclotomicPowerDifferenceIdeal {E : Type} [Field E] [EmbeddedNumberField E]
    {p : ℕ} [ThePrime p] (g : Gal(Ω/E)) {q a N : ℕ} (hq : 0 < q) (hN : 0 < N)
    (h_cyc : (cyclotomicChar Ω p g).val = q) (h_dvd : q ^ a - 1 ∣ N) :
    (p : ℤ_[p]) ^ padicValNat p N ∈
      cyclotomicPowerDifferenceIdeal (cyclotomicChar Ω p : Gal(Ω/E) →* _) a := by
  let _ : NeZero q := ⟨hq.ne'⟩
  let _ : NeZero N := ⟨hN.ne'⟩
  refine mem_cyclotomicPowerDifferenceIdeal_of_dvd _ a g ?_
  calc (cyclotomicChar Ω p g ^ a).val - 1
      = ((q ^ a - 1 : ℕ) : ℤ_[p]) := by simp [h_cyc, NeZero.pos]
    _ ∣ (N : ℤ_[p]) := Nat.cast_dvd_cast h_dvd
    _ ∣ p ^ padicValNat p N := by
      have h_ne : (N : ℤ_[p]) ≠ 0 := NeZero.out
      simpa [PadicInt.valuation] using (unitCoeff_spec h_ne).dvd

/-- The cyclotomic loss allowed by the valuation of a group order below a size threshold. -/
noncomputable def cyclotomicLossExponent (p threshold groupOrder : ℕ) : ℕ :=
  if p ≤ threshold then padicValNat p groupOrder else 0

/-- The loss is at most `padicValNat p groupOrder`. It is `0` when `threshold < p`. -/
lemma cyclotomicLossExponent_spec (p threshold groupOrder : ℕ) :
    cyclotomicLossExponent p threshold groupOrder ≤ padicValNat p groupOrder ∧
      (p ≤ threshold ∨ cyclotomicLossExponent p threshold groupOrder = 0) := by
  by_cases h : p ≤ threshold <;> simp [cyclotomicLossExponent, h]

/-- For a generator `γ` of the cyclotomic image, the difference `χ(γ)^a - 1` divides
`p ^ loss` when `p ^ loss` lies in the ideal of `a`-th power differences. -/
lemma cyclotomicChar_generator_pow_sub_one_dvd {E : Type} [Field E] [EmbeddedNumberField E]
    {p : ℕ} [ThePrime p] {γ : Gal(Ω/E)} (hγ : (cyclotomicChar Ω p).IsGeneratorModKer γ)
    {a loss : ℕ} (h_mem : (p : ℤ_[p]) ^ loss ∈
      cyclotomicPowerDifferenceIdeal (cyclotomicChar Ω p : Gal(Ω/E) →* _) a) :
    (cyclotomicChar Ω p γ ^ a).val - 1 ∣ p ^ loss := by
  apply Ideal.mem_span_singleton.1
  simpa only [cyclotomicPowerDifferenceIdeal_spec hγ (continuous_cyclotomicChar p)] using h_mem

/-- The system `x` (an isotypic space of forms for the descent pair `O`) is a weak lift: at every
Galois element the characteristic polynomial of its normalised representation has the root `1`. -/
def IsWeakLift {E : Type} [Field E] [CMType E] [WeilData E] [EmbeddedNumberField E] {p : ℕ} [ThePrime p] [PadicIso p] {r n : Type}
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
/-- The system `x` lifts a row `R` (`IsConjSelfDualWithInertiaBounds`: a representation of rank `r` with the
properties of a main summand): the trace of its normalised representation is that of `R` twisted
by `ψ` plus the powers `e < O.rankDiff` of the inverse cyclotomic character. The twist
has a lattice on which some `γ` acts by a scalar `y` and, if `x = x₀`, its Selmer group with
divisible coefficients has length at most `sel`. -/
def IsLiftWithTwistedLattice {E : Type} [Field E] [CMType E] [CMFieldWithRoot5040 E] [WeilData E]
    {p : ℕ} [ThePrime p] [PadicIso p] {r n : Type} [Fintype r] [DecidableEq r]
    [Fintype n] [DecidableEq n]
    (level : LiftLevel E) (ranks : LiftRankBounds) (weights : LiftWeightSchedule E) (groupOrder : ℕ)
    (O : DescentPair E r n) (ψ : Gal(Ω/E) →* PadicAlgCl p) (Q : Finset (FinPlace E)) (sel : ENNReal)
    (x₀ x : Isotypic (stdSpace E n) (O.columnCount, O.detExp)) : Prop :=
  ∃ (wt : (E →+* ℂ) → Multiset ℤ) (R : GalRep p E r),
    IsConjSelfDualWithInertiaBounds level.placesAboveLevel level groupOrder ranks weights O.rankDiff wt R ∧
    HasLiftTrace ψ R O.rankDiff (normalisedRep O x.galRep) ∧
    ∃ (γ : Gal(Ω/E)) (y : intQpBar p), HasTwistedLattice ψ R γ y ∧
      (x = x₀ → HasDivisibleSelmerLengthLe level.placesAboveLevel ψ R Q γ y sel)

/-- An auxiliary character kills inertia at places in the excluded set, since its conductor
and the conjugate of its conductor avoid that set. The former name
`invAvatar_eq_one_of_mem_inertiaAbove` described the use with the avatar of an inverse twist. -/
lemma auxTwist_eq_one_of_mem_inertiaAbove {E : Type} [Field E] [CMType E] [EmbeddedNumberField E]
    {p : ℕ} [ThePrime p] {S Q : Finset (FinPlace E)} {ψ : Gal(Ω/E) →* PadicAlgCl p}
    (h_aux : IsAuxiliary S Q) (h_anti : IsFromU1 (placesDividing E p) Q ψ)
    {V : Set (FinPlace E)} (hVS : V ⊆ S) {γ : Gal(Ω/E)} (hγ : γ ∈ inertiaAbove V) : ψ γ = 1 := by
  obtain ⟨v, hv, h_inertia⟩ := hγ
  have h_bad : v ∈ S := hVS hv
  have h_off : v ∉ Set.conjClosure (Q : Set (FinPlace E)) := by
    rintro (h_mem | h_mem_star)
    · obtain ⟨h_notMem : v ∉ S, -⟩ := h_aux v h_mem
      exact h_notMem h_bad
    · obtain ⟨-, -, -, h_notMem : star (star v) ∉ S⟩ := h_aux (star v) h_mem_star
      exact h_notMem (by rwa [star_star])
  exact h_anti.eq_one_of_mem_inertiaAbove γ ⟨v, h_off, h_inertia⟩

/-- Let `ψ` be a character from the norm-one torus with auxiliary modulus. Suppose the Hecke
eigenspaces of `B` have normalised Galois representations with integral characteristic
polynomials, and inertia acts on `R` by a scalar of large order. For every `ν`
and `g` there is `δ` with trivial cyclotomic character such that, along the filter `mostFrobeniiAt`
at `δ ^ p ^ ν * g`, a place `y.place` with Frobenius `y.frob` satisfies: (a) the place avoids
`S` and is off the base level; (b) if the system `x` is a weak lift and its polynomial
at the Frobenius is congruent to `∏ (X - cyclotomicInv φ ^ i)`, `φ = y.frob`, `i < O.rankDiff`,
times some `H` with `1 ≤ ‖H 1‖`, then its Hecke polynomial at the place, with the variable rescaled
by `normalizingAvatar O φ` read in `ℂ` by the fixed isomorphism `ιℓ`, is the chain `∏ (X - q ^ i)`,
`q` the norm of the place, times a divisor of an integral `e` with `e 1 = 1`; (c) the characteristic
polynomial of the twist of `R` by `ψ` at the Frobenius has a value of norm at least `1` at
`1`. -/
lemma exists_eventually_hasRootChain_mostFrobeniiAt {E : Type}
    [Field E] [CMType E] [WeilData E] [EmbeddedNumberField E] {p : ℕ} [ThePrime p] [PadicIso p]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Nonempty n]
    {O : DescentPair E r n} {S Q : Finset (FinPlace E)} {ψ : Gal(Ω/E) →* PadicAlgCl p}
    (h_aux : IsAuxiliary S Q) (h_anti : IsFromU1 (placesDividing E p) Q ψ)
    {V : Set (FinPlace E)} (hVS : V ⊆ S) {groupOrder : ℕ}
    (B : BaseLevel (stdSpace E n) (O.columnCount, O.detExp) groupOrder)
    (h_int : ∀ (x : B.Eigensystem ![]) (g : Gal(Ω/E)) (i : ℕ),
      ‖(normalisedRep O x.val.galRep g).val.charpoly.coeff i‖ ≤ 1)
    {R : GalRep p E r} (hR : Continuous R)
    (h_scalar : ∃ᵉ (γ ∈ inertiaAbove (V \ placesDividing E p)) (y : PadicAlgCl p),
      (R γ).val = y • 1 ∧ ∀ᵉ (a : ℕ) (j ∈ Set.Icc 1 (4 * card r + 2)),
        ‖y ^ (p ^ a * j) - 1‖ = 1)
    (ν : ℕ) (g : Gal(Ω/E)) :
    ∃ δ : Gal(Ω/E), cyclotomicChar Ω p δ = 1 ∧
      ∀ᶠ y : FrobeniusDatum E in mostFrobeniiAt E (δ ^ p ^ ν * g),
        -- (a)
        y.place ∉ S ∧
        B.IsOffLevel (ℓ := p) ![] y.place ∧
        -- (b)
        (∀ x : B.Eigensystem ![], IsWeakLift O x.val →
          ∀ H : (PadicAlgCl p)[X], 1 ≤ ‖H.eval 1‖ →
          (∀ k : ℕ, ‖(normalisedRep O x.val.galRep y.frob).val.charpoly.coeff k -
            (H * ∏ i ∈ Finset.range O.rankDiff,
              (X - C (cyclotomicInv p E (PadicAlgCl p) y.frob ^ i))).coeff k‖ < 1) →
          ∃ e : EllAdicIntegers[X],
            HasRootChain (x.val.heckePolyAt y.place) (e.map (algebraMap EllAdicIntegers ℂ))
              y.place.q (ιℓ.symm (normalizingAvatar O y.frob).val)⁻¹ O.rankDiff ∧
            e.eval 1 = 1) ∧
        -- (c)
        1 ≤ ‖(ψ y.frob • (R y.frob).val).charpoly.eval 1‖ := by
  -- The inertial `γ` acts on `R` by a scalar `y` of residually large order and is killed by the
  -- twist and by the cyclotomic character.
  obtain ⟨γ, ⟨v, ⟨hv_above, hv_off⟩, h_inertia⟩, y, hγy, hy⟩ :
      ∃ γ ∈ inertiaAbove (V \ placesDividing E p),
      ∃ y : PadicAlgCl p, (R γ : Matrix r r (PadicAlgCl p)) = y • 1 ∧
        ∀ a j : ℕ, j ∈ Set.Icc 1 (4 * card r + 2) → ‖(y ^ p ^ a) ^ j - 1‖ = 1 := by
    simpa only [pow_mul] using h_scalar
  have h_twist : ψ γ = 1 :=
    auxTwist_eq_one_of_mem_inertiaAbove h_aux h_anti hVS ⟨v, hv_above, h_inertia⟩
  have h_cyc : cyclotomicChar Ω p γ = 1 :=
    cyclotomicChar_eq_one_of_mem_inertiaAbove ⟨v, hv_off, h_inertia⟩
  -- Multiplying by a suitable power of `γ` moves the eigenvalues of the twist `T` away from `1`.
  let T (φ : Gal(Ω/E)) : Matrix r r (PadicAlgCl p) := ψ φ • (R φ).val
  have h_norm (j : ℕ) (hj : j ∈ Set.Icc 1 (card r)) : ‖(y ^ p ^ ν) ^ j - 1‖ = 1 :=
    hy ν j ⟨hj.1, hj.2.trans (by omega)⟩
  obtain ⟨i, -, hi⟩ :=
    exists_eventually_one_le_norm_charpoly_eval_one_of_scalar hR h_anti.isLocallyConstant.continuous
      g γ (p ^ ν) hγy h_twist h_norm
  let F : Filter (FrobeniusDatum E) := mostFrobeniiAt E ((γ ^ i) ^ p ^ ν * g)
  have hF : F ≤ mostFrobenii E := inf_le_left
  have h_good : ∀ᶠ z : FrobeniusDatum E in F, z.place ∉ S :=
    hF (eventually_mostFrobenii S.eventually_cofinite_notMem fun _ hz ↦ hz)
  have h_offLevel : ∀ᶠ z : FrobeniusDatum E in F, B.IsOffLevel (ℓ := p) ![] z.place :=
    hF (eventually_mostFrobenii B.eventually_isOffLevel fun _ hz ↦ hz)
  have h_away : ∀ᶠ z : FrobeniusDatum E in F, 1 ≤ ‖(T z.frob).charpoly.eval 1‖ :=
    mem_inf_of_right (preimage_mem_comap hi)
  refine ⟨γ ^ i, by simp [h_cyc], h_good.and (h_offLevel.and (.and ?_ h_away))⟩
  -- (b) concerns finitely many systems `x`.
  refine eventually_all.2 fun x ↦ eventually_imp_distrib_left.2 fun h_weak ↦ ?_
  obtain ⟨f, ⟨hf, -⟩, hf_ne⟩ := x.prop
  exact hF (eventually_exists_hasRootChain hf hf_ne h_weak (h_int x))

/-- Let the base eigensystems have integral characteristic polynomials and let `x₀` lift
`R`, with the trace given by the twist by `ψ` and the inverse cyclotomic string.
Assume `g₁` generates the image of the cyclotomic character, whose value `u` at `g₁`
satisfies `u ^ a - 1 ∣ p ^ h` for `0 < a < O.rankDiff`. Under the conductor and size
conditions, for each `ν > 0` there are places of norm `1` modulo `p ^ ν` forming an
`IsPrimeTriangle` for `g₁⁻¹`, with separation exponent `halfGap * h` and total loss
`halfGap ^ 22 * h`. They avoid `S` and the base level. At each of these places, all weak
lifts congruent to `x₀` have the normalised factor `∏ i < O.rankDiff, (X - q ^ i)`, where `q`
is the residue field size. Their remaining factors divide a common integral polynomial `e j`
with `(e j).eval 1 = 1`. -/
lemma exists_taylorWilesPlaces_hasRootChain {E : Type} [Field E] [CMType E] [CMFieldWithRoot5040 E]
    [WeilData E] {p : ℕ} [ThePrime p] [PadicIso p]
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Nonempty n]
    {O : DescentPair E r n} {S Q : Finset (FinPlace E)} {ψ : Gal(Ω/E) →* PadicAlgCl p}
    (h_aux : IsAuxiliary S Q) (h_anti : IsFromU1 (placesDividing E p) Q ψ)
    {V : Set (FinPlace E)} (hVS : V ⊆ S) {groupOrder : ℕ}
    (B : BaseLevel (stdSpace E n) (O.columnCount, O.detExp) groupOrder)
    (h_int : ∀ (x : B.Eigensystem ![]) (g : Gal(Ω/E)) (i : ℕ),
      ‖(normalisedRep O x.val.galRep g).val.charpoly.coeff i‖ ≤ 1)
    {x₀ : Isotypic (stdSpace E n) (O.columnCount, O.detExp)} {R : GalRep p E r}
    (hR : Continuous R)
    (h_scalar : ∃ᵉ (γ ∈ inertiaAbove (V \ placesDividing E p)) (y : PadicAlgCl p),
      (R γ).val = y • 1 ∧ ∀ᵉ (a : ℕ) (j ∈ Set.Icc 1 (4 * card r + 2)),
        ‖y ^ (p ^ a * j) - 1‖ = 1)
    (h_trace : HasLiftTrace ψ R O.rankDiff (normalisedRep O x₀.galRep))
    {N halfGap h : ℕ} [NeZero N] {g₁ : Gal(Ω/E)}
    (hE : ∀ x : E, algebraMap E Ω x ∈ cycloField N) (h_gap : N + O.rankDiff < halfGap)
    (h_inf_places : 4 ≤ Core.numInfPlaces E) (hℓ : p ≤ halfGap ^ 2 ∨ h = 0)
    (hg₁_gen : (cyclotomicChar Ω p).IsGeneratorModKer g₁)
    (hg₁ : ∀ a ∈ Set.Ioo 0 O.rankDiff, (cyclotomicChar Ω p g₁ ^ a).val - 1 ∣ p ^ h) :
    ∃ (J : Type) (_ : Fintype J) (_ : LinearOrder J)
      (exponent : J →o {e : Fin O.rankDiff // 0 < (e : ℕ)}),
      ∀ ν > (0 : ℕ), ∃ Q : TaylorWilesPlaces E J (p ^ ν),
      -- (a)
      IsPrimeTriangle ν Q.place (fun j : J ↦ (Q.frobData j).isPlaceOver.tameGenerator)
        (fun j : J ↦ (Q.frobData j).frob) g₁⁻¹ O.rankDiff exponent (halfGap * h)
        (halfGap ^ 22 * h) ∧
      -- (b)
      (∀ j : J, Q.place j ∉ S) ∧
      (∀ j : J, B.IsOffLevel (ℓ := p) ![] (Q.place j)) ∧
      -- (c)
      ∃ e : J → EllAdicIntegers[X], (∀ j : J, (e j).eval 1 = 1) ∧
        ∀ (j : J) (x : B.Eigensystem ![]),
        (∀ (g : Gal(Ω/E)) (k : ℕ), ‖(normalisedRep O x.val.galRep g).val.charpoly.coeff k -
          (normalisedRep O x₀.galRep g).val.charpoly.coeff k‖ < 1) →
        IsWeakLift O x.val →
        HasRootChain (x.val.heckePolyAt (Q.place j)) ((e j).map (algebraMap EllAdicIntegers ℂ))
          (Q.place j).q (ιℓ.symm (normalizingAvatar O (Q.frobData j).frob).val)⁻¹ O.rankDiff := by
  -- Apply `exists_isPrimeTriangle` to the set `W` of
  -- `exists_eventually_hasRootChain_mostFrobeniiAt`, and take for `e j` the product of the
  -- polynomials that `W` gives for the finitely many `x`.
  let χ (x : Isotypic (stdSpace E n) (O.columnCount, O.detExp)) (g : Gal(Ω/E)) :
    (PadicAlgCl p)[X] :=
    (normalisedRep O x.galRep g).val.charpoly
  let chain (g : Gal(Ω/E)) : (PadicAlgCl p)[X] :=
    ∏ i ∈ Finset.range O.rankDiff, (X - C (cyclotomicInv p E (PadicAlgCl p) g ^ i))
  let twisted (g : Gal(Ω/E)) : (PadicAlgCl p)[X] := (ψ g • (R g).val).charpoly
  let Near : Type := {x : B.Eigensystem ![] //
    (∀ (g : Gal(Ω/E)) (k : ℕ), ‖(χ x g).coeff k - (χ x₀ g).coeff k‖ < 1) ∧ IsWeakLift O x.val}
  let HasShape (x : B.Eigensystem ![]) (y : FrobeniusDatum E) (e : EllAdicIntegers[X]) : Prop :=
    HasRootChain (x.val.heckePolyAt y.place) (e.map (algebraMap EllAdicIntegers ℂ)) y.place.q
      (ιℓ.symm (normalizingAvatar O y.frob).val)⁻¹ O.rankDiff
  let W : Set (FrobeniusDatum E) := {y | y.place ∉ S ∧ B.IsOffLevel (ℓ := p) ![] y.place ∧
    (∀ x : B.Eigensystem ![], IsWeakLift O x.val → ∀ F : (PadicAlgCl p)[X], 1 ≤ ‖F.eval 1‖ →
      (∀ k : ℕ, ‖(χ x y.frob).coeff k - (F * chain y.frob).coeff k‖ < 1) →
      ∃ e : EllAdicIntegers[X], HasShape x y e ∧ e.eval 1 = 1) ∧
    1 ≤ ‖(twisted y.frob).eval 1‖}
  have hW (ν : ℕ) (g : Gal(Ω/E)) : ∃ δ : Gal(Ω/E), cyclotomicChar Ω p δ = 1 ∧
      W ∈ mostFrobeniiAt E (δ ^ p ^ ν * g) :=
    exists_eventually_hasRootChain_mostFrobeniiAt h_aux h_anti hVS B h_int hR h_scalar ν g
  obtain ⟨J, hJ_fin, hJ_ord, exponent, h_places⟩ := exists_isPrimeTriangle O.rankDiff
    hE h_gap hg₁_gen hg₁ hℓ h_inf_places hW
  refine ⟨J, hJ_fin, hJ_ord, exponent, fun ν hν ↦ ?_⟩
  obtain ⟨Q, h_triangle, hQ : ∀ j : J, Q.frobData j ∈ W⟩ := h_places ν hν
  -- The polynomials of `x₀` are those of the twist of `R` times the chain, as the traces of all
  -- powers agree.
  have hx₀ (g : Gal(Ω/E)) : χ x₀ g = twisted g * chain g := by
    refine charpoly_eq_mul_of_trace_pow_add _ _ _ fun k ↦ ?_
    simpa [_root_.smul_pow, pow_right_comm] using h_trace (g ^ k)
  have h_good (j : J) : Q.place j ∉ S := by
    obtain ⟨h_notMem, -⟩ := hQ j
    exact h_notMem
  have h_offLevel (j : J) : B.IsOffLevel (ℓ := p) ![] (Q.place j) := by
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
  have h_prod (j : J) : (∏ x : Near, e j x).eval 1 = 1 ∧
      ∀ x : Near, HasShape x.val (Q.frobData j) (∏ z : Near, e j z) :=
    hasRootChain_map_prod (algebraMap EllAdicIntegers ℂ) (he j) (h_string j)
  exact ⟨Q, h_triangle, h_good, h_offLevel, fun j ↦ ∏ x : Near, e j x,
    fun j ↦ (h_prod j).1, fun j x h_congr h_weak ↦ (h_prod j).2 ⟨x, h_congr, h_weak⟩⟩

end GoodTwists.Selmer
