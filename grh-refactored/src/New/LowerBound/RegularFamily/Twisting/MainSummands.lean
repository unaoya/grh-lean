module

public import New.LowerBound.RegularFamily.LevelGroupOrders
public import KeyTheorems.GoodTwists.LiftRepresentations.AttachedRepresentations
public import KeyTheorems.GoodTwists.LiftRepresentations.LocalLattices
public import KeyTheorems.GoodTwists.Selmer.SelmerData

/-!
# Main summands are Selmer data

A row is an `p`-adic representation `R` that satisfies `IsConjSelfDualWithInertiaBounds`. A main summand is a
lattice `u` in a row `R`, with the crystalline conditions above `p`; the row is the main summand
with scalars extended to `ℚ̄_p`.

* `GoodTwists.Selmer.IsConjSelfDualWithInertiaBounds.eventually_exists_selmerDatum_of_splitLevel`: over all large coefficient rings a
  row has a lattice that is a Selmer datum, with bounds for the global and the local terms.

Notions from other files:
* `GoodTwists.Selmer.IsConjSelfDualWithInertiaBounds`: the hypotheses on an `p`-adic representation of the Galois group
  of `D.E` under which its Selmer groups are estimated.
* `Selmer.IsLatticeIn`: `u` over the coefficient ring `O` is conjugate to `R` over `ℚ̄_p`.
* `GoodTwists.Selmer.SelmerDatum`: a lattice `T` with local conditions and the number `β_T`.
* `GoodTwists.Selmer.crysCocyclesAt`, `GoodTwists.Selmer.crysRelations`: the crystalline cocycles at a place above
  `p`, and the linear relations that hold on them.
* `NumberFields.CoeffRing.normLength`: a length over `O`, rescaled so that `O / p` has length `1`.

## Relation to the literature

See `New.GoodTwists.Twisting.TwistingTheorem` for related work.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

namespace Selmer.IsLatticeIn
end Selmer.IsLatticeIn

@[expose] public section

open GoodTwists

namespace New.Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer PadicHodge.Selmer Selmer
open GoodTwists.Selmer

open NumberField Matrix Period Fintype IsDiscreteValuationRing LinearMap Finset DFunLike

/-- A nonzero element of a coefficient ring divides the power given by its rounded-up valuation. -/
lemma coeffRing_dvd_primePowDivisibilityBound (p : ℕ) [ThePrime p] {O : CoeffRing p} {a : ↑O}
    (ha : a ≠ 0) : a ∣ (p : ↑O) ^ primePowDivisibilityBound a.val := by
  have h_ne : a.val ≠ 0 := fun h ↦ ha (Subtype.ext h)
  apply (O.dvd_iff_norm_le _ _).2
  have h_le : ellVal a.val ≤ ellVal (((p : ↑O) ^ primePowDivisibilityBound a.val).val) := by
    simpa [ellVal_pow] using ellVal_le_primePowDivisibilityBound h_ne
  have h_norm := ellVal_le_add_iff (x := a.val) (c := 0)
    (CoeffRing.norm_le_one ((p : ↑O) ^ primePowDivisibilityBound a.val))
  simpa using h_norm.1 (by simpa using h_le)

/-- A length `k` over `O` whose normalisation `O.normLength k` has a finite bound is finite. -/
lemma ne_top_of_normLength_le {p : ℕ} [ThePrime p] {O : CoeffRing p} {k : ℕ∞} {b : ENNReal}
    (hk : O.normLength k ≤ b) (hb : b ≠ ⊤) : k ≠ ⊤ := by
  rintro rfl
  exact hb (top_le_iff.1 hk)

/-- A continuous lattice with crystalline local conditions, a scalar inertia element
and finite bounds on the global and local terms gives a crystalline Selmer datum.
Formerly `IsConjSelfDualWithInertiaBounds.eventually_exists_selmerDatum` assembled the
datum for the standard family of main summands. -/
lemma _root_.GoodTwists.Selmer.exists_crystalline_selmerDatum_of_lattice
    {E n : Type} [Field E] [CMType E] [CMFieldWithRoot5040 E]
    {p : ℕ} [ThePrime p] [Fintype n] [DecidableEq n] [Nonempty n]
    {R : GalRep p E n} {O : CoeffRing p} {u : Gal(Ω/E) →* Matrix n n O}
    {bad places : Finset (FinPlace E)} {g₀ γ : Gal(Ω/E)} {ζ : ↑O}
    {globalBound localBound : ℕ}
    -- Lattice and places of ramification.
    (hu : IsLatticeIn R u) (h_cont : Continuous u) (h_subset : places ⊆ bad)
    (h_p : placesDividing E p ⊆ places)
    (h_unramified : ∀ g ∈ inertiaAbove (places : Set (FinPlace E))ᶜ, u g = 1)
    -- Crystalline local modules and length estimates.
    (h_finite : ∀ v : placesDividing E p, Module.Finite O (crysCocyclesAt v u))
    (h_span : Submodule.span O (Set.range u) = ⊤)
    (h_rank : ∑ v : placesDividing E p, Module.finrank O (crysCocyclesAt v u) ≤
      (card (placesDividing E p) + Core.numInfPlaces E) * card n)
    (h_global : O.normLength (congruenceTerm p u) ≤ globalBound)
    (h_local : O.normLength (placeTerms p u places + firstPrimeTerms p u g₀) ≤ localBound)
    -- The same scalar acts at both inertia elements.
    (h_inertia : γ ∈ inertiaAbove (places \ placesDividing E p))
    (h_scalar : ∀ b : Bool, u (idOrConjInv b γ) = ζ • 1)
    (h_unit : IsUnit (ζ ^ 2 - 1)) :
    ∃ T : SelmerDatum p bad g₀ O n, IsLatticeIn R T.ρ ∧ T.places = places ∧
      T.localRelations = crysRelations T.ρ ∧ O.normLength T.β ≤ (globalBound : ENNReal) + localBound := by
  let T : SelmerDatum p bad g₀ O n :=
    { nonempty := inferInstance
      ρ := u
      isLocallyConstant M s := (isOpen_discrete s).preimage (h_cont.matrix_map continuous_quot_mk)
      places := places
      subset := h_subset
      placesDividing_subset := h_p
      unramified := h_unramified
      Z v := crysCocyclesAt v u
      finite_Z := h_finite
      apply_mul_of_mem_Z _ _ hz := crysCocycles.apply_mul hz
      coboundary_mem_Z _ b := crysCocycles.coboundary_mem b
      span_range_eq_top := h_span
      sum_finrank_Z_le := h_rank
      congruenceTerm_ne_top := ne_top_of_normLength_le h_global (by finiteness)
      localTerms_ne_top := ne_top_of_normLength_le h_local (by finiteness)
      γ := γ
      ζ := ζ
      γ_mem_inertiaAbove := h_inertia
      ρ_eq_smul_one := h_scalar
      isUnit_sq_sub_one := h_unit }
  refine ⟨T, hu, rfl, rfl, ?_⟩
  calc O.normLength T.β = O.normLength T.globalTerm + O.normLength T.localTerms := map_add ..
    _ ≤ (globalBound : ENNReal) + localBound := add_le_add h_global h_local

/-- A trace identity for the ambient representation gives the same identity
on its integral lattice. Formerly `IsConjSelfDualWithInertiaBounds.trace_lattice_conjGal`
used the trace identity of the standard main summand. -/
lemma _root_.Selmer.IsLatticeIn.trace_conjGal_of_trace_conj
    {E n : Type} [Field E] [CMType E] [EmbeddedNumberField E]
    {p t : ℕ} [ThePrime p] [Fintype n] [DecidableEq n]
    {R : GalRep p E n} {O : CoeffRing p} {u : Gal(Ω/E) →* Matrix n n O}
    (hu : IsLatticeIn R u)
    (h_dual : ∀ g : Gal(Ω/E), (R (conjGal g)).val.trace =
      cyclotomicInv p E (PadicAlgCl p) g ^ (t - 1) * (R g⁻¹).val.trace)
    (g : Gal(Ω/E)) :
    (u (conjGal g)).trace = cyclotomicInv p E O g ^ (t - 1) * (u g⁻¹).trace := by
  have h := h_dual g
  rw [← hu.trace_eq, ← hu.trace_eq] at h
  simpa [Subtype.ext_iff, cyclotomicInv] using h

/-- If a lattice action spans all matrices, its trace identity determines the scalar
at the conjugate inverse of an element acting by a scalar. Formerly
`IsConjSelfDualWithInertiaBounds.conjGal_inv_eq_smul_one` supplied the trace identity
from a main summand of the standard family. -/
lemma _root_.GoodTwists.Selmer.conjGal_inv_eq_smul_one_of_trace_conj
    {E n : Type} [Field E] [CMType E] [EmbeddedNumberField E]
    {p t : ℕ} [ThePrime p] [Fintype n] [DecidableEq n]
    {O : CoeffRing p} {u : Gal(Ω/E) →* Matrix n n O}
    (h_dual : ∀ g : Gal(Ω/E),
      (u (conjGal g)).trace = cyclotomicInv p E O g ^ (t - 1) * (u g⁻¹).trace)
    (h_span_top : Submodule.span O (Set.range u) = ⊤) {g : Gal(Ω/E)} {y : ↑O}
    (hy : u g = y • 1) :
    u (conjGal g)⁻¹ = (cyclotomicInv p E O g⁻¹ ^ (t - 1) * y) • 1 := by
  -- The `u x` span all matrices, so it is enough to compare traces against them.
  set y' : ↑O := cyclotomicInv p E O g⁻¹ ^ (t - 1) * y with hy'
  have h_trace (x : Gal(Ω/E)) :
      (u x * u (conjGal g)⁻¹).trace = (u x * y' • (1 : Matrix n n O)).trace := by
    -- Self-duality at `x^c g⁻¹` and at `x^c`: both traces are multiples of `tr u (x^c)⁻¹`.
    have h_dual_xg : (u x * u (conjGal g)⁻¹).trace =
        cyclotomicInv p E O (conjGal x * g⁻¹) ^ (t - 1) * (y * (u (conjGal x)⁻¹).trace) := by
      simpa [hy] using h_dual (conjGal x * g⁻¹)
    have h_dual_x : (u x).trace =
        cyclotomicInv p E O (conjGal x) ^ (t - 1) * (u (conjGal x)⁻¹).trace := by
      simpa using h_dual (conjGal x)
    rw [h_dual_xg, Matrix.mul_smul, mul_one, trace_smul, smul_eq_mul, h_dual_x, map_mul, hy']
    ring
  have h_forms : traceLinearMap n O O ∘ₗ mulRight O (u (conjGal g)⁻¹) =
      traceLinearMap n O O ∘ₗ mulRight O (y' • (1 : Matrix n n O)) :=
    ext_on_range h_span_top h_trace
  exact ext_iff_trace_mul_left.2 (LinearMap.ext_iff.1 h_forms)

/-- A scalar obtained from a group action on a nonzero finite free module is a
unit. Formerly `IsConjSelfDualWithInertiaBounds.isUnit_of_eq_smul_one` used the
positive rank of a main summand. -/
lemma _root_.GoodTwists.Selmer.isUnit_of_scalar_lattice_action
    {G O n : Type} [Group G] [CommRing O] [Fintype n] [DecidableEq n] [Nonempty n]
    {u : G →* Matrix n n O} {g : G} {α : O} (h : u g = α • 1) : IsUnit α := by
  have h_pow : IsUnit (α ^ card n) := by simpa [h] using isUnits_det_units (u.toHomUnits g)
  exact (isUnit_pow_iff (Fintype.card_pos (α := n)).ne').1 h_pow

/-- The scalar action at a lattice element and its conjugate inverse bounds the
global term by the valuation of the difference of the relevant cyclotomic power
from one. Formerly `IsConjSelfDualWithInertiaBounds.normLength_congruenceTerm_le`
specialized to a standard level prime. -/
lemma _root_.GoodTwists.Selmer.normLength_congruenceTerm_le_of_scalar
    {E n : Type} [Field E] [CMType E] [EmbeddedNumberField E]
    {p t q : ℕ} [ThePrime p] [Fintype n] [DecidableEq n] [Nonempty n]
    {O : CoeffRing p} {u : Gal(Ω/E) →* Matrix n n O}
    (h_span_top : Submodule.span O (Set.range u) = ⊤)
    {g : Gal(Ω/E)} {α : ↑O} {bound : ENNReal}
    (h_cyc : (cyclotomicChar Ω p g : ℤ_[p]) = q ^ card n)
    (hg : u g = α • 1)
    (h_conj : u (conjGal g)⁻¹ = (cyclotomicInv p E O g⁻¹ ^ (t - 1) * α) • 1)
    (h_order : ellVal (q ^ (card n * (t - 1 + 1)) - 1 : PadicAlgCl p) ≤ bound) :
    O.normLength (congruenceTerm p u) ≤ card n * bound := by
  let δ : ↑O := α - cyclotomicCharIn O Ω p (conjGal g) * (cyclotomicInv p E O g⁻¹ ^ (t - 1) * α)
  have hδ : δ.val = (1 - q ^ (card n * (t - 1 + 1))) * α.val := by
    simp [δ, cyclotomicInv, h_cyc, ← mul_assoc, pow_succ', ← one_sub_mul, pow_mul]
  have hα : ‖α.val‖ = 1 := (O.isUnit_iff_norm_eq_one α).1 (isUnit_of_scalar_lattice_action hg)
  have h_gap : ellVal δ.val ≤ ellVal (q ^ (card n * (t - 1 + 1)) - 1 : PadicAlgCl p) :=
    ellVal_le_ellVal (by rw [hδ, norm_mul, hα, mul_one, norm_sub_rev])
  have h_term : congruenceTerm p u ≤ card n * addVal O δ := congruenceTerm_le h_span_top hg h_conj
  grw [h_term, O.normLength_natCast_mul, O.normLength_addVal, h_gap, h_order]

/-- The congruence length is bounded by the lattice rank times a uniform cyclotomic
valuation bound over the allowed exponents. Formerly
`IsConjSelfDualWithInertiaBounds.normLength_congruenceTerm_le` used the exponent
range of the standard level. -/
lemma _root_.GoodTwists.Selmer.normLength_congruenceTerm_le_of_rank_and_trace
    {E n : Type} [Field E] [CMType E] [EmbeddedNumberField E]
    {p t q rankBound weightBound : ℕ} [ThePrime p] [Fintype n] [DecidableEq n]
    {O : CoeffRing p} {u : Gal(Ω/E) →* Matrix n n O} {bound : ENNReal}
    (h_rank : card n ∈ Set.Icc 1 rankBound) (h_weight : t ≤ weightBound)
    (h_weight_pos : 0 < weightBound)
    (h_valuation : ∀ d ∈ Set.Icc 1 (rankBound * weightBound),
      ellVal (q ^ d - 1 : PadicAlgCl p) ≤ bound)
    (h_dual : ∀ g : Gal(Ω/E),
      (u (conjGal g)).trace = cyclotomicInv p E O g ^ (t - 1) * (u g⁻¹).trace)
    (h_span : Submodule.span O (Set.range u) = ⊤)
    {g : Gal(Ω/E)} {α : ↑O}
    (h_cyc : (cyclotomicChar Ω p g : ℤ_[p]) = q ^ card n) (hg : u g = α • 1) :
    O.normLength (congruenceTerm p u) ≤ card n * bound := by
  let : Nonempty n := Fintype.card_pos_iff.1 h_rank.1
  have h_exp : card n * (t - 1 + 1) ∈ Set.Icc 1 (rankBound * weightBound) :=
    ⟨mul_pos h_rank.1 (t - 1).succ_pos,
      mul_le_mul' h_rank.2 (by omega)⟩
  exact normLength_congruenceTerm_le_of_scalar h_span h_cyc hg
    (conjGal_inv_eq_smul_one_of_trace_conj h_dual h_span hg) (h_valuation _ h_exp)

/-- Normalize the valuation of the lattice determinant using the corresponding determinant
in the ambient representation. Formerly `normLength_addVal_det_sub_one` used the standard field. -/
lemma _root_.Selmer.IsLatticeIn.normLength_detSubOne_eq_ellVal
    {E n : Type} [Field E] [EmbeddedNumberField E] {p : ℕ} [ThePrime p]
    [Fintype n] [DecidableEq n]
    {R : GalRep p E n} {O : CoeffRing p} {u : Gal(Ω/E) →* Matrix n n O}
    (hu : IsLatticeIn R u) (g : Gal(Ω/E)) :
    O.normLength (addVal O (u g - 1).det) = ellVal ((R g).1 - 1).det := by
  obtain ⟨Φ, -, hΦ_u, hΦ_det_trace⟩ := hu.exists_algHom
  rw [O.normLength_addVal, ← (hΦ_det_trace (u g - 1)).1, map_sub, map_one, hΦ_u]

/-- The local term is bounded by the determinant of the ambient action at an inertia element.
The exponent `m` kills the inertia action, and combining it with a power of `p` bounds the
cohomology on each quotient lattice. Formerly the standard main summand supplied these conditions
inside `IsConjSelfDualWithInertiaBounds.normLength_localTerm_le`. -/
lemma _root_.GoodTwists.Selmer.normLength_localTerm_le_of_inertia
    {E n : Type} [Field E] [CMType E] [EmbeddedNumberField E]
    {p m : ℕ} [ThePrime p] [Fintype n] [DecidableEq n]
    {R : GalRep p E n} {O : CoeffRing p} {u : Gal(Ω/E) →* Matrix n n O}
    (hu : IsLatticeIn R u) {v : FinPlace E} (γ : inertiaGroup Gal(Ω/E) (placeOver v))
    (hℓ_unit : (placeOver v).valuation p = 1) (hm_unit : (placeOver v).valuation m = 1)
    (hm_pow : ∀ g ∈ inertiaGroup Gal(Ω/E) (placeOver v), u (g ^ m) = 1)
    (h_near : ∀ᶠ g in nhds 1, g ∈ inertiaGroup Gal(Ω/E) (placeOver v) → u g = 1) :
    O.normLength (localTerm u v) ≤ ellVal ((R γ).1 - 1).det := by
  have h_term : localTerm u v ≤ addVal O (u γ - 1).det := by
    refine iSup₂_le fun a ha ↦ tsub_le_iff_left.2 ?_
    let M := primePowDivisibilityBound a.val
    have hM := coeffRing_dvd_primePowDivisibilityBound p ha
    have h_val_one : (placeOver v).valuation (m * p ^ M : ℕ) = 1 := by simp [hℓ_unit, hm_unit]
    grw [length_localCocycles_le (nsmul_quot_eq_zero hM) v.isPlaceOver_placeOver
      hm_pow h_near γ h_val_one, length_ker_le_addVal_det]
  grw [h_term, hu.normLength_detSubOne_eq_ellVal]

open GoodTwists.Selmer GoodTwists.Selmer.IsConjSelfDualWithInertiaBounds in
/-- At a ramified place away from `p`, the inertia bound on the representation bounds the
normalized length of the local lattice term by the rank times the valuation of the common
inertia group order. Formerly `IsConjSelfDualWithInertiaBounds.normLength_localTerm_le`
used the standard level and group order. -/
lemma _root_.GoodTwists.Selmer.IsConjSelfDualWithInertiaBounds.normLength_localTerm_le_of_level
    {E n : Type} [Field E] [CMType E] [EmbeddedNumberField E]
    {p : ℕ} [ThePrime p] [PadicIso p] [Fintype n] [DecidableEq n]
    {ramified : Set (FinPlace E)} {level : LiftLevel E} {groupOrder : ℕ}
    {ranks : LiftRankBounds} {weights : LiftWeightSchedule E} {t : ℕ}
    {J : (E →+* ℂ) → Multiset ℤ} {R : GalRep p E n}
    {O : CoeffRing p} {u : Gal(Ω/E) →* Matrix n n O}
    (hrow : IsConjSelfDualWithInertiaBounds ramified level groupOrder ranks weights t J R)
    (hu : IsLatticeIn R u) {v : FinPlace E} (hv : v ∈ ramified \ placesDividing E p) :
    O.normLength (localTerm u v) ≤ card n * padicValNat p groupOrder := by
  -- The term is at most the valuation of `det (u γ - 1)` for the inertial `γ` of the row.
  let γ := levelInertiaGenerator (· ∈ level.chosenPlaces) v.isPlaceOver_placeOver
  let m := levelInertiaExponent v.q (card n)
  obtain ⟨-, hm_unit : (placeOver v).valuation m = 1,
    hm_pow : ∀ s ∈ inertiaGroup Gal(Ω/E) (placeOver v), R (s ^ m) = 1,
    h_det : ellVal ((R γ).1 - 1).det ≤ card n * padicValNat p groupOrder, -⟩ :=
    hrow.inertia_above_M_spec v hv v.isPlaceOver_placeOver
  have hℓ_unit : (placeOver v).valuation p = 1 :=
    v.isPlaceOver_placeOver.valuation_natCast_eq_one_iff.2 hv.2
  have h_near : ∀ᶠ s in nhds 1, s ∈ inertiaGroup Gal(Ω/E) (placeOver v) → u s = 1 := by
    obtain ⟨⟨h_near_R, -⟩, -⟩ := hrow.local_conditions v (by simp) v.isPlaceOver_placeOver
    filter_upwards [h_near_R hℓ_unit] with s hRs hs using hu.eq_one (hRs hs)
  exact (normLength_localTerm_le_of_inertia hu γ hℓ_unit hm_unit
    (fun g hg ↦ hu.eq_one (hm_pow g hg)) h_near).trans h_det

/-- The two distinguished local terms are the determinant valuations at the element and its
conjugate inverse. Formerly `IsConjSelfDualWithInertiaBounds.normLength_firstPrimeTerms_le`
computed this sum for the standard tame generator. -/
lemma _root_.Selmer.IsLatticeIn.normLength_firstPrimeTerms_eq
    {E n : Type} [Field E] [CMType E] [EmbeddedNumberField E] {p : ℕ} [ThePrime p]
    [Fintype n] [DecidableEq n]
    {R : GalRep p E n} {O : CoeffRing p} {u : Gal(Ω/E) →* Matrix n n O}
    (hu : IsLatticeIn R u) (γ : Gal(Ω/E)) :
    O.normLength (firstPrimeTerms p u γ) =
      ellVal ((R γ).1 - 1).det + ellVal ((R (conjGal γ)⁻¹).1 - 1).det := by
  rw [firstPrimeTerms, map_sum, Fintype.sum_bool]
  simp only [hu.normLength_detSubOne_eq_ellVal, idOrConjInv, Bool.cond_false, Bool.cond_true]

open scoped Classical in
/-- Sum the local bounds over the places away from `p` and include the two distinguished terms.
Formerly `IsConjSelfDualWithInertiaBounds.normLength_placeTerms_add_firstPrimeTerms_le`
counted the places of the standard family. -/
lemma _root_.GoodTwists.Selmer.normLength_placeTerms_add_firstPrimeTerms_le_of_bounds
    {E n : Type} [Field E] [CMType E] [EmbeddedNumberField E] {p count : ℕ} [ThePrime p]
    [Fintype n] [DecidableEq n]
    {O : CoeffRing p} {u : Gal(Ω/E) →* Matrix n n O} {S : Finset (FinPlace E)}
    {γ : Gal(Ω/E)} {b : ENNReal}
    (h_card : #({v ∈ S | v ∉ placesDividing E p} : Finset (FinPlace E)) ≤ count)
    (h_places : ∀ v ∈ S, v ∉ placesDividing E p → O.normLength (localTerm u v) ≤ b)
    (h_first : O.normLength (firstPrimeTerms p u γ) ≤ 2 * b) :
    O.normLength (placeTerms p u S + firstPrimeTerms p u γ) ≤ ((count : ENNReal) + 2) * b := by
  classical
  let S' : Finset (FinPlace E) := {v ∈ S | v ∉ placesDividing E p}
  have h_sum : O.normLength (placeTerms p u S) ≤ #S' • b :=
    calc _ = ∑ v ∈ S', O.normLength (localTerm u v) := by rw [placeTerms, map_sum]
      _ ≤ _ := sum_le_card_nsmul S' _ b fun v hv ↦
        h_places v (mem_filter.1 hv).1 (mem_filter.1 hv).2
  calc _ ≤ count • b + 2 * b := by grw [map_add, h_sum, h_card, h_first]
    _ = _ := by simp [add_mul]

/-- A bound for the negative jumps at each conjugate pair gives the bound over all
complex embeddings. Formerly `IsConjSelfDualWithInertiaBounds.sum_countP_neg_le`
used the negative jumps of a main summand. -/
lemma _root_.GoodTwists.Selmer.sum_countP_neg_le_of_conj
    {E : Type} [Field E] [CMType E] {J : (E →+* ℂ) → Multiset ℤ} {rankBound : ℕ}
    (h_neg : ∀ σ, (J σ).countP (· < 0) + (J (star σ)).countP (· < 0) ≤ rankBound) :
    ∑ σ : E →+* ℂ, (J σ).countP (· < 0) ≤ Core.numInfPlaces E * rankBound := by
  -- An embedding and its conjugate have at most `rankBound` negative jumps together.
  let neg (σ : E →+* ℂ) : ℕ := (J σ).countP (· < 0)
  have h_star : ∑ σ, neg (star σ) = ∑ σ, neg σ := star_involutive.bijective.sum_comp neg
  refine Nat.le_of_mul_le_mul_left ?_ two_pos
  calc 2 * ∑ σ, neg σ = ∑ σ, (neg σ + neg (star σ)) := by rw [sum_add_distrib, h_star, two_mul]
    _ ≤ ∑ _ : E →+* ℂ, rankBound := sum_mono h_neg
    _ = 2 * (Core.numInfPlaces E * rankBound) := by
      simp [Embeddings.card, finrank_eq_two_mul_card_infinitePlace, mul_assoc]

/-- For potentially crystalline local lattices, sum the rank formula for crystalline
cocycles using the bound on negative jumps at each conjugate pair. Formerly
`IsConjSelfDualWithInertiaBounds.sum_finrank_crysCocyclesAt_le` supplied the local hypotheses
from the standard main summand. -/
lemma _root_.GoodTwists.Selmer.sum_finrank_crysCocyclesAt_le_of_conj_jumps
    {E n : Type} [Field E] [CMType E] [CMFieldWithRoot5040 E]
    {p : ℕ} [ThePrime p] [PadicIso p] [Fintype n] [DecidableEq n]
    {O : CoeffRing p} {u : Gal(Ω/E) →* Matrix n n O} {J : (E →+* ℂ) → Multiset ℤ}
    (h_jumps : ∀ (v : placesDividing E p) (g : Gp p),
      HasJumps (localLattice u v).ρ (coefficientEmbedding O g) (J (complexEmbeddingAt v g)))
    (h_potCrys : ∀ v : placesDividing E p, IsPotentiallyCrystalline (localLattice u v).ρ)
    (h_neg : ∀ σ, (J σ).countP (· < 0) + (J (star σ)).countP (· < 0) ≤ card n) :
    ∑ v : placesDividing E p, Module.finrank O (crysCocyclesAt v u) ≤
      (card (placesDividing E p) + Core.numInfPlaces E) * card n := by
  classical
  let negJumps (v : placesDividing E p) : ℕ :=
    ∑ σ with ∃ g : Gp p, complexEmbeddingAt v g = σ, (J σ).countP (· < 0)
  have h_rank (v : placesDividing E p) :
      Module.finrank O (crysCocyclesAt v u) = card n + negJumps v :=
    (finrank_crysCocycles_eq_add_neg_jumps (localChart p E v).inducesPlace.2 (h_potCrys v)
      (h_jumps v)).trans (by simp [negJumps])
  -- Each embedding is counted at one place at most.
  have h_sum : ∑ v, negJumps v ≤ Core.numInfPlaces E * card n :=
    (sum_complexEmbeddingOf_le _).trans (sum_countP_neg_le_of_conj h_neg)
  calc _ = card (placesDividing E p) * card n + ∑ v, negJumps v := by
        simp [h_rank, sum_add_distrib]
    _ ≤ (card (placesDividing E p) + Core.numInfPlaces E) * card n := by grw [h_sum, add_mul]

/-- For a lattice with crystalline local conditions, scalar inertia away from `p`
also supplies scalar action at the conjugate inverse by the trace identity.
The places of the datum are the places above `p` together with the specified
ramification set. Formerly `IsConjSelfDualWithInertiaBounds.eventually_exists_selmerDatum`
did this for the standard level primes. -/
lemma _root_.GoodTwists.Selmer.exists_crystalline_selmerDatum_of_scalar_inertia
    {E n : Type} [Field E] [CMType E] [CMFieldWithRoot5040 E]
    {p t : ℕ} [ThePrime p] [Fintype n] [DecidableEq n] [Nonempty n]
    {R : GalRep p E n} {O : CoeffRing p} {u : Gal(Ω/E) →* Matrix n n O}
    {bad : Finset (FinPlace E)} {ramified : Set (FinPlace E)} {g₀ : Gal(Ω/E)}
    {globalBound localBound : ℕ}
    -- The lattice and its places of ramification.
    (hu : IsLatticeIn R u) (h_cont : Continuous u)
    (h_bad : ↑(placesDividing E p) ∪ ramified ⊆ ↑bad)
    (h_unramified : ∀ g ∈ inertiaAbove (↑(placesDividing E p) ∪ ramified)ᶜ, u g = 1)
    -- The scalar inertia element and the trace relation.
    (h_scalar : ∃ γ ∈ inertiaAbove (ramified \ ↑(placesDividing E p)), ∃ ζ : ↑O,
      u γ = ζ • 1 ∧ IsUnit (ζ ^ 2 - 1))
    (h_dual : ∀ g : Gal(Ω/E),
      (u (conjGal g)).trace = cyclotomicInv p E O g ^ (t - 1) * (u g⁻¹).trace)
    (h_span : Submodule.span O (Set.range u) = ⊤)
    -- Crystalline local modules and length bounds.
    (h_finite : ∀ v : placesDividing E p, Module.Finite O (crysCocyclesAt v u))
    (h_rank : ∑ v : placesDividing E p, Module.finrank O (crysCocyclesAt v u) ≤
      (card (placesDividing E p) + Core.numInfPlaces E) * card n)
    (h_global : O.normLength (congruenceTerm p u) ≤ globalBound)
    (h_local : ∀ S : Finset (FinPlace E), ↑S = ↑(placesDividing E p) ∪ ramified →
      O.normLength (placeTerms p u S + firstPrimeTerms p u g₀) ≤ localBound) :
    ∃ T : SelmerDatum p bad g₀ O n, IsLatticeIn R T.ρ ∧
      ↑T.places = ↑(placesDividing E p) ∪ ramified ∧
      T.localRelations = crysRelations T.ρ ∧ O.normLength T.β ≤ (globalBound : ENNReal) + localBound := by
  classical
  obtain ⟨γ, ⟨v, ⟨hv_ramified, hv_p⟩, hγ⟩, ζ, hζ, h_unit⟩ := h_scalar
  let S : Finset (FinPlace E) := ((finite_toSet _).subset h_bad).toFinset
  have hS : ↑S = ↑(placesDividing E p) ∪ ramified := Set.Finite.coe_toFinset _
  -- The character is trivial on inertia away from `p`.
  have hζ' : u (conjGal γ)⁻¹ = ζ • 1 := by
    simp [conjGal_inv_eq_smul_one_of_trace_conj h_dual h_span hζ, cyclotomicInv,
      cyclotomicChar_eq_one_of_mem_inertiaAbove ⟨v, hv_p, hγ⟩]
  obtain ⟨T, h_lattice, h_places, h_crys, h_length⟩ :=
    exists_crystalline_selmerDatum_of_lattice hu h_cont
      (coe_subset.1 (hS.le.trans h_bad)) (Set.subset_union_left.trans hS.ge)
      (fun g hg ↦ h_unramified g (by simpa only [hS] using hg))
      h_finite h_span h_rank h_global (h_local S hS)
      ⟨v, ⟨hS.superset (.inr hv_ramified), hv_p⟩, hγ⟩ (Bool.forall_bool.2 ⟨hζ', hζ⟩) h_unit
  exact ⟨T, h_lattice, by simpa only [h_places] using hS, h_crys, h_length⟩

open GoodTwists.Selmer GoodTwists.Selmer.IsConjSelfDualWithInertiaBounds in
/-- Over places above `p`, the sum of crystalline cocycle ranks is bounded by the
representation rank times the total number of such places and infinite places.
Formerly `IsConjSelfDualWithInertiaBounds.sum_finrank_crysCocyclesAt_le` used the standard level. -/
lemma _root_.GoodTwists.Selmer.IsConjSelfDualWithInertiaBounds.sum_finrank_crysCocyclesAt_le_of_level
    {E n : Type} [Field E] [CMType E] [CMFieldWithRoot5040 E]
    {p : ℕ} [ThePrime p] [PadicIso p] [Fintype n] [DecidableEq n]
    {ramified : Set (FinPlace E)} {level : LiftLevel E} {groupOrder : ℕ}
    {ranks : LiftRankBounds} {weights : LiftWeightSchedule E} {t : ℕ}
    {J : (E →+* ℂ) → Multiset ℤ} {R : GalRep p E n}
    {O : CoeffRing p} {u : Gal(Ω/E) →* Matrix n n O}
    (hrow : IsConjSelfDualWithInertiaBounds ramified level groupOrder ranks weights t J R)
    (hu : IsLatticeIn R u) :
    ∑ v : placesDividing E p, Module.finrank O (crysCocyclesAt v u) ≤
      (card (placesDividing E p) + Core.numInfPlaces E) * card n :=
  sum_finrank_crysCocyclesAt_le_of_conj_jumps
    (hrow.toIsConjSelfDualOfLevel.hasJumps_localLattice hu)
    (fun v ↦ (hrow.toIsConjSelfDualOfLevel.inClass_localLattice hrow hu v).isPotentiallyCrystalline)
    hrow.card_neg_le

open GoodTwists.Selmer GoodTwists.Selmer.IsConjSelfDualWithInertiaBounds in
/-- At a chosen ramified place away from `p`, the determinant bounds at the tame
inertia generator and its conjugate inverse bound the sum of the two terms.
Formerly `IsConjSelfDualWithInertiaBounds.normLength_firstPrimeTerms_le` used the standard level. -/
lemma _root_.GoodTwists.Selmer.IsConjSelfDualWithInertiaBounds.normLength_firstPrimeTerms_le_of_level
    {E n : Type} [Field E] [CMType E] [EmbeddedNumberField E]
    {p : ℕ} [ThePrime p] [PadicIso p] [Fintype n] [DecidableEq n]
    {ramified : Set (FinPlace E)} {level : LiftLevel E} {groupOrder : ℕ}
    {ranks : LiftRankBounds} {weights : LiftWeightSchedule E} {t : ℕ}
    {J : (E →+* ℂ) → Multiset ℤ} {R : GalRep p E n}
    {O : CoeffRing p} {u : Gal(Ω/E) →* Matrix n n O}
    (hrow : IsConjSelfDualWithInertiaBounds ramified level groupOrder ranks weights t J R)
    (hu : IsLatticeIn R u) {w : FinPlace E} (hw_chosen : w ∈ level.chosenPlaces)
    (hw : w ∈ ramified \ placesDividing E p) :
    O.normLength (firstPrimeTerms p u w.isPlaceOver_placeOver.tameGenerator) ≤
      2 * (card n * padicValNat p groupOrder) := by
  obtain ⟨hγ, -, -, h_det, h_det_conj⟩ := hrow.inertia_above_M_spec w hw w.isPlaceOver_placeOver
  rw [← hγ hw_chosen, hu.normLength_firstPrimeTerms_eq, two_mul]
  exact add_le_add h_det h_det_conj

open Selmer.IsLatticeIn in
/-- If the ambient action is scalar, any diagonal entry recovers that scalar
and gives the scalar action on the lattice.
Formerly `Selmer.IsLatticeIn.latticeScalarAt_spec` used the standard field. -/
lemma _root_.Selmer.IsLatticeIn.diagonal_eq_of_scalar
    {E n : Type} [Field E] [EmbeddedNumberField E] {p : ℕ} [ThePrime p]
    [Fintype n] [DecidableEq n] {R : GalRep p E n}
    {O : CoeffRing p} {u : Gal(Ω/E) →* Matrix n n O}
    (hu : IsLatticeIn R u) {γ : Gal(Ω/E)}
    {y : PadicAlgCl p} (hRγ : (R γ).1 = y • 1) (i : n) :
    (u γ i i : PadicAlgCl p) = y ∧ u γ = u γ i i • 1 := by
  obtain ⟨Q, hQ⟩ := hu
  have h_conj : (u γ).map O.val.val = y • 1 := (hQ γ).symm.trans (by simp [hRγ])
  have h_diag : (u γ i i : PadicAlgCl p) = y := by
    simpa using congrFun₂ h_conj i i
  refine ⟨h_diag, Matrix.ext fun j k ↦ Subtype.ext ?_⟩
  by_cases hjk : j = k <;>
    simpa [Matrix.one_apply, hjk, h_diag] using congrFun₂ h_conj j k

open GoodTwists.Selmer GoodTwists.Selmer.IsConjSelfDualWithInertiaBounds in
/-- Over two split level primes, there are at most four times the number of
infinite places to count away from `p`. Sum their local lattice terms and the
two extra terms at a chosen tame inertia generator.
Formerly `IsConjSelfDualWithInertiaBounds.normLength_placeTerms_add_firstPrimeTerms_le`
used the standard cyclotomic stage and level. -/
lemma _root_.GoodTwists.Selmer.IsConjSelfDualWithInertiaBounds.normLength_placeTerms_add_firstPrimeTerms_le_of_splitLevel
    {P : Parameters} {s p : ℕ} [ThePrime p] [PadicIso p] {n : Type} [Fintype n] [DecidableEq n]
    {level : LiftLevel (P.E s)} {groupOrder : ℕ} {ranks : LiftRankBounds}
    {weights : LiftWeightSchedule (P.E s)} {t : ℕ} {J : (P.E s →+* ℂ) → Multiset ℤ}
    {R : GalRep p (P.E s) n} {O : CoeffRing p} {u : Gal(Ω/P.E s) →* Matrix n n O}
    (hrow : IsConjSelfDualWithInertiaBounds (placesAbovePrimes (P.E s) level.levelPrime)
      level groupOrder ranks weights t J R) (hu : IsLatticeIn R u)
    -- The two split primes and their common generator in the quadratic field.
    {a : 𝓞 P.K}
    (h_norm : a * star a = ((level.levelPrime 0 * level.levelPrime 1 : ℕ) : 𝓞 P.K))
    (h_prime : ∀ i, Nat.Prime (level.levelPrime i)) (h_distinct : Function.Injective level.levelPrime)
    (h_split : ∀ i, level.levelPrime i ≡ 1 [MOD P.q₁ s * P.d])
    -- The places of the Selmer datum and the distinguished chosen place.
    {S : Finset (FinPlace (P.E s))}
    (hS : ↑S = placesDividing (P.E s) p ∪ placesAbovePrimes (P.E s) level.levelPrime)
    {w : FinPlace (P.E s)} (hw_chosen : w ∈ level.chosenPlaces)
    (hw : w ∈ placesAbovePrimes (P.E s) level.levelPrime \ placesDividing (P.E s) p) :
    O.normLength (placeTerms p u S + firstPrimeTerms p u w.isPlaceOver_placeOver.tameGenerator) ≤
      (4 * Core.numInfPlaces (P.E s) + 2) * card n * padicValNat p groupOrder := by
  classical
  let : ∀ i, Fact (level.levelPrime i).Prime := fun i ↦ ⟨h_prime i⟩
  have h_mem (v : FinPlace (P.E s)) (hvS : v ∈ S) (hvℓ : v ∉ placesDividing (P.E s) p) :
      v ∈ placesAbovePrimes (P.E s) level.levelPrime \ placesDividing (P.E s) p :=
    ⟨(hS.subset hvS).resolve_left hvℓ, hvℓ⟩
  have h_product := NumberFields.star_algebraMap_mul_algebraMap_eq_natCast (E := P.E s) h_norm
  have h_factors := NumberFields.mul_star_eq_prime_mul_coprime
    (a := star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) a))
    (by simpa only [star_star] using h_product) h_prime h_distinct
  have h_card : #({v ∈ S | v ∉ placesDividing (P.E s) p} : Finset (FinPlace (P.E s))) ≤
      4 * Core.numInfPlaces (P.E s) :=
    card_le_of_subset_placesAbovePrimes h_split h_factors fun v hv ↦
      (h_mem v (mem_filter.1 hv).1 (mem_filter.1 hv).2).1
  have h := normLength_placeTerms_add_firstPrimeTerms_le_of_bounds h_card
    (fun v hv hvℓ ↦ hrow.normLength_localTerm_le_of_level hu (h_mem v hv hvℓ))
    (hrow.normLength_firstPrimeTerms_le_of_level hu hw_chosen hw)
  simpa [mul_assoc] using h

open GoodTwists.Selmer GoodTwists.Selmer.IsConjSelfDualWithInertiaBounds in
/-- For a split level, the residue group order bounds the global congruence
term. The scalar inertia action specifies the cyclotomic exponent and the
trace identity supplies the relation on the integral lattice.
Formerly `IsConjSelfDualWithInertiaBounds.normLength_congruenceTerm_le` used the standard level. -/
lemma _root_.GoodTwists.Selmer.IsConjSelfDualWithInertiaBounds.normLength_congruenceTerm_le_of_splitLevel
    {P : Parameters} {s p : ℕ} [ThePrime p] [PadicIso p] {n : Type} [Fintype n] [DecidableEq n]
    {ramified : Set (FinPlace (P.E s))} {level : LiftLevel (P.E s)} {groupOrder : ℕ}
    {ranks : LiftRankBounds} {weights : LiftWeightSchedule (P.E s)} {t : ℕ}
    {J : (P.E s →+* ℂ) → Multiset ℤ} {R : GalRep p (P.E s) n}
    {O : CoeffRing p} {u : Gal(Ω/P.E s) →* Matrix n n O}
    (hrow : IsConjSelfDualWithInertiaBounds ramified level groupOrder ranks weights t J R)
    (hu : IsLatticeIn R u)
    -- The split level and its residue group order.
    {a : 𝓞 P.K}
    (h_norm : a * star a = ((level.levelPrime 0 * level.levelPrime 1 : ℕ) : 𝓞 P.K))
    (h_prime : ∀ i, Nat.Prime (level.levelPrime i)) (h_distinct : Function.Injective level.levelPrime)
    (h_split : ∀ i, level.levelPrime i ≡ 1 [MOD P.q₁ s * P.d])
    (h_order : groupOrder = residueLinearGroupOrder
      (FinPlace.ofAbovePrimeDividing (star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) a)) level.levelPrime)
      (ranks.r * ranks.t)) (ht : 0 < ranks.t)
    -- Scalar action and its cyclotomic character.
    (h_span : Submodule.span O (Set.range u) = ⊤) {g : Gal(Ω/P.E s)} {i : Fin 2} {α : ↑O}
    (h_cyc : (cyclotomicChar Ω p g : ℤ_[p]) = level.levelPrime i ^ card n) (hg : u g = α • 1) :
    O.normLength (congruenceTerm p u) ≤ card n * padicValNat p groupOrder := by
  let : ∀ i, Fact (level.levelPrime i).Prime := fun i ↦ ⟨h_prime i⟩
  have h_product := NumberFields.star_algebraMap_mul_algebraMap_eq_natCast (E := P.E s) h_norm
  have h_factors := NumberFields.mul_star_eq_prime_mul_coprime
    (a := star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) a))
    (by simpa only [star_star] using h_product) h_prime h_distinct
  refine normLength_congruenceTerm_le_of_rank_and_trace hrow.rank_mem hrow.t_le ht
    (fun d hd ↦ ?_) (hu.trace_conjGal_of_trace_conj hrow.trace_conj) h_span h_cyc hg
  rw [h_order]
  exact ellVal_levelPrime_pow_sub_one_le h_split h_factors p i hd

open GoodTwists.Selmer GoodTwists.Selmer.IsConjSelfDualWithInertiaBounds in
/-- A scalar inertia action of the representation transfers to an integral
lattice with a scalar whose square differs from one by a unit.
Formerly `IsConjSelfDualWithInertiaBounds.exists_mem_inertiaAbove_eq_smul_one_isUnit`
used the standard level. -/
lemma _root_.GoodTwists.Selmer.IsConjSelfDualWithInertiaBounds.exists_scalar_lattice_inertia_isUnit
    {E n : Type} [Field E] [CMType E] [EmbeddedNumberField E]
    {p : ℕ} [ThePrime p] [PadicIso p] [Fintype n] [DecidableEq n]
    {ramified : Set (FinPlace E)} {level : LiftLevel E} {groupOrder : ℕ}
    {ranks : LiftRankBounds} {weights : LiftWeightSchedule E} {t : ℕ}
    {J : (E →+* ℂ) → Multiset ℤ} {R : GalRep p E n}
    {O : CoeffRing p} {u : Gal(Ω/E) →* Matrix n n O}
    (hrow : IsConjSelfDualWithInertiaBounds ramified level groupOrder ranks weights t J R)
    (hu : IsLatticeIn R u) :
    ∃ γ ∈ inertiaAbove (ramified \ placesDividing E p), ∃ ζ : ↑O,
      u γ = ζ • 1 ∧ IsUnit (ζ ^ 2 - 1) := by
  obtain ⟨i⟩ : Nonempty n := card_pos_iff.1 hrow.rank_mem.1
  obtain ⟨γ, hγ, y, hRγ : (R γ).1 = y • 1, hy⟩ := hrow.exists_scalar_inertia
  have hy_unit : ‖y ^ 2 - 1‖ = 1 := by simpa using hy 0 2 ⟨one_le_two, le_add_self⟩
  have ⟨h_diag, h_scalar⟩ := hu.diagonal_eq_of_scalar hRγ i
  exact ⟨γ, hγ, u γ i i, h_scalar,
    (O.isUnit_iff_norm_eq_one _).2 (by simpa [h_diag] using hy_unit)⟩

open GoodTwists.Selmer GoodTwists.Selmer.IsConjSelfDualWithInertiaBounds in
/-- A main summand at a split level has crystalline Selmer data over all
sufficiently large coefficient rings. The bound combines the global
congruence term and the local terms from the two split primes.
Formerly `IsConjSelfDualWithInertiaBounds.eventually_exists_selmerDatum` supplied the standard level. -/
theorem _root_.GoodTwists.Selmer.IsConjSelfDualWithInertiaBounds.eventually_exists_selmerDatum_of_splitLevel
    {P : Parameters} {s p : ℕ} [ThePrime p] [PadicIso p] {n : Type} [Fintype n] [DecidableEq n]
    {level : LiftLevel (P.E s)} {groupOrder : ℕ} {ranks : LiftRankBounds}
    {weights : LiftWeightSchedule (P.E s)} {t : ℕ}
    {J : (P.E s →+* ℂ) → Multiset ℤ} {R : GalRep p (P.E s) n}
    (hrow : IsConjSelfDualWithInertiaBounds (placesAbovePrimes (P.E s) level.levelPrime)
      level groupOrder ranks weights t J R)
    -- The split level and its residue group order.
    {a : 𝓞 P.K}
    (h_norm : a * star a = ((level.levelPrime 0 * level.levelPrime 1 : ℕ) : 𝓞 P.K))
    (h_prime : ∀ i, Nat.Prime (level.levelPrime i)) (h_distinct : Function.Injective level.levelPrime)
    (h_split : ∀ i, level.levelPrime i ≡ 1 [MOD P.q₁ s * P.d])
    (h_order : groupOrder = residueLinearGroupOrder
      (FinPlace.ofAbovePrimeDividing (star (algebraMap (𝓞 P.K) (𝓞 (P.E s)) a)) level.levelPrime)
      (ranks.r * ranks.t)) (ht : 0 < ranks.t)
    -- Allowed ramification and the place of the distinguished tame generator.
    {bad : Finset (FinPlace (P.E s))}
    (h_bad : ↑(placesDividing (P.E s) p) ∪ placesAbovePrimes (P.E s) level.levelPrime ⊆ ↑bad)
    {w : FinPlace (P.E s)} (hw_chosen : w ∈ level.chosenPlaces)
    (hw : w ∈ placesAbovePrimes (P.E s) level.levelPrime \ placesDividing (P.E s) p) :
    ∀ᶠ O : CoeffRing p in .atTop,
      ∃ T : SelmerDatum p bad w.isPlaceOver_placeOver.tameGenerator O n,
        IsLatticeIn R T.ρ ∧
        ↑T.places = placesDividing (P.E s) p ∪ placesAbovePrimes (P.E s) level.levelPrime ∧
        T.localRelations = crysRelations T.ρ ∧
        O.normLength T.β ≤ (4 * Core.numInfPlaces (P.E s) + 3) * card n * padicValNat p groupOrder := by
  filter_upwards [hrow.eventually_span_eq_top_and_exists_eq_smul_one,
    eventually_exists_isLatticeIn hrow.continuous]
    with O h_span_scalar ⟨u, hu⟩
  obtain ⟨h_span_top : Submodule.span O (Set.range u) = ⊤, g, l, α,
    h_cyc : (cyclotomicChar Ω p g : ℤ_[p]) = level.levelPrime l ^ card n, hg : u g = α • 1⟩ :=
    h_span_scalar u hu
  let : Nonempty n := card_pos_iff.1 hrow.rank_mem.1
  obtain ⟨T, h_lattice, h_places, h_crys, hβ⟩ :=
    exists_crystalline_selmerDatum_of_scalar_inertia
      (globalBound := card n * padicValNat p groupOrder)
      (localBound := (4 * Core.numInfPlaces (P.E s) + 2) * card n * padicValNat p groupOrder)
      hu (hu.continuous hrow.continuous)
      h_bad
      (fun g hg ↦ hu.eq_one (hrow.eq_one_of_mem_inertiaAbove g (by simpa using hg)))
      (hrow.exists_scalar_lattice_inertia_isUnit hu) (hu.trace_conjGal_of_trace_conj hrow.trace_conj)
      h_span_top
      (fun v ↦ crysCocycles.fg (hrow.toIsConjSelfDualOfLevel.inClass_localLattice hrow hu
        v).isPotentiallyCrystalline)
      (hrow.sum_finrank_crysCocyclesAt_le_of_level hu)
      (by
        have h := hrow.normLength_congruenceTerm_le_of_splitLevel
          hu h_norm h_prime h_distinct h_split h_order ht h_span_top h_cyc hg
        simpa only [Nat.cast_mul] using h)
      (fun S hS ↦ by
        have h := hrow.normLength_placeTerms_add_firstPrimeTerms_le_of_splitLevel
          hu h_norm h_prime h_distinct h_split hS hw_chosen hw
        simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using h)
  refine ⟨T, h_lattice, h_places, h_crys, hβ.trans ?_⟩
  push_cast
  ring_nf
  exact le_rfl

end New.Selmer
