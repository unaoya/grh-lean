module

public import GaloisRepresentations.PadicHodge.BlochKato
public import KeyTheorems.GoodTwists.LiftRepresentations.SelmerHypotheses
public import KeyTheorems.GoodTwists.Selmer.AuxiliaryTwists
public import KeyTheorems.GoodTwists.Selmer.GeneralTheorem

/-!
# Twists of local relations and Selmer groups with divisible coefficients

Twisting a lattice transports its local relations. A length bound for the twisted
Selmer datum therefore bounds the corresponding crystalline Selmer group.

## Relation to the literature

Source: new. Twists of local relations and the bound for Selmer groups with divisible coefficients,
shown for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section


open Rows

open GoodTwists

namespace GoodTwists.Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer

open Filter Real
open scoped NNReal ENNReal

open Matrix Module Finsupp Finset CoeffRing Subalgebra RingHom

section General

variable {p : ℕ} [ThePrime p] {E n : Type} [Field E] [CMFieldWithRoot5040 E] [Fintype n]
  {O : CoeffRing p}

/-- Let `u` be a Galois representation over a coefficient ring `O ≤ O'`, and let `ψ` be an
`O'`-valued character that is trivial on the chosen decomposition groups above `p`. A linear
relation that holds on the crystalline cocycles of `u` at a place above `p`, with its coefficients
mapped to `O'`, is such a relation for the twist by `ψ` of the extension of `u` to `O'`. -/
lemma mapRel_crysRelations_subset [DecidableEq n] {O' : CoeffRing p} (hO : O ≤ O')
    (u : Gal(Ω/E) →* Matrix n n O) {ψ : Gal(Ω/E) →* O'}
    (hψ : ∀ v ∈ placesDividing E p, ∀ g ∈ decompGroup Gal(Ω/E) (placeOver v), ψ g = 1) :
    mapRel (inclusion hO).toRingHom '' crysRelations u ⊆
      crysRelations
        (twistRep (.id O') ψ ((inclusion hO).toRingHom.mapMatrix.toMonoidHom.comp u)) := by
  let : Algebra O O' := (inclusion hO).toRingHom.toAlgebra
  -- `O'` is finite and torsion-free over `O`, hence projective.
  have h_torsionFree : IsTorsionFree O O' := (inclusion.faithfulSMul hO).to_isTorsionFree
  have h_finite : Module.Finite O O' := Finite.right ℤ_[p] O O'
  -- Let `f` be a relation on `crysCocyclesAt v u`, `v` above `p`; we show that `mapRel _ f` holds
  -- on each crystalline cocycle `z` of the twist at `v`.
  rintro _ ⟨f', hf', rfl⟩
  obtain ⟨v, f, hf, rfl⟩ := Set.mem_iUnion.1 hf'
  refine Set.mem_iUnion.2 ⟨v, mapRel (inclusion hO).toRingHom f, fun z hz ↦ ?_,
    mapDomain_mapRange _ _ _ _ (map_add _)⟩
  -- As `O'` is projective over `O`, it suffices to test the relation with each `O`-linear form.
  suffices h_dual : ∀ (i : n) (l : Dual O O'),
      l (relEval O' (mapRel (inclusion hO).toRingHom f) z i) = 0 from
    funext fun i ↦ (forall_dual_apply_eq_zero_iff O _).1 (h_dual i)
  intro i l
  have h_mulVec (A : Matrix n n O) (x : n → ↑O') (j : n) :
      l ((A.map (inclusion hO) *ᵥ x) j) = (A *ᵥ (l ∘ x)) j := by
    have h_linear (a : ↑O) (y : ↑O') : l (inclusion hO a * y) = a * l y := l.map_smul a y
    simp only [mulVec, dotProduct, Matrix.map_apply, map_sum, h_linear, Function.comp_apply]
  let lz : decompGroup Gal(Ω/E) (placeOver v.1) → n → ↑O :=
    (l.restrictScalars ℤ_[p]).compLeft n ∘ z
  -- `ψ` is trivial on the decomposition group, so `l` is equivariant there and `l ∘ z` is a
  -- crystalline cocycle of `u`.
  have h_mem : lz ∈ crysCocyclesAt v u := by
    refine Period.crysCocycles.comp_mem hz _ fun g x ↦ funext fun j ↦ ?_
    have hψg : ψ g = 1 := hψ v v.2 g g.2
    have h_comp : (l.restrictScalars ℤ_[p]).compLeft n x = l ∘ x := rfl
    simpa [twistRep, hψg, h_comp] using h_mulVec (u g) x j
  calc
    l (relEval O' (mapRel (inclusion hO).toRingHom f) z i) = relEval O f lz i := by
      rw [relEval_apply, relEval_apply, mapRel, sum_mapRange_index (by simp), sum, sum,
        Finset.sum_apply, Finset.sum_apply, map_sum]
      exact sum_congr rfl fun g _ ↦ h_mulVec (f g) (z g) i
    _ = 0 := congrFun (hf lz h_mem) i

/-- Let `S₀` be a finite set of places of `E` containing those above `p`, and let `Q` be auxiliary
for `S₀`: its places have prime norm, and `Q`, its conjugate `Q̄` and `S₀` are pairwise disjoint.
Let `ψ` satisfy `IsSmallTwist T Y ε Q ψ g`, the list of conclusions of `exists_anticyclotomic_twist`
for Galois lattices with local conditions `T i` and families `Y k` of group ring elements, both
attached to `S₀` and `g₀ ∈ Gal(Ω/E)`. Only two clauses are used, which involve neither `T` nor `Y`:
`ψ` comes by `x ↦ x / x̄` from an idele class character of modulus `Q` trivial above `p`, and the
valuations of `ψ γ_w - 1` for tame inertia generators `γ_w`, `w ∈ Q ∪ Q̄`, have sum at most `ε`.
Then `IsAuxTwist S₀ Q ψ ε` holds: `Q` is auxiliary for `S₀` and prime to `p`, `ψ` has the form
above, and the sum of these valuations over `w ∈ Q` is at most `ε`. -/
lemma IsSmallTwist.isAuxTwist {S₀ Q : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {ι κ : Type}
    {r : ι → Type} [∀ i : ι, Fintype (r i)] [∀ i : ι, DecidableEq (r i)]
    {T : ∀ i : ι, SelmerDatum p S₀ g₀ O (r i)} {Y : κ → StickelbergerSystem p S₀ g₀} {ε : ℝ≥0}
    {ψ : Gal(Ω/E) →* PadicAlgCl p} {g : Q → Gal(Ω/E)}
    (hψ : IsSmallTwist T Y ε Q ψ g) (hS₀ : placesDividing E p ⊆ S₀)
    (hQ : IsAuxiliary S₀ Q) :
    IsAuxTwist S₀ Q ψ ε := by
  classical
  let γ (w : FinPlace E) : Gal(Ω/E) := w.isPlaceOver_placeOver.tameGenerator
  refine ⟨hQ, hψ.isFromU1, fun v ↦ γ v, fun v ↦ ?_, ?_⟩
  · have hvℓ : v.1 ∉ placesDividing E p := fun hv ↦ by
      obtain ⟨hvS, -⟩ := hQ v v.2
      exact hvS (hS₀ hv)
    exact ⟨hvℓ, map_one _, placeOver v.1, v.1.isPlaceOver_placeOver, rfl⟩
  · calc
      ∑ v : Q, ellVal (ψ (γ v) - 1) = ∑ w ∈ Q, ellVal (ψ (γ w) - 1) :=
        Q.sum_coe_sort fun w ↦ ellVal (ψ (γ w) - 1)
      _ ≤ ∑ w ∈ Q ∪ Q.image star, ellVal (ψ (γ w) - 1) := sum_le_sum_of_subset subset_union_left
      _ ≤ ε := hψ.sum_ellVal_tameGenerator_sub_one_le (fun w ↦ placeOver w)
        FinPlace.isPlaceOver_placeOver

end General

/-- Let `T` be a Selmer datum over `O₀`: a Galois lattice `T.ρ` unramified outside the finite set
`T.places ⊆ S₀`, with modules of local cocycles at the places above `p` and an inertial element
`T.γ` that acts by a scalar. Let `O` be a discrete valuation ring, `e : O₀ → O` a ring map, `ρ` the
twist by the `O`-valued character `ψ` of `T.ρ` extended along `e`, and `S = T.places ∪ Q ∪ Q̄`. The
group `Sel_Q(T ψ)`, of length `T.divisibleLength Q e ψ`, consists of the cocycles for `ρ` unramified
outside `S` that obey the images under `e` of the relations `T.classRelations`. If the set of linear
relations `L` contains these images, then the module of cocycles for `ρ` unramified outside `S` that
obey `L` is at most as long as `Sel_Q(T ψ)`, both with coefficients in `Frac(O) / O`. -/
lemma divisibleSelmerLength_le_divisibleLength {p : ℕ} [ThePrime p] {E O n : Type} [Field E]
    [CMFieldWithRoot5040 E] [CommRing O]
      [IsDomain O] [IsDiscreteValuationRing O] [Fintype n] [DecidableEq n]
    {ρ : Gal(Ω/E) → Matrix n n O} {S : Set (FinPlace E)} {L : Set (Gal(Ω/E) →₀ Matrix n n O)}
    {O₀ : Type} [CommRing O₀] [IsDomain O₀] [IsDiscreteValuationRing O₀] [PadicIntegerRing O₀ p]
    {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} (T : SelmerDatum p S₀ g₀ O₀ n)
    {Q : Finset (FinPlace E)} {e : O₀ →+* O} {ψ : Gal(Ω/E) →* O}
    (hρ : ρ = twistRep e ψ T.ρ) (hS : S = unionWithConj T.places Q)
    (hL : mapRel e '' T.classRelations ⊆ L) :
    divisibleSelmerLength ρ S L ≤ T.divisibleLength Q e ψ := by
  subst hρ hS
  -- Both modules have the same set of places, so there is no ramification condition to check.
  exact length_mono fun z hz ↦ mem_selmerModule_of_eq_zero_on_inertiaAbove hz hL (by simp)

/-- Let `T` be a Selmer datum for `S₀`: a Galois lattice unramified outside `S₀` with local
conditions above `p` and an element `T.γ`, inertial at a place of `S₀`, that acts by a scalar. Let
`Q` be auxiliary for `S₀`, so that neither `Q` nor `Q̄` meets `S₀`. A character `ψ` that comes by
`x ↦ x / x̄` from an idele class character of modulus `Q` trivial above `p` is trivial at `T.γ`. -/
lemma SelmerDatum.apply_γ_eq_one {p : ℕ} [ThePrime p] {E O n : Type} [Field E]
    [CMFieldWithRoot5040 E] [CommRing O]
      [IsDomain O] [IsDiscreteValuationRing O] [PadicIntegerRing O p] [Fintype n] [DecidableEq n]
    {S₀ Q : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} (T : SelmerDatum p S₀ g₀ O n)
    {ψ : Gal(Ω/E) →* PadicAlgCl p} (hQ : IsAuxiliary S₀ Q)
    (hψ : IsFromU1 (placesDividing E p) Q ψ) : ψ T.γ = 1 := by
  obtain ⟨v, ⟨hvS, -⟩, hγ⟩ := T.γ_mem_inertiaAbove
  have hv : v ∈ S₀ := T.subset hvS
  have hvQ : v ∉ Q := fun hQv ↦ by
    obtain ⟨hv_notMem, -⟩ := hQ v hQv
    exact hv_notMem hv
  have hv'Q : star v ∉ Q := fun hQv' ↦ by
    obtain ⟨-, -, -, hv_notMem⟩ := hQ (star v) hQv'
    exact hv_notMem (by rwa [star_star])
  exact hψ.eq_one_of_mem_inertiaAbove T.γ ⟨v, by simp [Set.conjClosure, hvQ, hv'Q], hγ⟩

/-- Changing coefficients transports the crystalline relations when the twist is trivial at the
places above `p`. The relation imposing vanishing at `T.γ` maps to the same relation. -/
lemma SelmerDatum.mapRel_classRelations_subset_twist {p : ℕ} [ThePrime p]
    {E : Type} [Field E] [CMFieldWithRoot5040 E] {S₀ : Finset (FinPlace E)}
    {g₀ : Gal(Ω/E)} {n : Type} [Fintype n] [DecidableEq n]
    {O O' : CoeffRing p} (T : SelmerDatum p S₀ g₀ O n) (hO : O ≤ O')
    (hT_crys : T.localRelations ⊆ crysRelations T.ρ) {ψ' : Gal(Ω/E) →* O'}
    (hψ' : ∀ w ∈ placesDividing E p, ∀ g ∈ decompGroup Gal(Ω/E) (placeOver w), ψ' g = 1) :
    mapRel (inclusion hO).toRingHom '' T.classRelations ⊆
      crysRelations (twistRep (.id O') ψ' ((inclusion hO).toRingHom.mapMatrix.toMonoidHom.comp T.ρ)) ∪
        {Finsupp.single T.γ 1} := by
  rintro _ ⟨f, hf | rfl, rfl⟩
  · exact .inl (mapRel_crysRelations_subset hO T.ρ hψ' ⟨f, hT_crys hf, rfl⟩)
  · simp [mapRel_single]

/-- Extending the Selmer lattice along a coefficient inclusion preserves its scalar at `T.γ`
after twisting by a character that is trivial at `T.γ`. -/
lemma SelmerDatum.isTwistedLattice_of_inclusion {p : ℕ} [ThePrime p]
    {E : Type} [Field E] [CMFieldWithRoot5040 E] {S₀ : Finset (FinPlace E)}
    {g₀ : Gal(Ω/E)} {n : Type} [Fintype n] [DecidableEq n]
    {O O' : CoeffRing p} (T : SelmerDatum p S₀ g₀ O n) (hO : O ≤ O')
    {R : GalRep p E n} (h_lattice : IsLatticeIn R T.ρ)
    {ψ : Gal(Ω/E) →* PadicAlgCl p} {ψ' : Gal(Ω/E) →* O'}
    (hψ' : ∀ g, (ψ' g : PadicAlgCl p) = ψ g) (hψ'γ : ψ' T.γ = 1) :
    IsTwistedLattice ψ R T.γ (O.toIntQpBar T.ζ)
      ((inclusion hO).toRingHom.mapMatrix.toMonoidHom.comp T.ρ) ψ' (inclusion hO T.ζ) := by
  let e : O →+* O' := (inclusion hO).toRingHom
  let u : Gal(Ω/E) →* Matrix n n O' := e.mapMatrix.toMonoidHom.comp T.ρ
  have hργ : T.ρ T.γ = T.ζ • 1 := T.ρ_eq_smul_one true
  have huγ : u T.γ = e T.ζ • 1 := calc
    u T.γ = (T.ρ T.γ).map e := rfl
    _ = e T.ζ • 1 := by
      rw [hργ, map_smul' e T.ζ 1 (map_mul e), Matrix.map_one e (map_zero e) (map_one e)]
  have h_scalar : twistRep (.id O') ψ' u T.γ = e T.ζ • 1 := by
    simp [twistRep, huγ, hψ'γ]
  have h_unit : IsUnit (e T.ζ - 1) := by simpa using T.isUnit_ζ_sub_one.map e
  obtain ⟨v, ⟨-, hvℓ⟩, hγ⟩ := T.γ_mem_inertiaAbove
  exact
    { scalar_eq := rfl
      isLatticeIn := h_lattice
      twist_eq := hψ'
      apply_eq_smul := h_scalar
      isUnit_sub_one := h_unit
      mem_inertiaAbove := ⟨v, hvℓ, hγ⟩ }

/-- Let `R` be an `p`-adic representation of the Galois group of `E`, and `T` a Selmer datum over
`O` whose representation `T.ρ` is conjugate to `R` over `ℚ̄_p`, whose places are those above `p`
and `ramifiedPlaces` and whose local conditions are
the crystalline ones; the inertial element `T.γ` acts by the scalar `T.ζ`. Let the places of `Q`
have prime norm, with `Q`, `Q̄` and the bad places pairwise disjoint, and let `ψ` come by
`x ↦ x / x̄` from an idele class character of modulus `Q` trivial above `p`. Suppose that for all
large coefficient rings `O' ⊇ O` the character `ψ` has values in `O'` and `Sel_Q(T ψ)` has length at
most `b`, where `O' / p` has length `1`. Then for all large `O'` there is a lattice in `ψ R` on
which `T.γ` acts by `T.ζ` and whose crystalline Selmer group for `Q` and `T.γ` has length at most
`b`. -/
lemma SelmerDatum.TwistedLengthLe.hasDivisibleSelmerLengthLe {p : ℕ} [ThePrime p]
    {E : Type} [Field E] [CMFieldWithRoot5040 E] {badPlaces : Finset (FinPlace E)}
    {ramifiedPlaces : Set (FinPlace E)} {n : Type} [Fintype n] [DecidableEq n]
    {O : CoeffRing p} {g₀ : Gal(Ω/E)} {T : SelmerDatum p badPlaces g₀ O n}
    {Q : Finset (FinPlace E)} {ψ : Gal(Ω/E) →* PadicAlgCl p} {b : ℝ≥0∞}
    (hT_length : T.TwistedLengthLe Q ψ b) {R : GalRep p E n} (h_lattice : IsLatticeIn R T.ρ)
    (hT_places : (T.places : Set (FinPlace E)) = placesDividing E p ∪ ramifiedPlaces)
    (hT_crys : T.localRelations = crysRelations T.ρ) (hQ : IsAuxiliary badPlaces Q)
    (hψ : IsFromU1 (placesDividing E p) Q ψ) :
    HasDivisibleSelmerLengthLe ramifiedPlaces ψ R Q T.γ (O.toIntQpBar T.ζ) b := by
  refine Eventually.mono ((T.twistedLengthLe_iff_codRestrict Q ψ b).1 hT_length)
    fun O' ⟨hO, hψ_mem, h_le⟩ ↦ ?_
  let ψ' : Gal(Ω/E) →* O'.val := ψ.codRestrict O'.val hψ_mem
  have hψ' (g : Gal(Ω/E)) : (ψ' g : PadicAlgCl p) = ψ g := rfl
  let e : O →+* O' := (inclusion hO).toRingHom
  have hψ'γ : ψ' T.γ = 1 := Subtype.ext ((hψ' T.γ).trans (T.apply_γ_eq_one hQ hψ))
  have hψ'ℓ : ∀ w ∈ placesDividing E p, ∀ g ∈ decompGroup Gal(Ω/E) (placeOver w), ψ' g = 1 :=
    fun w hw g hg ↦
      Subtype.ext ((hψ' g).trans (hψ.eq_one_of_mem_decompGroup hw w.isPlaceOver_placeOver hg))
  have h_places : placesDividing E p ∪ ramifiedPlaces ∪ Set.conjClosure Q =
      (unionWithConj T.places Q : Set (FinPlace E)) := by
    simp [unionWithConj, hT_places, Set.conjClosure]
  let u : Gal(Ω/E) →* Matrix n n O' := e.mapMatrix.toMonoidHom.comp T.ρ
  have h_rel : mapRel e '' T.classRelations ⊆
      crysRelations (twistRep (.id O') ψ' u) ∪ {Finsupp.single T.γ 1} :=
    T.mapRel_classRelations_subset_twist hO hT_crys.subset hψ'ℓ
  have h_twisted : IsTwistedLattice ψ R T.γ (O.toIntQpBar T.ζ) u ψ' (e T.ζ) :=
    T.isTwistedLattice_of_inclusion hO h_lattice hψ' hψ'γ
  have h_length :
      crystallineSelmerLength ramifiedPlaces (twistRep (.id O') ψ' u) Q T.γ ≤ T.divisibleLength Q e ψ' :=
    divisibleSelmerLength_le_divisibleLength T rfl h_places h_rel
  exact ⟨u, ψ', e T.ζ, h_twisted, (normLength_mono h_length).trans h_le⟩

end GoodTwists.Selmer
