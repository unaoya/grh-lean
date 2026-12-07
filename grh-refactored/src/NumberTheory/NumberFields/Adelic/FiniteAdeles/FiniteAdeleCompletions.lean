module

public import NumberTheory.NumberFields.General.NumberTheory.FinitePlaces

/-!
# Local completions and the finite adele ring

For a number field, the completions at the finite places give the finite adele ring and
its integral subring. Embeddings induce maps on completions and finite adeles. For a CM field
there are also maps between the completions at conjugate places.

## Relation to the literature

Known; see J. W. S. Cassels, *Global Fields*, in Cassels–Fröhlich, *Algebraic Number Theory*
(1967), ch. II, §§14–16, and A. Weil, *Basic Number Theory*, ch. IV.
-/

open NumberFields

@[expose] public section

noncomputable section

section AdeleDefs

open NumberField Ideal IsDedekindDomain Filter Valued IsCMField RestrictedProduct Set
  IsLocalRing HeightOneSpectrum WithZeroTopology WithZero adicCompletion UniformSpace.Completion
open scoped Classical

namespace NumberFields

variable (E : Type*) [Field E]

variable [NumberField E]

/-- The ring of finite adeles of the number field E. -/
abbrev 𝔸f : Type _ := FiniteAdeleRing (𝓞 E) E

/-- The product of one copy of ℂ for each infinite place of E with the finite adeles of E. It is the
adele ring of E when E is totally complex. -/
abbrev 𝔸 : Type _ := (InfinitePlace E → ℂ) × 𝔸f E

variable {E} (w : FinPlace E)

/-- The diagonal embedding of E in its adeles, given at the infinite places by the embeddings chosen
in `NumberFields.PlaceEmbedding`. -/
@[simps! apply_fst apply_snd]
def toAdele [PlaceEmbedding E] : E →+* 𝔸 E := RingHom.prod (RingHom.pi Φ) (algebraMap E (𝔸f E))

-- An element of `E` is read as an adele and as a finite adele, by the diagonal embeddings.
instance [PlaceEmbedding E] : Coe E (𝔸 E) := ⟨toAdele⟩

instance : Coe E (𝔸f E) := ⟨algebraMap E (𝔸f E)⟩

/-- The completion E_w of E at the finite place w. -/
abbrev LocField : Type _ := w.adicCompletion E

/-- The ring of integers of the completion E_w of E at the finite place w. -/
abbrev LocInt : ValuationSubring (adicCompletion E w) := w.adicCompletionIntegers E

instance : CommSemiring (LocInt w) := CommRing.toCommSemiring

-- The local ring structure, for the semiring structure that comes from the commutative ring one.
instance : @IsLocalRing (LocInt w) CommRing.toCommSemiring.toSemiring := inferInstance

/-- The residue field of the completion E_w of E at the finite place w. -/
@[instance_reducible]
def ResField : Type _ := IsLocalRing.ResidueField (LocInt w)
  deriving Field, Algebra (𝓞 E)

/-- A chosen uniformiser of the completion of E at the finite place w. -/
def uniformizer : (adicCompletion E w)ˣ :=
  -- an element of valuation `exp (-1)`, which is not zero
  Units.mk0 (w.valuedAdicCompletion_surjective E (exp (-1))).choose (by grind [exp_pos])

/-- The chosen uniformiser at w has valuation exp (-1), the largest value less than 1. -/
@[simp] lemma v_uniformizer : v (uniformizer w).val = exp (-1) := by
  simpa [uniformizer] using (w.valuedAdicCompletion_surjective E (exp (-1))).choose_spec

/-- The ring homomorphism sending a finite adele to its component in E_w. -/
def evalAt : 𝔸f E →+* LocField w := evalRingHom (fun v ↦ LocField v) w

@[simp] lemma evalAt_apply (x : 𝔸f E) : evalAt w x = x w := rfl

/-- The ring of finite adeles is nontrivial, since it maps to the completion at a finite place. -/
instance _root_.UnitaryGroups.instNontrivial𝔸f_representations {E : Type*} [Field E] [NumberField E] : Nontrivial (𝔸f E) := by
  obtain ⟨w⟩ : Nonempty (FinPlace E) := (IsDedekindDomain.HeightOneSpectrum.equivMaximalSpectrum
    (RingOfIntegers.not_isField E)).nonempty
  exact (evalAt w).domain_nontrivial

/-- The map sending a in E_w to the finite adele with component a at w and 0 elsewhere, a ring
homomorphism that does not preserve 1. -/
def singleAdele : LocField w →ₙ+* 𝔸f E :=
  letI : ∀ v : FinPlace E, AddSubmonoidClass (ValuationSubring (LocField v)) (LocField v) :=
    fun _ ↦ { zero_mem := fun A ↦ A.zero_mem, add_mem := fun {A x y} ↦ A.add_mem x y }
  { toFun := RestrictedProduct.single LocInt w
    map_mul' x y := Subtype.ext (Pi.single_mul w x y)
    map_zero' := single_zero LocInt w
    map_add' := single_add LocInt w }

@[simp] lemma singleAdele_same (x : LocField w) : singleAdele w x w = x := dite_eq_left rfl

@[simp]
lemma singleAdele_of_ne {v w : FinPlace E} (hv : v ≠ w) (x : LocField w) : singleAdele w x v = 0 :=
  dite_eq_right hv

variable (E) in
/-- The subring Ô of finite adeles of E that are integral at every finite place. -/
def Ô : Subring (𝔸f E) := ⨅ w : FinPlace E, (LocInt w).toSubring.comap (evalAt w)

/-- A finite adele x is integral if and only if each of its components has valuation at most 1. -/
lemma mem_Ô {x : 𝔸f E} : x ∈ Ô E ↔ ∀ w : HeightOneSpectrum (𝓞 E), v (x w) ≤ 1 := Subring.mem_iInf

/-- Reduction modulo w: the ring homomorphism from the integral finite adeles to the residue
field at w. -/
def reduceAt : Ô E →+* ResField w :=
  (residue (LocInt w)).comp
    (((evalAt w).domRestrict (Ô E)).codRestrict (LocInt w) fun x ↦ mem_Ô.1 x.2 w)

instance : MeasurableSpace (LocField w) := borel _

instance : BorelSpace (LocField w) := ⟨rfl⟩

instance : MeasurableSpace (𝔸f E) := borel _

instance : BorelSpace (𝔸f E) := ⟨rfl⟩

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] (f : K →+* L)
  {w : FinPlace K} (x : 𝓞 K)

/-! ### Valuations on the completions -/

/-- The valuation v of the completion at w extends the w-adic valuation of K. -/
@[local simp]
lemma v_algebraMap_eq_valuation {w : FinPlace K} (x : K) :
    v (algebraMap K (LocField w) x) = w.valuation K x :=
  valued_coe ..

lemma mem_LocInt {w : FinPlace K} {x : adicCompletion K w} : x ∈ LocInt w ↔ v x ≤ 1 := .rfl

/-- On the ring of integers of K, the valuation of the completion at w is the w-adic valuation. -/
lemma v_algebraMap_eq_intValuation : v (algebraMap K (LocField w) x) = w.intValuation x := by
  simp [valuation_of_algebraMap]

lemma v_algebraMap_eq_one {w : FinPlace K} {x : 𝓞 K} (hx : x ∉ w.asIdeal) :
    v (algebraMap K (LocField w) x) = 1 :=
  (v_algebraMap_eq_intValuation x).trans (intValuation_eq_one_iff.2 hx)

@[local fun_prop] lemma continuous_v {w : FinPlace K} : Continuous (v : LocField w → ℤᵐ⁰) :=
  continuous_valuation_of_surjective (w.valuedAdicCompletion_surjective K)

/-! ### Functoriality in the number field -/

/-- For f: K → L and a finite place w of L, the finite place of K below w: the preimage under f
of the prime ideal w. -/
def FinPlace.comap (w : FinPlace L) : FinPlace K :=
  let := f.toAlgebra
  w.under (𝓞 K)

/-- For an extension L/K, the finite place of K below the finite place w of L. -/
abbrev FinPlace.below (K : Type*) [Field K] [Algebra K L] (w : FinPlace L) : FinPlace K :=
  comap (algebraMap K L) w

/-- Let `e` be a map with dense range in a space `X`. Two maps `f`, `g` from `X` to a Hausdorff
space that are continuous (hypotheses `hf_cont`, `hg_cont`) and agree at every point `e i`
(hypothesis `h_agree`) agree at every point `x`. This is the pointwise form of
`DenseRange.equalizer`; by default continuity is proved by `fun_prop`. -/
lemma _root_.DenseRange.eq {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {e : ι → X} (he : DenseRange e) {f g : X → Y} (h_agree : ∀ i : ι, f (e i) = g (e i))
    (hf_cont : Continuous f := by fun_prop) (hg_cont : Continuous g := by fun_prop) (x : X) :
    f x = g x :=
  he.induction_on x (isClosed_eq hf_cont hg_cont) h_agree

variable {u : FinPlace K} {w : FinPlace L}

/-- For a finite place w of L above the finite place u of K, the continuous extension of
`f : K → L` to a homomorphism of the completions at u and at w. -/
def locMap (h : w.comap f = u) : adicCompletion K u →+* adicCompletion L w :=
  let := f.toAlgebra
  have : w.1.LiesOver u.1 := .mk (congrArg HeightOneSpectrum.asIdeal h).symm
  -- `f` is uniformly continuous for the valuations at `u` and `w`, so it extends to the completions
  (equiv L w).symm.toRingHom.comp
    ((mapRingHom _ (uniformContinuous_algebraMap_liesOver K L u w).continuous).comp
      (equiv K u).toRingHom)

@[fun_prop] lemma continuous_locMap {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u) :
    Continuous (locMap f hw) :=
  continuous_induced_rng.mpr (continuous_map.comp (by fun_prop))

/-- For a finite place `w` of `L` above the place `u` of `K`, the map of completions `locMap f hw`
extends the field homomorphism `f : K →+* L`. -/
@[simp] lemma locMap_algebraMap {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u) (x : K) :
    locMap f hw (algebraMap K (adicCompletion K u) x) =
      algebraMap L (adicCompletion L w) (f x) := by
  let : Algebra K L := f.toAlgebra
  have : w.asIdeal.LiesOver u.asIdeal := .mk (congrArg HeightOneSpectrum.asIdeal hw).symm
  let φ : WithVal (u.valuation K) →+* WithVal (w.valuation L) := algebraMap _ _
  have hφ : Continuous φ := (uniformContinuous_algebraMap_liesOver K L u w).continuous
  let x' : WithVal (u.valuation K) := algebraMap K _ x
  -- Through `equiv`, the map `locMap f hw` is the extension of `φ` to the uniform completions.
  change (equiv L w).symm (mapRingHom φ hφ x') = (equiv L w).symm (φ x')
  rw [mapRingHom_coe]

attribute [irreducible] locMap

/-- Let `f : K →+* L` be an embedding of number fields and `w` a finite place of `L` above the place
`u` of `K`. Along the induced map `locMap f hw` of completions, the valuation `v` is raised to some
nonzero power `e`. -/
lemma exists_v_locMap_eq_pow {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u) :
    ∃ e : ℕ, e ≠ 0 ∧ ∀ x : adicCompletion K u, v (locMap f hw x) = v x ^ e := by
  let : Algebra K L := f.toAlgebra
  have : w.asIdeal.LiesOver u.asIdeal := .mk (congrArg HeightOneSpectrum.asIdeal hw).symm
  -- Take for `e` the ramification index of `w` over `u`. Both sides are continuous in `x`, so it
  -- suffices to treat elements of `K`, which is dense in its completion.
  refine ⟨w.asIdeal.ramificationIdx (𝓞 K), (w.asIdeal.ramificationIdx_pos (𝓞 K)).ne',
    (denseRange_algebraMap K u).eq fun x : K ↦ ?_⟩
  rw [locMap_algebraMap, v_algebraMap_eq_valuation, v_algebraMap_eq_valuation]
  exact (valuation_liesOver L u w x).symm

/-- The map of completions induced by a field homomorphism preserves and reflects integrality. -/
@[simp] lemma v_locMap_le_one_iff {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u)
    {x : adicCompletion K u} : v (locMap f hw x) ≤ 1 ↔ v x ≤ 1 := by
  obtain ⟨e, he, h_pow⟩ := exists_v_locMap_eq_pow f hw
  rw [h_pow x, pow_le_one_iff he]

/-- The pullback of the valuation at w along the map of completions is equivalent to the valuation
at the place u below w. -/
lemma isEquiv_comap_locMap {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u) :
    (v.comap (locMap f hw)).IsEquiv v :=
  Valuation.isEquiv_of_val_le_one (by simp)

/-- If some value `log v (locMap f hw z)` is `±1`, then the map of completions `locMap f hw` induced
by f: K → L at a place w above u preserves the valuation. -/
lemma v_locMap_eq_of_isUnit_log {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u)
    (h_unit : ∃ z : adicCompletion K u, IsUnit (v (locMap f hw z)).log) (x : adicCompletion K u) :
    v (locMap f hw x) = v x := by
  -- the valuation is raised to a power `e` that divides a unit of `ℤ`, so `e = 1`
  obtain ⟨e, -, h_pow⟩ := exists_v_locMap_eq_pow f hw
  obtain ⟨z, hz⟩ := h_unit
  have h_mul : IsUnit (e * (v z).log) := by simpa [h_pow] using hz
  obtain rfl : e = 1 := by simpa [Int.ofNat_isUnit] using isUnit_of_mul_isUnit_left h_mul
  rw [h_pow, pow_one]

/-- For a surjective field homomorphism f, the map of completions preserves the valuation. -/
lemma v_locMap_eq_of_surjective {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u)
    (hf : Function.Surjective f) : ∀ x : adicCompletion K u, v (locMap f hw x) = v x := by
  -- as `f` is onto, `v ∘ locMap f hw` takes the value `exp 1`, whose logarithm is a unit of `ℤ`
  obtain ⟨a, ha⟩ : ∃ a : K, w.valuation L (f a) = exp 1 := (w.valuation_surjective L).comp hf _
  exact v_locMap_eq_of_isUnit_log f hw ⟨algebraMap K (adicCompletion K u) a, by simp [ha]⟩

omit [NumberField K] in
/-- The map taking a place of L to the place of K below it along f: K → L tends to the cofinite
filter along the cofinite filter, as its fibres are finite. -/
lemma tendsto_place_comap_cofinite : Tendsto (FinPlace.comap f) cofinite cofinite := by
  -- the places above `u` divide the nonzero ideal generated by `u`, so they are finitely many
  let : Algebra K L := f.toAlgebra
  refine .cofinite_of_finite_preimage_singleton fun u ↦
    (finite_factors (map_ne_bot_of_ne_bot (S := 𝓞 L) u.ne_bot)).subset ?_
  rintro w rfl
  change w.asIdeal ∣ (w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L))).map (algebraMap (𝓞 K) (𝓞 L))
  exact dvd_iff_le.2 map_comap_le

/-- For an embedding f: K → L of number fields, the induced ring homomorphism from the finite
adeles of K to those of L; it gives base change and the Galois action. -/
def adeleMap : 𝔸f K →+* 𝔸f L :=
  mapAlongRingHom LocField LocField (FinPlace.comap f) (tendsto_place_comap_cofinite f)
    (fun _ ↦ locMap f rfl) (by simp [MapsTo, mem_LocInt])

variable (K L) in
/-- For an extension of number fields L over K, the inclusion of the finite adeles of K in those
of L. -/
abbrev finAdeleIncl [Algebra K L] : 𝔸f K →+* 𝔸f L := adeleMap (algebraMap K L)

/-- The component at w of the image of a finite adele x is the image of the component of x at the
place u below w. -/
lemma adeleMap_apply {u : FinPlace K} {w : FinPlace L} (hw : w.comap f = u) (x : 𝔸f K) :
    adeleMap f x w = locMap f hw (x u) := by
  subst hw
  rfl

@[fun_prop] lemma continuous_adeleMap : Continuous (adeleMap f) :=
  mapAlong_continuous LocField LocField (FinPlace.comap f) (tendsto_place_comap_cofinite f) _
    (by simp [MapsTo, mem_LocInt]) fun _ ↦ continuous_locMap f rfl

/-- The homomorphism of finite adeles induced by f extends f. -/
@[simp] lemma adeleMap_algebraMap (x : K) : adeleMap f x = f x := by
  ext1 w
  exact (adeleMap_apply f rfl _).trans (locMap_algebraMap f rfl x)

/-! ### CM fields: complex conjugation and roots of unity -/

variable [IsCMField E]

/-- An embedding f : K → L of CM fields commutes with complex conjugation. -/
lemma map_star_CM [IsCMField K] [IsCMField L] (x : K) : f (star x) = star (f x) := by
  -- apply a complex embedding `φ` of `L`; `map_star_complex` holds for `φ ∘ f` and for `φ`
  let φ : L →+* ℂ := Φ Classical.ofNonempty
  exact φ.injective ((map_star_complex (φ.comp f) x).trans (map_star_complex φ (f x)).symm)

variable {u w : FinPlace E} (h : star u = w)

/-- For finite places u, w with ū = w, the homomorphism E_u → E_w of completions induced by
complex conjugation. -/
def conjLoc : adicCompletion E u →+* adicCompletion E w :=
  locMap (starRingEnd E) (star_eq_iff_star_eq.mp h)

@[simp] lemma v_conjLoc {u w : FinPlace E} (h : star u = w) (x : adicCompletion E u) :
    v (conjLoc h x) = v x :=
  v_locMap_eq_of_surjective _ _ starRingAut.surjective x

/-- The valuation of x̄ at the conjugate place w̄ equals the valuation of x at w. -/
@[simp] lemma valuation_star (w : FinPlace E) (x : E) :
    (star w).valuation E (star x) = w.valuation E x := by
  have h_map : conjLoc (rfl : star w = star w) (algebraMap E (LocField w) x) =
      algebraMap E (LocField (star w)) (star x) := locMap_algebraMap (starRingEnd E) _ x
  rw [← v_algebraMap_eq_valuation (star x), ← h_map, v_conjLoc, v_algebraMap_eq_valuation]

end NumberFields

end AdeleDefs

namespace NumberFields

open Nat Function NumberField

variable {E E' : Type*} [Field E] [NumberField E] [Field E'] [NumberField E']
  [IsCMField E'] [Algebra E E']

omit [IsCMField E'] in
/-- In a Galois extension `E'/E` of prime degree `q = Module.finrank E E'`, the powers `σ ^ i`,
`0 ≤ i < q`, of any `σ ≠ 1` are the elements of the Galois group, each once. -/
lemma bijective_pow_of_ne_one_of_prime_finrank [IsGalois E E']
    [h : Fact (Module.finrank E E').Prime] {σ : Gal(E'/E)} (hσ : σ ≠ 1) :
    Bijective fun i : Fin (Module.finrank E E') ↦ σ ^ (i : ℕ) := by
  -- The Galois group has prime order `q`, so `σ ≠ 1` has order `q`: the `q` powers `σ ^ i` with
  -- `i < q` are distinct, and there are as many of them as elements of the group.
  have h_card : Nat.card Gal(E'/E) = Module.finrank E E' := IsGalois.card_aut_eq_finrank E E'
  have h_order : orderOf σ = Module.finrank E E' :=
    orderOf_eq_prime (by rw [← h_card, pow_card_eq_one']) hσ
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨fun i j h_pow_eq ↦ ?_, ?_⟩
  · exact Fin.ext (pow_injOn_Iio_orderOf (by simp [h_order]) (by simp [h_order]) h_pow_eq)
  · rw [h_card, Nat.card_fin]

end NumberFields

namespace NumberFields

open NumberField

universe u_5

variable {E : Type u_5} [Field E] [NumberField E] [IsCMField E] {w : FinPlace E}

/-- The conjugate of a split place is split. -/
lemma FinPlace.IsSplit.star (hw : w.IsSplit) : (Star.star w).IsSplit := star_injective.ne hw

end NumberFields

namespace NumberFields

open NumberField

variable {E : Type*} {F : Type*} [NormedField F]

/-- The embedding `x ↦ ι (Φ v (conj x))` of `E` into `F`, for `ι : ℂ →+* F` and an infinite
place `v` with chosen complex embedding `Φ v`. -/
abbrev weightEmbedding {E : Type*} [Field E] [CMType E]
    (ι : ℂ →+* F) (v : InfinitePlace E) : E →+* F :=
  (ι.comp (Φ v)).comp (starRingEnd E)

end NumberFields

namespace NumberFields.Cohomology

open NumberField InfinitePlace Complex ComplexOrder Finset IsCMField IsTotallyReal Units Algebra
  FinPlace Function

variable {L : Type} [Field L] [CMType L]

/-- Restricted to `L⁺`, the embeddings of the CM type are all the complex embeddings of `L⁺`,
each once. -/
lemma bijective_cmType_restrict :
    Bijective fun w : InfinitePlace L ↦ (Φ w).comp (maximalRealSubfield L).subtype := by
  -- Followed by `mk`, this is the bijection from the infinite places of `L` to those of `L⁺`; and
  -- `mk` is injective on the embeddings of `L⁺`, which are all real.
  have h_inj : Injective fun φ : maximalRealSubfield L →+* ℂ ↦ mk φ :=
    LeftInverse.injective fun φ ↦ embedding_mk_eq_of_isReal (complexEmbedding_isReal φ)
  have h_comp : (fun φ : maximalRealSubfield L →+* ℂ ↦ mk φ) ∘
      (fun w : InfinitePlace L ↦ (Φ w).comp (maximalRealSubfield L).subtype) =
        ⇑(equivInfinitePlace L) := by
    funext w
    rw [Function.comp_apply, ← comap_mk, mk_Φ]
    rfl
  refine .of_comp_left ?_ h_inj
  rw [h_comp]
  exact (equivInfinitePlace L).bijective

end NumberFields.Cohomology

end
