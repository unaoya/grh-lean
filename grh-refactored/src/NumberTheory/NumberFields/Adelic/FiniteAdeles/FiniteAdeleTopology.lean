module

public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleCompletions
public import NumberTheory.NumberFields.General.Algebra.AdicCompletion
public import Foundations.LinearAlgebra.General.LinearAlgebra.HermitianMatrices

/-!
# Topology and approximation in the finite adeles

The local rings of integers and the integral finite adeles are compact and open.
Algebraic integers are dense in the integral adeles, and the field is dense in its finite adeles.

## Relation to the literature

Known; see J. W. S. Cassels, *Global Fields*, in Cassels–Fröhlich, *Algebraic Number Theory*
(1967), ch. II, §§14–16, and A. Weil, *Basic Number Theory*, ch. IV.
-/

open MatrixAlgebra

@[expose] public section

noncomputable section

/-!
## Topology of local fields and finite adeles

* Local fields: the residue field has order `w.q` (`NumberFields.card_ResField`), so `NumberFields.LocField w` is
  proper and its ring of integers `NumberFields.LocInt w` is compact.
* `NumberFields.mem_nhds_zero_finAdele_iff`: the sets `N * Ô E`, for `N ≠ 0` natural, are a basis of
  neighbourhoods of `0`.
-/

namespace NumberFields

open NumberField IsDedekindDomain HeightOneSpectrum WithZero WithZeroTopology IsTopologicalAddGroup
  Valued integer RestrictedProduct Nat Set Fact IsRightUniformAddGroup IsIntegralClosure IsLocalRing

variable {E : Type*} [Field E] [NumberField E] (w : FinPlace E)

/-! ### The completions at finite places -/

/-- An algebraic integer x maps to 0 in the residue field at w exactly when x lies in w. -/
@[simp] lemma algebraMap_ResField_eq_zero {w : FinPlace E} {x : 𝓞 E} :
    algebraMap (𝓞 E) (ResField w) x = 0 ↔ x ∈ w.asIdeal :=
  residue_eq_iff_valuation_sub_lt_one.trans (by simp [valuation_lt_one_iff_mem])

lemma isOpen_v_lt (γ : WithZero (Multiplicative ℤ)) : IsOpen {x : LocField w | v x < γ} :=
  isOpen_lt continuous_v (by fun_prop)

/-- Every element `x` of `LocInt w`, the ring of integers of the completion of `E` at `w`, is
approximated by algebraic integers `a` of `E` to any order: `a - x` has valuation `v` less than
`exp n`, the image of the integer `n` in the value group. -/
lemma exists_int_approx (x : LocInt w) (n : ℤ) :
    ∃ a : 𝓞 E, v (algebraMap E (adicCompletion E w) a - x.val) < exp n := by
  -- First approximate `x` by some `y ∈ E` that is integral at `w` (density of `E` in its
  -- completion), then approximate `y` at `w` by a global integer.
  have h_open : IsOpen {z : LocField w | v (z - x) < exp n ∧ z ∈ LocInt w} :=
    ((isOpen_v_lt w (exp n)).preimage (continuous_sub_right _)).inter (isOpen_integer _)
  obtain ⟨y, hy, hy_int⟩ : ∃ y : E, v (algebraMap E (LocField w) y - x) < exp n ∧
      algebraMap E (LocField w) y ∈ LocInt w :=
    (w.denseRange_algebraMap E).exists_mem_open h_open ⟨x, by simp, x.property⟩
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 E, w.valuation E (a - y) < exp n :=
    w.exists_valuation_sub_lt_of_integer (by rwa [← v_algebraMap_eq_valuation]) (expEquiv n)
  rw [← v_algebraMap_eq_valuation] at ha
  -- The ultrametric inequality for `(a - y) + (y - x)`.
  exact ⟨a, by simpa using v.map_add_lt ha hy⟩

/-- Every element of the residue field at w is the residue of an algebraic integer of E. -/
lemma algebraMap_ResField_surjective : Function.Surjective (algebraMap (𝓞 E) (ResField w)) := by
  -- A local integer is congruent to a global one modulo the maximal ideal.
  rintro ⟨x⟩
  exact (exists_int_approx w x 0).imp fun a ha ↦ residue_eq_iff_valuation_sub_lt_one.2 ha

/-- The residue field at w has `w.q` elements, the absolute norm of w. -/
lemma card_ResField : Nat.card (ResField w) = w.q := by
  have h_ker : w.asIdeal = RingHom.ker (algebraMap (𝓞 E) (ResField w)) := Ideal.ext (by simp)
  rw [FinPlace.q, h_ker]
  exact (card_congr
    (RingHom.quotientKerEquivOfSurjective (algebraMap_ResField_surjective w)).toEquiv).symm

/-- The residue field at a finite place is finite. -/
instance instFiniteResField : Finite (ResField w) :=
  finite_of_card_ne_zero (by simp [card_ResField])

instance : ProperSpace (LocField w) :=
  properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField.mpr
    ⟨inferInstance, v.valuationSubring_isDiscreteValuationRing, instFiniteResField w⟩

/-- The ring of integers of the completion at a finite place is compact. -/
instance compactSpace_LocInt : CompactSpace (LocInt w) :=
  properSpace_iff_compactSpace_integer.mp inferInstance

lemma isCompact_LocInt : IsCompact (LocInt w : Set (LocField w)) :=
  isCompact_iff_compactSpace.mpr (compactSpace_LocInt w)

instance : CharZero (LocField w) := algebraRat.charZero _

deriving instance PolishSpace for LocField

instance : Countable (FinPlace E) :=
  -- there are finitely many ideals of each norm
  .of_preimage_singleton fun n ↦
    (Ideal.finite_setOfPred_absNorm_eq n).countable.preimage asIdeal_injective

/-! ### The topology of the finite adeles -/

instance : Fact (∀ w : FinPlace E, IsOpen (LocInt w).carrier) :=
  ⟨fun w ↦ isOpen_integer (LocField w)⟩

deriving instance T0Space, LocallyCompactSpace for 𝔸f E

lemma isCompact_Ô : IsCompact (Ô E : Set (𝔸f E)) := by
  -- `Ô E` is the image of the compact product of the local rings of integers.
  have h_range : SetLike.coe (Ô E) = range (structureMap LocField (fun w ↦ LocInt w) .cofinite) :=
    (ext fun _ ↦ mem_Ô).trans (range_structureMap ..).symm
  rw [h_range]
  exact isCompact_range (X := ∀ w : FinPlace E, LocInt w) isEmbedding_structureMap.continuous

lemma isOpen_Ô : IsOpen (Ô E : Set (𝔸f E)) := by
  have h_set : ↑(Ô E) = {x : 𝔸f E | ∀ w : FinPlace E, x w ∈ LocInt w} := ext fun _ ↦ mem_Ô
  rw [h_set]
  exact isOpen_forall_mem out

@[fun_prop]
lemma continuous_evalAt : Continuous (evalAt w) := continuous_eval w

/-- The map sending a in E_w to the finite adele with component a at w and 0 elsewhere is
continuous. -/
@[fun_prop]
lemma continuous_singleAdele : Continuous (singleAdele w) := by
  classical
  -- `singleAdele w` factors through the adeles integral outside `w`, which carry the product
  -- topology.
  let single' (x : LocField w) : Πʳ u : FinPlace E, [LocField u, LocInt u]_[.principal {w}ᶜ] :=
    ⟨singleAdele w x, by aesop⟩
  have h_cont : Continuous single' := continuous_rng_of_principal.2 (_root_.continuous_single w)
  exact (continuous_inclusion (𝓕 := .cofinite) (by simp)).comp h_cont

/-- An element of `E` that lies in `Ô E`, the finite adeles integral at every finite place, is an
algebraic integer, and conversely. -/
@[simp]
lemma algebraMap_mem_Ô {x : E} : ↑x ∈ Ô E ↔ IsIntegral ℤ x := by
  have key : (∀ w : FinPlace E, w.valuation E x ≤ 1) ↔ IsIntegral ℤ x :=
    ⟨fun h ↦ isIntegral_iff.2 (mem_integers_of_valuation_le_one E x h),
      fun hx w ↦ w.valuation_le_one ⟨x, hx⟩⟩
  simpa [mem_Ô] using key

/-- The image of an algebraic integer in the finite adeles is integral at every finite place. -/
lemma coe_mem_Ô (a : 𝓞 E) : ↑a ∈ Ô E := algebraMap_mem_Ô.2 a.isIntegral_coe

lemma isUnit_natCast_finAdele {d : ℕ} (hd : d ≠ 0) : IsUnit (d : 𝔸f E) :=
  mod_cast (cast_ne_zero.mpr hd).isUnit.map (algebraMap E (𝔸f E))

variable (E) in
/-- Let M be a module over the finite adeles of E with a topology making scalar multiplication
continuous. For K compact and U a neighbourhood of 0 in M, some nonzero natural number N has
Nx in U for all x in K.
The least positive multiplier is `minimumCompactMultiplier`. -/
lemma exists_natCast_smul_mem_of_isCompact {M : Type*} [AddCommMonoid M] [Module (𝔸f E) M]
    [TopologicalSpace M] [ContinuousSMul (𝔸f E) M] {K U : Set M} (hK : IsCompact K)
    (hU : U ∈ nhds 0) : ∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ K, (N : 𝔸f E) • x ∈ U := by
  -- Small elements `a` of `Ô E` satisfy `a • K ⊆ U`, and in the compact group `Ô E` the multiples
  -- `N • 1` come close to `0` for arbitrarily large `N`.
  have : CompactSpace (Ô E) := isCompact_iff_compactSpace.1 isCompact_Ô
  have h_cont : Continuous fun p : Ô E × M ↦ (p.1 : 𝔸f E) • p.2 := by fun_prop
  have h_small : ∀ᶠ a : Ô E in nhds 0, ∀ x ∈ K, a.1 • x ∈ U :=
    hK.eventually_forall_of_forall_eventually fun x _ ↦ h_cont.tendsto' (0, x) 0 (by simp) hU
  have h_freq : ∃ᶠ N : ℕ in .atTop, ∀ x ∈ K, (N • (1 : Ô E)).1 • x ∈ U :=
    (mapClusterPt_zero_atTop_nsmul _).frequently h_small
  obtain ⟨N, hN, hN_mem⟩ := h_freq.forall_exists_of_atTop 1
  exact ⟨N, one_le_iff_ne_zero.1 hN, fun x hx ↦ by simpa using hN_mem x hx⟩

open scoped Classical in
/-- The least positive natural multiplier sending the compact set into the neighborhood. -/
def minimumCompactMultiplier (E : Type*) [Field E] [NumberField E]
    {M : Type*} [AddCommMonoid M] [Module (𝔸f E) M] [TopologicalSpace M] [ContinuousSMul (𝔸f E) M]
    {K U : Set M} (hK : IsCompact K) (hU : U ∈ nhds 0) : ℕ :=
  Nat.find (exists_natCast_smul_mem_of_isCompact E hK hU)

open scoped Classical in
/-- The least positive multiplier sends every element of the compact set into the neighborhood. -/
lemma minimumCompactMultiplier_spec (E : Type*) [Field E] [NumberField E]
    {M : Type*} [AddCommMonoid M] [Module (𝔸f E) M] [TopologicalSpace M] [ContinuousSMul (𝔸f E) M]
    {K U : Set M} (hK : IsCompact K) (hU : U ∈ nhds 0) :
    let N := minimumCompactMultiplier E hK hU
    N ≠ 0 ∧ ∀ x ∈ K, (N : 𝔸f E) • x ∈ U :=
  Nat.find_spec (exists_natCast_smul_mem_of_isCompact E hK hU)

/-- A set `U` is a neighbourhood of `0` in the finite adeles `𝔸f E` exactly when it contains
`N * Ô E` for some nonzero natural number `N`, where `Ô E` is the ring of integral finite adeles. -/
lemma mem_nhds_zero_finAdele_iff {U : Set (𝔸f E)} :
    U ∈ nhds 0 ↔ ∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ Ô E, (N : 𝔸f E) * x ∈ U := by
  refine ⟨exists_natCast_smul_mem_of_isCompact (E := E) isCompact_Ô, fun ⟨N, hN, hU⟩ ↦ ?_⟩
  -- `N` is a unit of the finite adeles, so `N * Ô E` is an open set that contains `0`.
  have h_nhds : (fun x : 𝔸f E ↦ (N : 𝔸f E) • x) '' Ô E ∈ nhds 0 :=
    ((isUnit_natCast_finAdele hN).isOpenMap_smul _ isOpen_Ô).mem_nhds ⟨0, zero_mem _, smul_zero _⟩
  exact Filter.mem_of_superset h_nhds (forall_mem_image.2 hU)

/-- Finitely many finite adeles are carried into Ô E by one nonzero natural number.
The least positive common denominator is `minimumCommonDenominator`. -/
lemma exists_forall_mul_mem_Ô {ι : Sort*} [Finite ι] (x : ι → 𝔸f E) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ i : ι, (N : 𝔸f E) * x i ∈ Ô E := by
  simpa using exists_natCast_smul_mem_of_isCompact E (finite_range x).isCompact
    (isOpen_Ô.mem_nhds (zero_mem _))

open scoped Classical in
/-- The least positive common denominator of a finite family of finite adeles. -/
def minimumCommonDenominator {ι : Sort*} [Finite ι] (x : ι → 𝔸f E) : ℕ :=
  Nat.find (exists_forall_mul_mem_Ô x)

open scoped Classical in
/-- The common denominator makes the whole family integral. -/
lemma minimumCommonDenominator_spec {ι : Sort*} [Finite ι] (x : ι → 𝔸f E) :
    let N := minimumCommonDenominator x
    N ≠ 0 ∧ ∀ i : ι, (N : 𝔸f E) * x i ∈ Ô E :=
  Nat.find_spec (exists_forall_mul_mem_Ô x)

/-- Translate the integral multiples of `c` by the finite adele `y₀`. -/
def integralMultipleNeighborhood {E : Type*} [Field E] [NumberField E]
    (y₀ : 𝔸f E) (c : ℕ) : Set (𝔸f E) :=
  {y | ∃ z ∈ Ô E, y - y₀ = c * z}

/-- In this neighborhood, differences of rational points are integral after division by `c`. -/
lemma integralMultipleNeighborhood_spec {E : Type*} [Field E] [NumberField E]
    (y₀ : 𝔸f E) {c : ℕ} (hc : c ≠ 0) :
    integralMultipleNeighborhood y₀ c ∈ nhds y₀ ∧
      ∀ x x' : E, algebraMap E (𝔸f E) x ∈ integralMultipleNeighborhood y₀ c →
        algebraMap E (𝔸f E) x' ∈ integralMultipleNeighborhood y₀ c →
        IsIntegral ℤ ((x - x') / c) := by
  have h_zero : {y : 𝔸f E | ∃ z ∈ Ô E, y = c * z} ∈ nhds 0 :=
    mem_nhds_zero_finAdele_iff.mpr ⟨c, hc, fun z hz ↦ ⟨z, hz, rfl⟩⟩
  have hU : integralMultipleNeighborhood y₀ c ∈ nhds y₀ := (continuous_sub_right y₀).tendsto' y₀ 0 (sub_self y₀) h_zero
  refine ⟨hU, fun x x' ⟨z, hz, hx⟩ ⟨z', hz', hx'⟩ ↦ algebraMap_mem_Ô.mp ?_⟩
  have h_diff : algebraMap E (𝔸f E) (x - x') = c * (z - z') := by simp [mul_sub, ← hx, ← hx']
  have h_mul : (c : 𝔸f E) * algebraMap E (𝔸f E) ((x - x') / c) = c * (z - z') := by
    rw [← h_diff, ← map_natCast (algebraMap E (𝔸f E)), ← map_mul, mul_div_cancel₀ _ (mod_cast hc)]
  rw [(isUnit_natCast_finAdele hc).mul_left_cancel h_mul]
  exact sub_mem hz hz'

@[simp]
lemma finAdele_mul_apply (x y : 𝔸f E) (w : HeightOneSpectrum (𝓞 E)) : (x * y) w = x w * y w := rfl

/-- A finite adele x equals c y for some y in `Ô E`, that is, integral at every finite place, if and
only if v (x w) ≤ v (c w) at every finite place w. -/
lemma exists_eq_mul_iff_v_le {x c : 𝔸f E} :
    (∃ y ∈ Ô E, x = c * y) ↔ ∀ w : HeightOneSpectrum (𝓞 E), v (x w) ≤ v (c w) := by
  refine ⟨?_, fun h_le ↦ ?_⟩
  · rintro ⟨y, hy, rfl⟩ w
    simpa using mul_le_of_le_one_right' (a := v (c w)) (mem_Ô.1 hy w)
  -- At each place the inequality gives a local integer `a w` with `a w * c w = x w`.
  have h_local (w : FinPlace E) : ∃ a : LocInt w, (a : LocField w) * c w = x w :=
    (v.isEquiv_valuation_valuationSubring (x w) (c w)).1 (h_le w)
  choose a ha using h_local
  refine ⟨structureMap LocField (fun w ↦ LocInt w) .cofinite a,
    mem_Ô.2 fun w ↦ (a w).property, ext _ _ fun w ↦ ?_⟩
  exact ((mul_comm _ _).trans (ha w)).symm

instance : Algebra (𝓞 E) (Ô E) := ((algebraMap ..).codRestrict _ coe_mem_Ô).toAlgebra

@[simp]
lemma coe_algebraMap_Ô (x : 𝓞 E) : (algebraMap (𝓞 E) (Ô E) x).val = ↑x := rfl

/-! ### Density of `𝓞 E` and `E`, and complex conjugation -/

/-- Chinese remainder theorem at the finite places. Let `m` be a finitely supported family of
natural numbers and `c` a family of algebraic integers, both indexed by the finite places of `E`.
Then some algebraic integer `b` is congruent to `c w` modulo `w ^ m w` at every place `w`. -/
lemma exists_forall_sub_mem_asIdeal_pow {m : FinPlace E → ℕ} (hm : m.HasFiniteSupport)
    (c : FinPlace E → 𝓞 E) : ∃ b : 𝓞 E, ∀ w : FinPlace E, b - c w ∈ w.asIdeal ^ m w := by
  obtain ⟨b, hb⟩ := exists_forall_sub_mem_ideal (s := hm.toFinset) asIdeal m
    (fun w _ ↦ w.prime) (fun _ _ _ _ h_ne ↦ asIdeal_injective.ne h_ne) fun w ↦ c w
  exact ⟨b, fun w ↦ if hw : m w = 0 then by simp [hw] else hb w (hm.mem_toFinset.2 hw)⟩

/-- For a nonzero algebraic integer a, every integral finite adele x (an element of the ring `Ô E`
of finite adeles integral at every finite place) is congruent modulo a to an algebraic integer b. -/
lemma exists_dvd_algebraMap_sub {a : 𝓞 E} (ha : a ≠ 0) (x : Ô E) :
    ∃ b : 𝓞 E, algebraMap (𝓞 E) (Ô E) a ∣ algebraMap (𝓞 E) (Ô E) b - x := by
  -- Approximate `x` at each place to the order of `a` there, and glue by Chinese remainders.
  let m (w : FinPlace E) : ℕ := multiplicity w.asIdeal (Ideal.span {a})
  have h_approx : ∀ w : FinPlace E,
      ∃ c : 𝓞 E, v (algebraMap E (LocField w) c - x.val w) < exp (-m w : ℤ) :=
    fun w ↦ exists_int_approx w ⟨x.val w, mem_Ô.1 x.property w⟩ (-m w)
  choose c hc using h_approx
  have hm : m.HasFiniteSupport := (Ideal.finite_factors (I := .span {a}) (by simpa)).subset
    fun w hw ↦ dvd_of_multiplicity_pos (Nat.pos_of_ne_zero hw)
  obtain ⟨b, hb⟩ := exists_forall_sub_mem_asIdeal_pow hm c
  have h_le (w : FinPlace E) : v (algebraMap E (LocField w) b - x.val w) ≤ exp (-m w : ℤ) := by
    have h_glue : v (algebraMap E (LocField w) ↑(b - c w)) ≤ exp (-m w : ℤ) := by
      simpa only [v_algebraMap_eq_intValuation, intValuation_le_pow_iff_mem] using hb w
    simpa using v.map_add_le h_glue (hc w).le -- the ultrametric inequality
  -- Divisibility in `Ô E` is tested place by place, and `v a = exp (-m w)`.
  have h_v (w : FinPlace E) : v (algebraMap E (LocField w) a) = exp (-m w : ℤ) := by
    rw [v_algebraMap_eq_intValuation, intValuation_eq_exp_neg_multiplicity w ha]
  obtain ⟨y, hy, hy_eq⟩ : ∃ y ∈ Ô E, (b : 𝔸f E) - x.val = (a : 𝔸f E) * y :=
    exists_eq_mul_iff_v_le.2 fun w ↦ (h_le w).trans_eq (h_v w).symm
  exact ⟨b, ⟨y, hy⟩, Subtype.ext hy_eq⟩

/-- The algebraic integers of `E` are dense in `Ô E`, the ring of finite adeles that are integral at
every finite place. -/
lemma denseRange_algebraMap_Ô : DenseRange (algebraMap (𝓞 E) (Ô E)) := by
  intro x
  -- Take the closure in the finite adeles, where a neighbourhood `U` of `0` contains some
  -- `N * Ô E`; and `x` is congruent to an algebraic integer `b` modulo `N`.
  refine closure_subtype.2 (mem_closure_iff_nhds_zero.2 fun U hU ↦ ?_)
  obtain ⟨N, hN, h_sub⟩ := mem_nhds_zero_finAdele_iff.1 hU
  obtain ⟨b, y, hy⟩ : ∃ (b : 𝓞 E) (y : Ô E),
      algebraMap (𝓞 E) (Ô E) b - x = algebraMap (𝓞 E) (Ô E) N * y :=
    exists_dvd_algebraMap_sub (cast_ne_zero.2 hN) x
  have h_mem : (algebraMap (𝓞 E) (Ô E) b - x).val ∈ U := by simpa [hy] using h_sub y y.property
  exact ⟨algebraMap (𝓞 E) (Ô E) b, mem_image_of_mem _ (mem_range_self b), h_mem⟩

/-- The number field `E` is dense in its ring `𝔸f E` of finite adeles (strong approximation). -/
lemma denseRange_algebraMap_finAdele : DenseRange ((↑) : E → 𝔸f E) := by
  -- The closure `C` of `E` is an `E`-subspace containing `Ô E`, and `N * x ∈ Ô E` for some `N ≠ 0`.
  intro x
  let C : Submodule E (𝔸f E) := (Algebra.linearMap E (𝔸f E)).range.topologicalClosure
  change x ∈ C
  have h_int : (Ô E : Set (𝔸f E)) ⊆ C := by
    refine (Subtype.dense_iff.1 denseRange_algebraMap_Ô).trans (closure_mono ?_)
    rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨b, rfl⟩
  let N := minimumCommonDenominator (fun _ : Unit ↦ x)
  obtain ⟨hN, hx⟩ := minimumCommonDenominator_spec (fun _ : Unit ↦ x)
  exact (C.smul_mem_iff (cast_ne_zero.2 hN : (N : E) ≠ 0)).1
    (by simpa [cast_smul_eq_nsmul] using h_int (hx ()))

/-- Divide a supplied integral numerator by the least common denominator of the adele. -/
def finAdeleResidueOfNumerator (x : 𝔸f E) (b : 𝓞 E) : E :=
  (b : E) / minimumCommonDenominator (fun _ : Unit ↦ x)

/-- The finite Chinese remainder theorem supplies a numerator for the integral residue class. -/
lemma exists_finAdeleResidueNumerator (x : 𝔸f E) :
    ∃ b : 𝓞 E, x - algebraMap E (𝔸f E) (finAdeleResidueOfNumerator x b) ∈ Ô E := by
  let N := minimumCommonDenominator (fun _ : Unit ↦ x)
  obtain ⟨hN, hx⟩ := minimumCommonDenominator_spec (fun _ : Unit ↦ x)
  let Nx : Ô E := ⟨(N : 𝔸f E) * x, hx ()⟩
  obtain ⟨b, y, hy⟩ := exists_dvd_algebraMap_sub (a := (N : 𝓞 E)) (by exact_mod_cast hN) Nx
  have hy' : algebraMap E (𝔸f E) (b : E) - (N : 𝔸f E) * x =
      (N : 𝔸f E) * (y : 𝔸f E) := by
    simpa [Nx] using congrArg Subtype.val hy
  have h_frac : (N : 𝔸f E) * algebraMap E (𝔸f E) (finAdeleResidueOfNumerator x b) =
      algebraMap E (𝔸f E) (b : E) := by
    change (N : 𝔸f E) * algebraMap E (𝔸f E) ((b : E) / (N : E)) = _
    rw [← map_natCast (algebraMap E (𝔸f E)), ← map_mul, mul_div_cancel₀ _ (by exact_mod_cast hN)]
  have h_eq : (N : 𝔸f E) * (x - algebraMap E (𝔸f E) (finAdeleResidueOfNumerator x b)) =
      (N : 𝔸f E) * -(y : 𝔸f E) := by
    rw [mul_sub, h_frac, ← neg_sub (algebraMap E (𝔸f E) (b : E)), hy', mul_neg]
  exact ⟨b, (isUnit_natCast_finAdele hN).mul_left_cancel h_eq ▸ neg_mem y.property⟩

/-- Read one candidate numerator from its base-`N` digits in the supplied ordered integral basis. -/
def finAdeleResidueCandidate {k : ℕ} (basis : Module.Basis (Fin k) ℤ (𝓞 E)) (N : ℕ)
    (i : Fin (N ^ k)) : 𝓞 E :=
  basis.equivFun.symm fun j ↦ ((finFunctionFinEquiv.symm i j).val : ℤ)

/-- The candidates cover all residue classes modulo the common denominator. -/
lemma finAdeleResidueCandidate_exists {k : ℕ} (basis : Module.Basis (Fin k) ℤ (𝓞 E))
    (x : 𝔸f E) :
    let N := minimumCommonDenominator (fun _ : Unit ↦ x)
    ∃ i : Fin (N ^ k), x - algebraMap E (𝔸f E)
      (finAdeleResidueOfNumerator x (finAdeleResidueCandidate basis N i)) ∈ Ô E := by
  let N := minimumCommonDenominator (fun _ : Unit ↦ x)
  obtain ⟨hN, -⟩ := minimumCommonDenominator_spec (fun _ : Unit ↦ x)
  obtain ⟨b, hb⟩ := exists_finAdeleResidueNumerator x
  have hN_pos : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  let r (j : Fin k) := basis.equivFun b j % (N : ℤ)
  have hr (j : Fin k) : 0 ≤ r j := Int.emod_nonneg _ hN_pos.ne'
  let digits (j : Fin k) : Fin N :=
    ⟨(r j).toNat, by
      have h_lt : r j < (N : ℤ) := Int.emod_lt_of_pos _ hN_pos
      exact_mod_cast (show ((r j).toNat : ℤ) < (N : ℤ) by rwa [Int.toNat_of_nonneg (hr j)])⟩
  let i := finFunctionFinEquiv digits
  let c := basis.equivFun.symm (fun j ↦ basis.equivFun b j / (N : ℤ))
  have h_res : basis.equivFun (finAdeleResidueCandidate basis N i) = r := by
    rw [finAdeleResidueCandidate, LinearEquiv.apply_symm_apply]
    funext j
    change ((finFunctionFinEquiv.symm (finFunctionFinEquiv digits) j).val : ℤ) = r j
    rw [Equiv.symm_apply_apply]
    exact Int.toNat_of_nonneg (hr j)
  have h_c : basis.equivFun c = fun j ↦ basis.equivFun b j / (N : ℤ) :=
    basis.equivFun.apply_symm_apply _
  have h_b : b = finAdeleResidueCandidate basis N i + (N : ℤ) • c := by
    apply basis.equivFun.injective
    rw [map_add, map_smul, h_res, h_c]
    funext j
    exact (Int.emod_add_mul_ediv (basis.equivFun b j) (N : ℤ)).symm
  have h_div : finAdeleResidueOfNumerator x b =
      finAdeleResidueOfNumerator x (finAdeleResidueCandidate basis N i) + (c : E) := by
    unfold finAdeleResidueOfNumerator
    change (b : E) / (N : E) = _ / (N : E) + (c : E)
    rw [h_b]
    push_cast
    rw [add_div, ← Int.cast_smul_eq_zsmul E, smul_eq_mul, Int.cast_natCast,
      mul_div_cancel_left₀ _ (by exact_mod_cast hN)]
  refine ⟨i, ?_⟩
  rw [h_div, map_add, ← sub_sub] at hb
  simpa using add_mem hb (coe_mem_Ô c)

open scoped Classical in
/-- The representative with the first matching base-`N` digits in the supplied integral basis. -/
noncomputable def finAdeleResidueRepresentative {k : ℕ} (basis : Module.Basis (Fin k) ℤ (𝓞 E))
    (x : 𝔸f E) : E :=
  let N := minimumCommonDenominator (fun _ : Unit ↦ x)
  let i := Fin.find (fun i : Fin (N ^ k) ↦ x - algebraMap E (𝔸f E)
    (finAdeleResidueOfNumerator x (finAdeleResidueCandidate basis N i)) ∈ Ô E)
    (finAdeleResidueCandidate_exists basis x)
  finAdeleResidueOfNumerator x (finAdeleResidueCandidate basis N i)

open scoped Classical in
/-- The first matching candidate has the same residue as the input adele. -/
lemma finAdeleResidueRepresentative_spec {k : ℕ} (basis : Module.Basis (Fin k) ℤ (𝓞 E))
    (x : 𝔸f E) : x - algebraMap E (𝔸f E) (finAdeleResidueRepresentative basis x) ∈ Ô E :=
  Fin.find_spec (finAdeleResidueCandidate_exists basis x)

attribute [local instance] rightUniformSpace isUniformAddGroup_of_addCommGroup
  completeSpace_of_weaklyLocallyCompactSpace in
instance : PolishSpace (𝔸f E) := by
  -- The countable field `E` is dense, and the neighbourhoods of `0` come from the countable product
  -- of the local rings of integers; a locally compact group is complete.
  have : TopologicalSpace.SeparableSpace (𝔸f E) := denseRange_algebraMap_finAdele.separableSpace'
  have : (nhds (0 : 𝔸f E)).IsCountablyGenerated :=
    (nhds_zero_eq_map_structureMap _ out).substr (Filter.map.isCountablyGenerated ..)
  have := IsUniformAddGroup.uniformity_countably_generated (α := 𝔸f E)
  constructor

variable [IsCMField E]

instance : StarRing (𝔸f E) :=
  -- conjugation is an involution on `E`, which is dense
  starRingOfInvolution (adeleMap (starRingEnd E))
    (denseRange_algebraMap_finAdele.eq fun x : E ↦ by simp)

/-- For a CM field `E`, the component of `star x` at the finite place `w` is the conjugate, by the
map of completions `conjLoc`, of the component of `x` at the conjugate place `star w`. -/
@[simp]
lemma finAdele_star_apply (x : 𝔸f E) : star x w = conjLoc (star_star w) (x (star w)) := rfl

instance : ContinuousStar (𝔸f E) := ⟨continuous_adeleMap _⟩

/-- Complex conjugation of finite adeles extends that of `E`. -/
@[simp]
lemma star_algebraMap_finAdele (x : E) : star (x : 𝔸f E) = ↑(star x) :=
  adeleMap_algebraMap (starRingEnd E) x

/-- Complex conjugation of adeles, given by that of `ℂ` at the infinite places and by `star` on the
finite adeles, extends that of the CM field `E` along the diagonal embedding `toAdele`. -/
@[simp]
lemma star_toAdele [PlaceEmbedding E] (x : E) : star (toAdele (x : E)) = ↑(star x) := by aesop

/-- The integral finite adeles are stable under complex conjugation. -/
lemma star_mem_Ô {x : 𝔸f E} (h_mem : x ∈ Ô E) : star x ∈ Ô E :=
  mem_Ô.2 fun w ↦ by simpa using mem_Ô.1 h_mem (star w)

end NumberFields

end
