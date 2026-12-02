module

public import Lib.Adelic.AutomorphicForms.HeckeEigenforms
public import New.NumberTheory.Fields.FieldSizes.ArithmeticScaleBounds
public import New.Setting.ScaleAndTowerBounds
public import New.NumberTheory.Fields.LiftWeightsLevelsAndTwists
public import New.AutomorphicForm.SourceForms
public import New.NumberTheory.Fields.SplitLevel.ScalarFinAtPlace
public import New.AutomorphicForm.Levels.SourceLevelMembership
public import New.NumberTheory.Fields.ChosenPlaces.ChosenPlaceIdeal

/-!
# The ramified subspace of source forms

The central scalar actions at the primes of the level define the ramifying operator. The complementary cyclic averages give an idempotent projection onto the ramified subspace.
-/

@[expose] public section

noncomputable section

namespace New

open NumberField Matrix Finset Fintype Submodule Space

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

/-- The representation of the norm-one finite adeles, acting by translation by scalar matrices,
on algebraic forms of weight (κ, e) on which J acts through χ. -/
def algFormCentralRep {J : Subgroup (Gf E n)} {χ : J →* ℂ} :
    Representation ℂ (unitary (𝔸f E)) (levelSpace (algFormRep κ e) J χ) :=
  Representation.subrepresentation ((algFormRep κ e).comp (scalarFin n))
    (levelSpace (algFormRep κ e) J χ) fun _ _ hφ ↦ map_mem_levelSpace_of_commute hφ fun k ↦
      (Seesaw.commute_scalarFin k.1).symm.map (algFormRep κ e)

/-- For `φ` in the level space of `algFormRep κ e` for `J` and `χ`, the form underlying
`algFormCentralRep z φ` is `φ` right-translated by the scalar matrix `scalarFin n z` under
`algFormRep κ e`. -/
lemma coe_algFormCentralRep_apply {J : Subgroup (Gf E n)} {χ : J →* ℂ} (z : unitary (𝔸f E))
    (φ : levelSpace (algFormRep κ e) J χ) :
    (algFormCentralRep z φ).val = algFormRep κ e (scalarFin n z) φ.val :=
  rfl

/-- The average `m⁻¹ • ∑ i < m, T ^ i` of the first `m` powers of `T`. -/
noncomputable def cyclicAverage {A : Type*} [Ring A] [Algebra ℂ A]
    (T : A) (m : ℕ) : A :=
  (m : ℂ)⁻¹ • ∑ i ∈ range m, T ^ i

/-- An algebra homomorphism sends the average of the powers of `T` to that of the powers of `ρ T`. -/
private lemma map_cyclicAverage {A B : Type*} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    (ρ : A →ₐ[ℂ] B) (T : A) (m : ℕ) :
    ρ (cyclicAverage T m) = cyclicAverage (ρ T) m := by
  simp only [cyclicAverage, map_smul, map_sum, map_pow]

/-- If `T ^ m = 1` and `m ≠ 0`, the cyclic average squares to itself. -/
private lemma cyclicAverage_isIdempotentElem {A : Type*} [Ring A] [Algebra ℂ A]
    {T : A} {m : ℕ} (hm : (m : ℂ) ≠ 0) (hT : T ^ m = 1) :
    IsIdempotentElem (cyclicAverage T m) := by
  let S : A := ∑ i ∈ range m, T ^ i
  have h_step : S * T = S := by
    have h := geom_sum_mul_neg T m
    rw [hT, sub_self, mul_sub, mul_one, sub_eq_zero] at h
    exact h.symm
  have h_pow (i : ℕ) : S * T ^ i = S := by
    induction i with
    | zero => rw [pow_zero, mul_one]
    | succ i ih => rw [pow_succ, ← mul_assoc, ih, h_step]
  have h_sq : S * S = (m : ℂ) • S := calc
    S * S = ∑ i ∈ range m, S * T ^ i := Finset.mul_sum _ _ _
    _ = (m : ℂ) • S := by
      simp only [h_pow, sum_const, card_range, Nat.cast_smul_eq_nsmul]
  calc
    cyclicAverage T m * cyclicAverage T m = ((m : ℂ)⁻¹ * (m : ℂ)⁻¹) • (S * S) :=
      smul_mul_smul_comm _ _ _ _
    _ = cyclicAverage T m := by
      rw [h_sq, smul_smul, mul_assoc, inv_mul_cancel₀ hm, mul_one, cyclicAverage]

/-- Let `π` be a complex representation of a commutative group and `z w` a finite family of
elements with `π (z w) ^ r = 1`, where `r ≠ 0`. The vectors whose translates by `z w ^ i`,
`0 ≤ i < r`, have sum `0` for each `w` are the image of the product of the operators `1 - z w`. -/
lemma iInf_ker_sum_pow_eq_range {G V ι : Type*} [CommGroup G] [AddCommGroup V] [Module ℂ V]
    [Fintype ι] (π : Representation ℂ G V) (z : ι → G) {r : ℕ} (hr : (r : ℂ) ≠ 0)
    (hz : ∀ w : ι, π (z w) ^ r = 1) :
    ⨅ w : ι, LinearMap.ker (∑ i ∈ range r, π (z w) ^ i) =
      (π.asAlgebraHom (∏ w : ι, (1 - .of ℂ G (z w)))).range := by
  classical
  -- Compute in the commutative group algebra, with `σ w = ∑ i < r, z w ^ i`.
  let ρ : MonoidAlgebra ℂ G →ₐ[ℂ] Module.End ℂ V := π.asAlgebraHom
  let y (w : ι) : MonoidAlgebra ℂ G := .of ℂ G (z w)
  let σ (w : ι) : MonoidAlgebra ℂ G := ∑ i ∈ range r, y w ^ i
  have h_mem (φ : V) :
      φ ∈ ⨅ w : ι, LinearMap.ker (∑ i ∈ range r, π (z w) ^ i) ↔ ∀ w, ρ (σ w) φ = 0 := by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, ρ, σ, y, map_sum, map_pow,
      Representation.asAlgebraHom_of]
  change _ = (ρ (∏ w, (1 - y w))).range
  refine le_antisymm (fun φ hφ ↦ ?_) ?_
  · -- On a vector killed by `σ w` the element `r - σ w` is the scalar `r`; `1 - z w` divides it.
    have h_scalar (s : Finset ι) : ρ (∏ w ∈ s, (↑r - σ w)) φ = (r : ℂ) ^ #s • φ := by
      induction s using cons_induction with
      | empty => simp
      | cons w s hw ih =>
        have h_factor : ρ (↑r - σ w) φ = (r : ℂ) • φ := by
          simp [(h_mem φ).1 hφ w, Nat.cast_smul_eq_nsmul]
        simp only [prod_cons, map_mul, Module.End.mul_apply, ih, map_smul, h_factor, card_cons,
          pow_succ, mul_smul]
    have h_dvd (w : ι) : 1 - y w ∣ ↑r - σ w := by
      have h_sum : ↑r - σ w = ∑ i ∈ range r, (1 - y w ^ i) := by simp [σ]
      rw [h_sum]
      exact dvd_sum fun i _ ↦ one_sub_dvd_one_sub_pow (y w) i
    obtain ⟨q, hq⟩ : ∏ w, (1 - y w) ∣ ∏ w, (↑r - σ w) :=
      prod_dvd_prod_of_dvd _ _ fun w _ ↦ h_dvd w
    rw [← smul_mem_iff _ (pow_ne_zero _ hr), ← h_scalar univ, hq, map_mul]
    exact ⟨ρ q φ, (Module.End.mul_apply _ _ φ).symm⟩
  · -- `σ w * (1 - z w) = 1 - z w ^ r` acts as `0`.
    rintro _ ⟨ψ, rfl⟩
    refine (h_mem _).2 fun w ↦ ?_
    have h_zero : ρ (σ w * (1 - y w)) = 0 := by
      rw [geom_sum_mul_neg, map_sub, map_one, map_pow, Representation.asAlgebraHom_of, hz,
        sub_self]
    rw [← Module.End.mul_apply, ← map_mul, prod_eq_mul_prod_compl w, ← mul_assoc, map_mul, h_zero,
      zero_mul, LinearMap.zero_apply]

/-- For levels `K' ≤ K` such that `classAut stdRatPoints K g` and `classAut stdRatPoints K' g` are
trivial for every `g`, the dimension of `levelSpace (algFormRep κ e) K'` is `[K : K']` times the
dimension of `levelSpace (algFormRep κ e) K`. -/
lemma relIndex_mul_finrank_levelSpace {K K' : Subgroup (Gf E n)} [IsLevel K] [IsLevel K']
    (h_le : K' ≤ K) (K_free : ∀ g : Gf E n, classAut stdRatPoints K g = ⊥)
    (K'_free : ∀ g : Gf E n, classAut stdRatPoints K' g = ⊥) :
    (K'.relIndex K : ℝ) * Module.finrank ℂ (levelSpace (algFormRep κ e) K) =
      Module.finrank ℂ (levelSpace (algFormRep κ e) K') := by
  -- At a free level the dimension is the number of classes times the dimension of the weight,
  -- and the number of classes is multiplied by the index (`classSum_one_of_le`).
  simp only [Space.finrank_levelSpace_formTranslation (stdSpace E n) (κ, e) 1 K_free,
    Space.finrank_levelSpace_formTranslation (stdSpace E n) (κ, e) 1 K'_free,
    Nat.cast_mul, mul_assoc, card_classes_eq_classSum K_free, card_classes_eq_classSum K'_free,
    classSum_one_of_le h_le]

namespace Data

open Representation Module Valued Subgroup

/-- Let `S` be a set of places above `N`, and take the finite adelic unitary group of the space
`X_j` of stage `j`. An integral element (`stdLevel`) with component `1` off `S` and its conjugates
lies in the principal congruence subgroup `D.chosenLevel`. -/
lemma inf_supportedOn_le_chosenLevel {P : Parameters} (D : Data P) {j : ℕ}
    {S : Set (FinPlace D.E)} (hS : ∀ w ∈ S, ↑D.N ∈ w.asIdeal) :
    stdLevel D.E (D.X j) ⊓ Gf.supportedOn (D.X j) S ≤ D.chosenLevel :=
  (inf_supportedOn_le_principalLevel fun w hw ↦ D.not_isChosen_of_N_mem (hS w hw)).trans
    (D.principalLevel_le_chosenLevel dvd_rfl)

/-- The scalings at a prime `w` dividing `π = D.piN`: the integral ideles of norm one that are `1`
off `w` and its conjugate. -/
def IsScalingAt {P : Parameters} (D : Data P) (w : D.piNPlaces) (z : unitary (𝔸f D.E)) : Prop :=
  z.val ∈ Ô D.E ∧ ∀ u : FinPlace D.E, u ≠ w.val → star u ≠ w.val → z.val u = 1

/-- In a field of prime cardinality `q`, some natural residue less than `q` has the full
multiplicative order of the unit group. -/
lemma exists_natCast_orderOf_eq_natCard_units {F : Type*} [Field F] [Fintype F]
    {q : ℕ} (hq : q.Prime) (h_card : Fintype.card F = q) :
    ∃ a : ℕ, a < q ∧ (a : F) ≠ 0 ∧ orderOf (a : F) = Nat.card Fˣ := by
  let _ : NeZero q := ⟨hq.ne_zero⟩
  let e := ZMod.ringEquivOfPrime F hq h_card
  obtain ⟨u, hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  let t := e.symm (u : F)
  have ht : (t.val : F) = u := by
    calc (t.val : F) = e (t.val : ZMod q) := (map_natCast e _).symm
      _ = u := by simp [t]
  exact ⟨t.val, t.val_lt, ht ▸ u.ne_zero, by rw [ht, orderOf_units, hu]⟩

/-- A natural number whose residue at `w` is nonzero defines a local unit with that value. -/
noncomputable def localUnitOfNatResidueNeZero (w : FinPlace E) (a : ℕ) (ha : (a : ResField w) ≠ 0) :
    (LocInt w).unitGroup :=
  let h_unit : IsUnit (a : LocInt w) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    (by rw [map_natCast]; exact ha)
  (LocInt w).unitGroupMulEquiv.symm h_unit.unit

/-- The image of the natural-number local unit in the residue-field unit group has the order of
the original residue. -/
lemma orderOf_localUnitOfNatResidueNeZero (w : FinPlace E) (a : ℕ) (ha : (a : ResField w) ≠ 0) :
    orderOf ((LocInt w).unitGroupToResidueFieldUnits (localUnitOfNatResidueNeZero w a ha)) =
      orderOf (a : ResField w) := by
  rw [← orderOf_units]
  simp only [ValuationSubring.coe_unitGroupToResidueFieldUnits_apply, localUnitOfNatResidueNeZero,
    MulEquiv.apply_symm_apply, IsUnit.unit_spec, map_natCast]
  rfl

/-- Dividing the idele of a local unit by its conjugate gives an integral adele with value one
away from the indicated place and its conjugate. -/
lemma divStar_locIdele_mem_Ô_and_eq_one (w : FinPlace E) (x : (LocInt w).unitGroup) :
    (divStar (locIdele w x)).val ∈ Ô E ∧
      ∀ u : FinPlace E, u ≠ w → star u ≠ w → (divStar (locIdele w x)).val u = 1 := by
  have h_idele {y : (LocField w)ˣ} (hy : v y.val = 1) (u : FinPlace E) :
      v ((locIdele w y).val u) = 1 :=
    mem_idelesUnitOff.1 (locIdele_mem_idelesUnitOff (S := ∅) hy) u (Set.notMem_empty u)
  refine ⟨?_, fun u hu hu_star ↦ ?_⟩
  · simp [coe_divStar, ← map_inv, mem_Ô, h_idele, (v.mem_unitGroup_iff _ _).1 x.property]
  · simp [coe_divStar, ← map_inv, hu, hu_star]

/-- At a split place `w`, the local component of the norm-one idele from `x` has the same order
modulo `w` as the residue of `x`. -/
lemma valuation_divStar_locIdele_pow_sub_one_lt_one_iff (w : FinPlace E)
    (x : (LocInt w).unitGroup) (h_split : star w ≠ w) (i : ℕ) :
    v ((divStar (locIdele w x)).val w ^ i - 1) < 1 ↔
      orderOf ((LocInt w).unitGroupToResidueFieldUnits x) ∣ i := by
  have h_order : v (((x : (LocField w)ˣ) : LocField w) ^ i - 1) < 1 ↔
      orderOf ((LocInt w).unitGroupToResidueFieldUnits x) ∣ i := by
    rw [orderOf_dvd_iff_pow_eq_one]
    exact ⟨fun h ↦ Units.ext (residue_eq_iff_valuation_sub_lt_one.2 h),
      fun h ↦ residue_eq_iff_valuation_sub_lt_one.1 (Units.ext_iff.1 h)⟩
  simpa [coe_divStar, ← map_inv, h_split, ← WithZero.exp_add] using h_order

open scoped Classical in
/-- The least natural representative modulo `D.N` with full multiplicative order at `w`. -/
noncomputable def scalingResidue {P : Parameters} (D : Data P) (w : D.piNPlaces) : ℕ :=
  letI : Fintype (ResField w.val) := Fintype.ofFinite _
  have h_card : Fintype.card (ResField w.val) = D.N := by
    rw [Fintype.card_eq_nat_card, card_ResField, D.isSplitLevel_piNPlaces.q_eq w w.property]
  Nat.find (exists_natCast_orderOf_eq_natCard_units D.N_prime h_card)

open scoped Classical in
/-- The fixed residue is less than `D.N`, is nonzero at `w`, and generates the residue-field
unit group. -/
lemma scalingResidue_spec {P : Parameters} (D : Data P) (w : D.piNPlaces) :
    D.scalingResidue w < D.N ∧ (D.scalingResidue w : ResField w.val) ≠ 0 ∧
      orderOf (D.scalingResidue w : ResField w.val) = Nat.card (ResField w.val)ˣ := by
  let _ : Fintype (ResField w.val) := Fintype.ofFinite _
  have h_card : Fintype.card (ResField w.val) = D.N := by
    rw [Fintype.card_eq_nat_card, card_ResField, D.isSplitLevel_piNPlaces.q_eq w w.property]
  exact Nat.find_spec (exists_natCast_orderOf_eq_natCard_units D.N_prime h_card)

/-- The norm-one idele from the local unit given by the least residue of full order at `w`.
Its values off `w` and its conjugate are one. -/
def scalingGenerator {P : Parameters} (D : Data P) (w : D.piNPlaces) : unitary (𝔸f D.E) :=
  divStar (locIdele w (localUnitOfNatResidueNeZero w.val (D.scalingResidue w)
    (D.scalingResidue_spec w).2.1))

/-- The scaling is integral and supported at the indicated conjugate pair. -/
lemma isScalingAt_scalingGenerator {P : Parameters} (D : Data P) (w : D.piNPlaces) :
    D.IsScalingAt w (D.scalingGenerator w) :=
  divStar_locIdele_mem_Ô_and_eq_one w.val _

/-- The `i`-th power of the component at `w` is congruent to one modulo `w`
if and only if `D.N - 1` divides `i`. -/
lemma valuation_scalingGenerator_pow_sub_one_lt_one_iff {P : Parameters} (D : Data P)
    (w : D.piNPlaces) (i : ℕ) :
    v ((D.scalingGenerator w).val w ^ i - 1) < 1 ↔ D.N - 1 ∣ i := by
  have h_split : star w.val ≠ w.val :=
    (ne_of_mem_of_not_mem w.property (D.isSplitLevel_piNPlaces.star_notMem w w.property)).symm
  rw [scalingGenerator, valuation_divStar_locIdele_pow_sub_one_lt_one_iff _ _ h_split,
    orderOf_localUnitOfNatResidueNeZero, (D.scalingResidue_spec w).2.2, Nat.card_units,
    card_ResField, D.isSplitLevel_piNPlaces.q_eq w w.property]

/-- The scalar matrix of a scaling `z` at `w` (integral, and `1` off `w` and its conjugate) lies in
the maximal compact subgroup at `w`. -/
lemma scalarFin_mem_maxCompactAt_of_isScalingAt {P : Parameters} (D : Data P) (w : D.piNPlaces)
    (ι : Type) [Fintype ι] [DecidableEq ι] {z : unitary (𝔸f D.E)} (hz : D.IsScalingAt w z) :
    scalarFin ι z ∈ maxCompactAt ι w := by
  obtain ⟨h_int, h_supp⟩ := hz
  refine ⟨mem_stdLevel.2 fun i j ↦ ?_, Gf.mem_supportedOn.2 fun u hu hu_star ↦ Units.ext ?_⟩
  · simp [scalarFin, diagonal_apply, ite_mem, h_int]
  · rw [scalarFin_atPlace, h_supp u hu hu_star]
    exact diagonal_one

/-- The scalar matrix of the chosen scaling `z_w = D.scalingGenerator w` lies in the maximal compact
subgroup at `w`. -/
lemma scalarFin_scalingGenerator_mem_maxCompactAt {P : Parameters} (D : Data P) (w : D.piNPlaces)
    (ι : Type) [Fintype ι] [DecidableEq ι] :
    scalarFin ι (D.scalingGenerator w) ∈ maxCompactAt ι w :=
  D.scalarFin_mem_maxCompactAt_of_isScalingAt w ι (D.isScalingAt_scalingGenerator w)

/-- The scalar matrix, of size `D.X j`, of the chosen scaling `z_w = D.scalingGenerator w` lies in
the principal congruence subgroup `D.chosenLevel`. -/
lemma scalarFin_scalingGenerator_mem_chosenLevel {P : Parameters} (D : Data P) {j : ℕ}
    (w : D.piNPlaces) :
    scalarFin (D.X j) (D.scalingGenerator w) ∈ D.chosenLevel :=
  D.inf_supportedOn_le_chosenLevel (by simp [D.isSplitLevel_piNPlaces.natCast_level_mem])
    (D.scalarFin_scalingGenerator_mem_maxCompactAt w _)

/-- Let `D` be admissible data (`New.Data`), with CM field `E = D.E`, prime `N = D.N` and integer
`π = D.piN` of `E` with `π π̄ = N`, and let `w` be a prime dividing `π`. The chosen scaling
`z_w = D.scalingGenerator w` is an integral finite idele with `z_w z̄_w = 1` that is `1` off `w` and
its conjugate and has order `N - 1` modulo `w`; `scalarFin (D.X j) z_w` is its scalar matrix with
rows indexed by `D.X j`. The `i`-th power of this matrix lies in the level `D.levelX j` if and only
if `N - 1` divides `i`. -/
lemma scalarFin_scalingGenerator_pow_mem_levelX_iff {P : Parameters} (D : Data P) {j : ℕ}
    (w : D.piNPlaces) (i : ℕ) :
    scalarFin (D.X j) (D.scalingGenerator w) ^ i ∈ D.levelX j ↔ D.N - 1 ∣ i := by
  rw [← D.valuation_scalingGenerator_pow_sub_one_lt_one_iff w i, mem_levelX,
    and_iff_right (pow_mem (D.scalarFin_scalingGenerator_mem_chosenLevel w) i)]
  have h_lt (x : WithZero (Multiplicative ℤ)) : x < 1 ↔ x ≤ .exp (-1) := by
    simp [← WithZero.lt_mul_exp_iff_le, ← WithZero.exp_add]
  -- At a place `u` the matrix `z_w ^ i - 1` is the scalar `(z_w u) ^ i - 1`.
  have h_entry (u : FinPlace D.E) :
      ((scalarFin (D.X j) (D.scalingGenerator w) ^ i).atPlace u).val - 1 =
        Matrix.diagonal fun _ ↦ (D.scalingGenerator w).val u ^ i - 1 := by
    simp [← map_pow, scalarFin_atPlace, ← diagonal_one, diagonal_sub]
  simp only [h_entry, h_lt]
  -- The congruence at `w` is the condition on the right; at the other `u ∣ π` the scaling is `1`.
  refine ⟨fun h_cong ↦ ?_, fun h_cong u hu b ↦ ?_⟩
  · simpa only [diagonal_apply_eq] using h_cong w w.property (.inr ())
  obtain rfl | hne := eq_or_ne u w
  · cases b <;> simp [h_cong]
  · have h_star : star u ≠ w := fun h_eq ↦
      D.isSplitLevel_piNPlaces.star_notMem u hu (by simpa only [h_eq] using w.property)
    simp [(D.isScalingAt_scalingGenerator w).2 u hne h_star]

/-- The representation of the norm-one finite adeles U(1)(𝔸_f) on source forms, by right translation
by scalar matrices. -/
def centralRep {P : Parameters} (D : Data P) : Representation ℂ (unitary (𝔸f D.E)) D.SourceForm :=
  algFormCentralRep

/-- On the underlying forms, `z` acts by right translation by its scalar matrix. -/
lemma coe_centralRep_apply {P : Parameters} (D : Data P) (z : unitary (𝔸f D.E)) (φ : D.SourceForm) :
    (D.centralRep z φ).val = algFormRep D.columnCount (D.lastEntry 0) (scalarFin (D.X 0) z) φ.val :=
  rfl

/-- Let `D` be admissible data for the parameters `P`, with CM field `E = D.E`, prime `N = D.N` and
integer `π = D.piN` of `E` with `π π̄ = N`, and let `w` be a prime dividing `π`. The finite adelic
unitary group of `X_j` acts by right translation (`algFormRep`) on the algebraic forms whose weight
at each infinite place `τ` has `D.columnCount τ h` columns of height `h` and last entry
`D.lastEntry j τ`; `levelSpace` is the subspace fixed by the level `D.levelX j`. On it a finite
idele `z` with `z z̄ = 1` acts by translation by its scalar matrix (`algFormCentralRep`). For
`z = D.scalingGenerator w`, which is `1` off `w` and its conjugate and has order `N - 1` modulo `w`,
the `(N - 1)`-th power of this operator is the identity. -/
lemma algFormCentralRep_scalingGenerator_pow {P : Parameters} (D : Data P) {j : ℕ}
    (w : D.piNPlaces) :
    (algFormCentralRep (D.scalingGenerator w) :
      End ℂ (D.LevelFormX j)) ^ (D.N - 1) =
        1 := by
  refine LinearMap.ext fun φ ↦ Subtype.ext ?_
  have h_mem : scalarFin (D.X j) (D.scalingGenerator w) ^ (D.N - 1) ∈ D.levelX j :=
    (D.scalarFin_scalingGenerator_pow_mem_levelX_iff w (D.N - 1)).2 dvd_rfl
  rw [← map_pow] at h_mem ⊢
  rw [coe_algFormCentralRep_apply]
  simpa using mem_levelSpace.1 φ.property ⟨_, h_mem⟩

lemma centralRep_scalingGenerator_pow_eq_one {P : Parameters} (D : Data P) (w : D.piNPlaces) :
    D.centralRep (D.scalingGenerator w) ^ (D.N - 1) = 1 :=
  D.algFormCentralRep_scalingGenerator_pow w

lemma cast_N_sub_one_ne_zero {P : Parameters} (D : Data P) : (↑(D.N - 1) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.sub_ne_zero_of_lt D.N_prime.one_lt)

/-- The projection `∏ w, (1 - q_w)` on source forms, with `q_w` the average of the first
`N - 1` powers of the central action of `D.scalingGenerator w`. The factors commute because
they are images of elements of the commutative group algebra. -/
def ramifiedSourceProjection {P : Parameters} (D : Data P) : Module.End ℂ D.SourceForm :=
  D.centralRep.asAlgebraHom (∏ w : D.piNPlaces,
    (1 - cyclicAverage (.of ℂ _ (D.scalingGenerator w)) (D.N - 1)))

/-- The product `∏ w, (1 - q_w)` projects onto the common kernel of the cyclic sums. -/
private lemma ramifiedSourceProjection_isProj {P : Parameters} (D : Data P) :
    LinearMap.IsProj (⨅ w : D.piNPlaces, LinearMap.ker (∑ i ∈ range (D.N - 1),
      D.centralRep (D.scalingGenerator w) ^ i)) D.ramifiedSourceProjection := by
  classical
  let ρ := D.centralRep.asAlgebraHom
  let factor (w : D.piNPlaces) : MonoidAlgebra ℂ (unitary (𝔸f D.E)) :=
    1 - cyclicAverage (.of ℂ _ (D.scalingGenerator w)) (D.N - 1)
  let q (w : D.piNPlaces) := cyclicAverage (D.centralRep (D.scalingGenerator w)) (D.N - 1)
  have h_factor (w : D.piNPlaces) : ρ (factor w) = 1 - q w := by
    simp only [factor, q, ρ, map_sub, map_one, map_cyclicAverage,
      Representation.asAlgebraHom_of]
  have h_ker (w : D.piNPlaces) (φ : D.SourceForm) :
      q w φ = 0 ↔ (∑ i ∈ range (D.N - 1), D.centralRep (D.scalingGenerator w) ^ i) φ = 0 := by
    simp only [q, cyclicAverage, LinearMap.smul_apply, smul_eq_zero,
      inv_ne_zero D.cast_N_sub_one_ne_zero, false_or]
  constructor
  · intro ψ
    refine (Submodule.mem_iInf _).2 fun w ↦ LinearMap.mem_ker.mpr ((h_ker w _).1 ?_)
    have hq : IsIdempotentElem (q w) :=
      cyclicAverage_isIdempotentElem D.cast_N_sub_one_ne_zero
        (D.centralRep_scalingGenerator_pow_eq_one w)
    rw [ramifiedSourceProjection, prod_eq_mul_prod_compl w, map_mul, h_factor,
      ← Module.End.mul_apply, ← mul_assoc, hq.mul_one_sub_self, zero_mul, LinearMap.zero_apply]
  · intro φ hφ
    have h_fixed (s : Finset D.piNPlaces) : ρ (∏ w ∈ s, factor w) φ = φ := by
      induction s using cons_induction with
      | empty => simp only [Finset.prod_empty, map_one, Module.End.one_apply]
      | cons w s hw ih =>
        have h_zero : q w φ = 0 := (h_ker w φ).2 ((Submodule.mem_iInf _).1 hφ w)
        simp only [prod_cons, map_mul, Module.End.mul_apply, ih, h_factor,
          LinearMap.sub_apply, Module.End.one_apply, h_zero, sub_zero]
    exact h_fixed univ

/-- Reapplying the ramified source projection does not change its image vectors. -/
lemma ramifiedSourceProjection_isIdempotentElem {P : Parameters} (D : Data P) :
    IsIdempotentElem D.ramifiedSourceProjection :=
  (ramifiedSourceProjection_isProj D).isIdempotentElem

/-- The ramified source forms, cut out in the level `D.levelX 0` by the projection
`∏ w, (1 - q_w)` that kills the cyclic mean at each prime `w ∣ π`. -/
def RamifiedSourceForm {P : Parameters} (D : Data P) : Submodule ℂ D.SourceForm :=
  projectedLevelSpace (algFormRep D.columnCount (D.lastEntry 0)) (D.levelX 0) 1
    D.ramifiedSourceProjection D.ramifiedSourceProjection_isIdempotentElem

/-- The ramified source forms are exactly the vectors killed by every cyclic sum at `w ∣ π`. -/
lemma ramifiedSourceForm_eq_iInf_ker {P : Parameters} (D : Data P) :
    D.RamifiedSourceForm =
      ⨅ w : D.piNPlaces, LinearMap.ker (∑ i ∈ range (D.N - 1),
        D.centralRep (D.scalingGenerator w) ^ i) :=
  (ramifiedSourceProjection_isProj D).range

/-- The product over `w ∈ s` of the operators `1 - z_w` on source forms, where
`z_w = D.scalingGenerator w` acts through `D.centralRep`. -/
def ramifyingOp {P : Parameters} (D : Data P) (s : Finset D.piNPlaces) :
    Module.End ℂ D.SourceForm :=
  D.centralRep.asAlgebraHom (∏ w ∈ s, (1 - .of ℂ _ (D.scalingGenerator w)))

/-- For admissible data `D`, let `π = D.piN` be the integer of `E` with `π π̄ = N`, the prime `D.N`.
For each prime `w` dividing `π` the chosen scaling `z_w = D.scalingGenerator w` acts on source forms
by right translation by its scalar matrix. The ramified source forms, those whose translates by
`z_w ^ i`, `0 ≤ i < N - 1`, have sum `0` for each `w`, are the image of `D.ramifyingOp univ`, the
product of the operators `1 - z_w` over all `w` dividing `π`. -/
lemma ramifiedSourceForm_eq_range {P : Parameters} (D : Data P) :
    D.RamifiedSourceForm = (D.ramifyingOp univ).range :=
  D.ramifiedSourceForm_eq_iInf_ker.trans
    (iInf_ker_sum_pow_eq_range D.centralRep D.scalingGenerator D.cast_N_sub_one_ne_zero
      D.centralRep_scalingGenerator_pow_eq_one)

/-- If a level `K` contains the scalar matrix of the chosen scaling `z_w = D.scalingGenerator w`,
then the index in `K` of its intersection with the level `D.levelX 0` is at least `N - 1`. -/
lemma N_sub_one_le_relIndex_levelX {P : Parameters} (D : Data P) (w : D.piNPlaces)
    {K : Subgroup (Gf D.E (D.X 0))} [hK : IsLevel K]
    (h_mem : scalarFin (D.X 0) (D.scalingGenerator w) ∈ K) :
    D.N - 1 ≤ (D.levelX 0).relIndex K := by
  -- Some power `z_w ^ i` with `0 < i ≤ index` lies in `levelX 0`, and then `N - 1 ∣ i`.
  obtain ⟨i, hi_pos, hi_le, hi_mem, -⟩ := exists_pow_mem_of_relIndex_ne_zero
    (hK.isCompact.relIndex_ne_zero D.isLevel_levelX.isOpen) h_mem
  exact (Nat.le_of_dvd hi_pos
    ((D.scalarFin_scalingGenerator_pow_mem_levelX_iff w i).1 hi_mem)).trans hi_le

/-- For admissible data `D`, a source form `φ` fixed by the norm-one finite idele `z` under
`D.centralRep` is fixed by right translation by the group generated by `D.levelX 0` and the scalar
matrix `scalarFin (D.X 0) z`. -/
lemma coe_mem_levelSpace_sup_zpowers {P : Parameters} (D : Data P) {z : unitary (𝔸f D.E)}
    {φ : D.SourceForm} (hφ : D.centralRep z φ = φ) :
    φ.val ∈ levelSpace (algFormRep D.columnCount (D.lastEntry 0))
      (D.levelX 0 ⊔ zpowers (scalarFin (D.X 0) z)) := by
  let F : Gf D.E (D.X 0) → WeylIndex (D.X 0) D.columnCount → ℂ := φ.val
  have h_level : D.levelX 0 ≤ rightStabilizer F := fun k hk g ↦ by
    simpa using levelSpace_smoothFormRep_apply φ.property 1 g ⟨k, hk⟩
  have h_fixed : algFormRep D.columnCount (D.lastEntry 0) (scalarFin (D.X 0) z) φ.val = φ.val := by
    rw [← coe_centralRep_apply, hφ]
  have h_scalar : scalarFin (D.X 0) z ∈ rightStabilizer F := fun g ↦ by
    have h_apply :
        (algFormRep D.columnCount (D.lastEntry 0) (scalarFin (D.X 0) z) φ.val).val g = F g := by
      rw [h_fixed]
    simpa using h_apply
  refine mem_levelSpace.2 fun k ↦ ?_
  ext g a
  have h_eq : F (g * k) = F g := sup_le h_level (zpowers_le.2 h_scalar) k.property g
  simpa using congrFun h_eq a

/-- For admissible data `D`, let `w` be a prime of `E` dividing `π = D.piN`, where `π π̄ = N` is the
prime `D.N`. The chosen scaling `z_w = D.scalingGenerator w` acts on the space `D.SourceForm` of
source forms through `D.centralRep`, by right translation by its scalar matrix. The source forms
fixed by `z_w` form a subspace of dimension at most `1 / (N - 1)` times the dimension of all source
forms. -/
lemma finrank_ker_one_sub_scalingGenerator_le {P : Parameters} (D : Data P) (w : D.piNPlaces) :
    finrank ℂ (1 - D.centralRep (D.scalingGenerator w)).ker ≤
      (D.N - 1 : ℝ)⁻¹ * finrank ℂ D.SourceForm := by
  classical
  -- The kernel is fixed by the level `K` generated by `levelX 0` and the scalar matrix of
  -- `z_w = D.scalingGenerator w`. Both levels are free, so the dimensions differ by the factor
  -- `[K : levelX 0]`, which is at least `N - 1`.
  let K : Subgroup (Gf D.E (D.X 0)) :=
    D.levelX 0 ⊔ zpowers (scalarFin (D.X 0) (D.scalingGenerator w))
  have hK : K ≤ D.chosenLevel :=
    sup_le inf_le_left (zpowers_le.2 (D.scalarFin_scalingGenerator_mem_chosenLevel w))
  have K_level : IsLevel K :=
    ⟨hK.trans levelOf_le_stdLevel, isOpen_mono le_sup_left D.isLevel_levelX.isOpen⟩
  have index_ge : D.N - 1 ≤ (D.levelX 0).relIndex K :=
    D.N_sub_one_le_relIndex_levelX w (zpowers_le.1 le_sup_right)
  have h_ker : finrank ℂ (1 - D.centralRep (D.scalingGenerator w)).ker ≤
      finrank ℂ (levelSpace (algFormRep D.columnCount (D.lastEntry 0)) K) := by
    rw [← finrank_map_subtype_eq]
    refine finrank_mono (map_le_iff_le_comap.2 fun φ hφ ↦ ?_)
    have h_fixed : D.centralRep (D.scalingGenerator w) φ = φ :=
      (sub_eq_zero.1 (LinearMap.mem_ker.1 hφ)).symm
    exact D.coe_mem_levelSpace_sup_zpowers h_fixed
  have h_rank : Fintype.card (D.X 0) ≤ 2 * D.n D.m := by
    rw [card_X]
    exact (D.n_mono D.m.zero_le).trans (Nat.le_mul_of_pos_left _ two_pos)
  have K_free : ∀ g : Gf D.E (D.X 0), classAut stdRatPoints K g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel hK h_rank
  have h_dim : ((D.levelX 0).relIndex K : ℝ) *
      finrank ℂ (levelSpace (algFormRep D.columnCount (D.lastEntry 0)) K) =
        finrank ℂ D.SourceForm :=
    relIndex_mul_finrank_levelSpace le_sup_left K_free D.classAut_levelX_zero_eq_bot
  have N_pos : (0 : ℝ) < D.N - 1 := sub_pos.2 (Nat.one_lt_cast.2 D.N_prime.one_lt)
  have cast_index_ge : (D.N - 1 : ℝ) ≤ (D.levelX 0).relIndex K :=
    (Nat.cast_pred D.N_prime.pos).symm.trans_le (Nat.cast_le.2 index_ge)
  refine (le_inv_mul_iff₀ N_pos).2 ?_
  calc (D.N - 1 : ℝ) * finrank ℂ (1 - D.centralRep (D.scalingGenerator w)).ker
      ≤ (D.levelX 0).relIndex K *
          finrank ℂ (levelSpace (algFormRep D.columnCount (D.lastEntry 0)) K) :=
        mul_le_mul cast_index_ge (Nat.cast_le.2 h_ker) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ = finrank ℂ D.SourceForm := h_dim

/-- The kernel of a product of two endomorphisms of a finite-dimensional space has dimension at most
the sum of the dimensions of the two kernels. -/
lemma _root_.New.finrank_ker_mul_le {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (f g : End ℂ V) : finrank ℂ (f * g).ker ≤ finrank ℂ f.ker + finrank ℂ g.ker := by
  have h_rank : Module.rank ℂ (f.ker.comap g) ≤ Module.rank ℂ f.ker + Module.rank ℂ g.ker := by
    simpa only [Cardinal.lift_id] using g.lift_rank_comap_le f.ker
  simp only [← finrank_eq_rank] at h_rank
  rw [End.mul_eq_comp, LinearMap.ker_comp]
  exact_mod_cast h_rank

lemma ramifyingOp_empty {P : Parameters} (D : Data P) : D.ramifyingOp ∅ = 1 := by
  simp [ramifyingOp]

/-- Adding a prime `w ∉ s` to `s` multiplies `D.ramifyingOp s` on the left by `1 - z_w`, where
`z_w = D.scalingGenerator w` acts on source forms through `D.centralRep`. -/
lemma ramifyingOp_cons {P : Parameters} (D : Data P) (w : D.piNPlaces) {s : Finset D.piNPlaces}
    (hw : w ∉ s) :
    D.ramifyingOp (cons w s hw) = (1 - D.centralRep (D.scalingGenerator w)) * D.ramifyingOp s := by
  simp [ramifyingOp]

/-- For admissible data `D`, let `s` be a finite set of primes of `E` dividing `π = D.piN`, where
`π π̄ = N` is the prime `D.N`. For `w ∈ s` the chosen scaling `z_w = D.scalingGenerator w` acts on
the space `D.SourceForm` of source forms by right translation by its scalar matrix. The kernel of
`D.ramifyingOp s`, the product of the operators `1 - z_w` over `w ∈ s`, has dimension at most
`#s / (N - 1)` times the dimension of all source forms. -/
lemma finrank_ker_ramifyingOp_le {P : Parameters} (D : Data P) (s : Finset D.piNPlaces) :
    finrank ℂ (D.ramifyingOp s).ker ≤ #s * ((D.N - 1 : ℝ)⁻¹ * finrank ℂ D.SourceForm) := by
  induction s using cons_induction with
  | empty => simp [ramifyingOp_empty, End.one_eq_id]
  | cons w s hw ih =>
    have h_ker : finrank ℂ (D.ramifyingOp (cons w s hw)).ker ≤
        finrank ℂ (1 - D.centralRep (D.scalingGenerator w)).ker +
          finrank ℂ (D.ramifyingOp s).ker := by
      rw [D.ramifyingOp_cons w hw]
      exact finrank_ker_mul_le _ _
    calc (finrank ℂ (D.ramifyingOp (cons w s hw)).ker : ℝ)
        ≤ finrank ℂ (1 - D.centralRep (D.scalingGenerator w)).ker +
            finrank ℂ (D.ramifyingOp s).ker := by exact_mod_cast h_ker
      _ ≤ (D.N - 1 : ℝ)⁻¹ * finrank ℂ D.SourceForm +
            #s * ((D.N - 1 : ℝ)⁻¹ * finrank ℂ D.SourceForm) :=
          add_le_add (D.finrank_ker_one_sub_scalingGenerator_le w) ih
      _ = #(cons w s hw) * ((D.N - 1 : ℝ)⁻¹ * finrank ℂ D.SourceForm) := by
          rw [card_cons, Nat.cast_succ, add_one_mul, add_comm]

/-- The ramified source forms have dimension at least `1 - f / (N - 1)` times the dimension of all
source forms, where `f` is the number of infinite places of `E`. -/
lemma le_finrank_ramifiedSourceForm {P : Parameters} (D : Data P) :
    (1 - D.f / (D.N - 1 : ℝ)) * finrank ℂ D.SourceForm ≤ finrank ℂ D.RamifiedSourceForm := by
  have h_rank : (finrank ℂ D.RamifiedSourceForm + finrank ℂ (D.ramifyingOp univ).ker : ℝ) =
      finrank ℂ D.SourceForm := by
    rw [ramifiedSourceForm_eq_range, ← Nat.cast_add, LinearMap.finrank_range_add_finrank_ker]
  have h_ker : finrank ℂ (D.ramifyingOp univ).ker ≤
      D.f / (D.N - 1 : ℝ) * finrank ℂ D.SourceForm := by
    simpa [card_piNPlaces, div_eq_mul_inv, mul_assoc] using D.finrank_ker_ramifyingOp_le univ
  linarith

/-- The proportion `f / (N - 1)` is at most `b⁻⁸`, because `f ≤ b` and `b⁹ + 1 ≤ N`. -/
lemma f_div_N_sub_one_le {P : Parameters} (D : Data P) : D.f / (D.N - 1 : ℝ) ≤ (D.b ^ 8)⁻¹ := by
  have hb : 0 < D.b := HasLogBound.pos D
  have hf : D.f ≤ D.b := D.le_of_hasLogBound
  have hN : D.b ^ 9 ≤ D.N - 1 := le_sub_iff_add_le.2 D.le_of_hasLogBound
  calc D.f / (D.N - 1 : ℝ) ≤ D.b / D.b ^ 9 := by gcongr
    _ = (D.b ^ 8)⁻¹ := by field

section

variable {P : Parameters} (D : Data P)

/-- The ramified source forms `D.RamifiedSourceForm` have at least half the dimension over `ℂ` of
all source forms `D.SourceForm`: `finrank ℂ D.SourceForm ≤ 2 * finrank ℂ D.RamifiedSourceForm`. -/
lemma finrank_sourceForm_le_two_mul :
    finrank ℂ D.SourceForm ≤ 2 * finrank ℂ D.RamifiedSourceForm := by
  have h_small : D.f / (D.N - 1 : ℝ) ≤ 2⁻¹ := D.f_div_N_sub_one_le.trans D.le_of_hasLogBound
  have h_half : (1 - 2⁻¹ : ℝ) * finrank ℂ D.SourceForm ≤ finrank ℂ D.RamifiedSourceForm := by
    grw [← h_small, D.le_finrank_ramifiedSourceForm]
  rify
  linarith

end

end Data

end New

end
