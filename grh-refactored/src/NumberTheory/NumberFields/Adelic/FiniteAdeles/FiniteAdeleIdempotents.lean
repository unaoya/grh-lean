module

public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleCompletions
public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleTopology
public import NumberTheory.NumberFields.General.Algebra.AdicCompletion

/-!
# Finite adele idempotents and integral units

A set of places determines an idempotent with component one at those places and zero elsewhere.
Integral units are characterised by their valuations, and CM conjugation permutes the idempotents.

## Relation to the literature

Known; see J. W. S. Cassels, *Global Fields*, in Cassels–Fröhlich, *Algebraic Number Theory*
(1967), ch. II, §§14–16, and A. Weil, *Basic Number Theory*, ch. IV.
-/

@[expose] public section

noncomputable section

/-!
## Idempotents of sets of places and units of the integral adeles

* `NumberFields.idem`: the idempotent of a set of places; `NumberFields.isUnit_Ô`: a unit of the integral adeles is
  an element with valuation `1` at every place.
* For a CM field, complex conjugation `star` acts on places and on adeles (through `NumberFields.conjLoc`).
  It carries the valuation at a place to that at the conjugate place, keeps the order of the residue
  field and permutes the idempotents (`NumberFields.v_star_apply`, `NumberFields.q_star`, `NumberFields.star_idem`).
-/

section AdeleIdempotent

open NumberField RestrictedProduct Valued StarSubsemiring Ideal

namespace NumberFields

variable {E : Type*} [Field E] [NumberField E] (S : Set (FinPlace E)) (x y : 𝔸f E) (w : FinPlace E)

/-! ### Components of finite adeles -/

@[simp]
lemma finAdele_add_apply : (x + y) w = x w + y w := rfl

@[simp]
lemma finAdele_sub_apply : (x - y) w = x w - y w := rfl

@[simp]
lemma finAdele_neg_apply : (-x) w = -x w := rfl

@[simp]
lemma finAdele_one_apply : (1 : 𝔸f E) w = 1 := rfl

@[simp]
lemma finAdele_pow_apply (k : ℕ) : (x ^ k) w = x w ^ k := rfl

@[simp]
lemma finAdele_natCast_apply (k : ℕ) : (k : 𝔸f E) w = k := rfl

@[simp]
lemma finAdele_zero_apply : (0 : 𝔸f E) w = 0 := rfl

/-- The component of the inverse of a finite idele is the inverse of its component, which is
nonzero. -/
lemma idele_inv_apply_and_ne_zero (x : (𝔸f E)ˣ) : x⁻¹.val w = (x.val w)⁻¹ ∧ x.val w ≠ 0 := by
  simp [← evalAt_apply, (x.isUnit.map (evalAt w)).ne_zero]

/-! ### Idempotents, reduction and units -/

open scoped Classical in
/-- The finite adele with component 1 at the places in S and 0 at the other places. -/
noncomputable def idem : 𝔸f E := ⟨fun w ↦ if w ∈ S then 1 else 0, by simp [ite_mem]⟩

/-- Reduction at `w` of integral finite adeles extends reduction of algebraic integers
modulo `w`. -/
@[simp]
lemma reduceAt_algebraMap (x : 𝓞 E) :
    reduceAt w (algebraMap (𝓞 E) (Ô E) x) = algebraMap (𝓞 E) (ResField w) x := rfl

open scoped Classical in
@[local simp]
lemma idem_apply : idem S w = if w ∈ S then 1 else 0 := rfl

/-- The adele `idem S`, with components 1 and 0, is integral at every finite place. -/
@[simp]
lemma idem_mem_Ô : idem S ∈ Ô E := by aesop_cat

open scoped Classical in
/-- The integral adele `idem S`, with component 1 on the set of places `S` and 0 elsewhere, is sent
by `reduceAt w`, reduction to the residue field at `w`, to 1 if `w` is in `S` and to 0 otherwise. -/
@[simp]
lemma reduceAt_idem : reduceAt w ⟨idem S, idem_mem_Ô S⟩ = if w ∈ S then 1 else 0 := by
  -- the component of `idem S` at `w` is `1` or `0` before reduction
  change IsLocalRing.residue (LocInt w) ⟨idem S w, mem_Ô.1 (idem_mem_Ô S) w⟩ = _
  have h_comp : (⟨idem S w, mem_Ô.1 (idem_mem_Ô S) w⟩ : LocInt w) = if w ∈ S then 1 else 0 :=
    Subtype.ext (by simp [apply_ite Subtype.val])
  rw [h_comp, apply_ite (IsLocalRing.residue (LocInt w)), map_one, map_zero]

lemma idem_mul_self : idem S * idem S = idem S := by aesop

lemma idem_compl : idem Sᶜ = 1 - idem S := by aesop

/-- For a finitely supported family of integers `d` on the finite places of `E` there is a finite
idele (a unit of the finite adeles `𝔸f E`) whose component at each place `w` is the chosen
uniformiser `uniformizer w` of the completion at `w` to the power `-d w`. -/
lemma exists_idele_eq_uniformizer_zpow (d : FinPlace E → ℤ) (hd : d.HasFiniteSupport) :
    ∃ x : (𝔸f E)ˣ, ∀ w : FinPlace E, x.val w = ↑((uniformizer w)⁻¹ ^ d w) := by
  let t (w : FinPlace E) : (LocField w)ˣ := (uniformizer w)⁻¹ ^ d w
  -- Outside the support of `d` the component `t w` is `1`, a unit of the local integers.
  have h_unit : ∀ᶠ w : FinPlace E in .cofinite, t w ∈ (Submonoid.ofClass (LocInt w)).units := by
    filter_upwards [hd.compl_mem_cofinite] with w hw
    simp only [t, Function.notMem_support.1 hw, zpow_zero, one_mem]
  exact ⟨mkUnit t h_unit, fun _ ↦ rfl⟩

variable {S x w}

@[simp]
lemma idem_of_mem (hw : w ∈ S) : idem S w = 1 := ite_eq_left hw

@[simp]
lemma idem_of_notMem (hw : w ∉ S) : idem S w = 0 := ite_eq_right hw

/-- The product `idem S * x` is an integral finite adele if and only if `x` is integral at every
place in `S`. -/
lemma idem_mul_mem_Ô : idem S * x ∈ Ô E ↔ ∀ w ∈ S, v (x w) ≤ 1 := by
  refine mem_Ô.trans (forall_congr' fun w ↦ ?_)
  by_cases hw : w ∈ S <;> simp [hw]

/-- The reduction at `w` of an integral finite adele vanishes if and only if its component at `w`
has valuation less than 1. -/
@[simp]
lemma reduceAt_eq_zero {x : Ô E} : reduceAt w x = 0 ↔ v (x.val w) < 1 := by
  have h_residue : reduceAt w x = 0 ↔ v (x.val w - 0) < 1 := residue_eq_iff_valuation_sub_lt_one
  rwa [sub_zero] at h_residue

/-- An element `x` of `Ô E`, the ring of finite adeles integral at every finite place, is a unit of
`Ô E` if and only if its component has valuation 1 at every finite place. -/
@[simp]
lemma isUnit_Ô {x : Ô E} :
    IsUnit x ↔ ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 E), v (x.val w) = 1 := by
  calc IsUnit x
    _ ↔ ∃ y ∈ Ô E, 1 = x.val * y := by simp [isUnit_iff_dvd_one, dvd_def, Subtype.ext_iff]
    _ ↔ ∀ w : FinPlace E, 1 ≤ v (x.val w) := by simp [exists_eq_mul_iff_v_le]
    _ ↔ ∀ w : FinPlace E, v (x.val w) = 1 := by simp [le_antisymm_iff, mem_Ô.1 x.property]

variable [IsCMField E] (x : 𝔸f E) (w : FinPlace E)

noncomputable instance : StarRing (Ô E) := starRing ⟨_, star_mem_Ô⟩

/-! ### Complex conjugation -/

@[simp, norm_cast]
lemma coe_star_Ô (x : Ô E) : (star x : Ô E) = star x.val := rfl

/-- The valuation of a conjugate adele at a place is that of the adele at the conjugate place. -/
lemma v_star_apply : v (star x w) = v (x (star w)) := by simp

/-- Conjugate places have residue fields of the same order. -/
@[simp]
lemma q_star : (star w).q = w.q :=
  -- conjugation of `𝓞 E` induces a bijection of the quotients by the two prime ideals
  Nat.card_eq_of_bijective _ ⟨quotientMap_injective, quotientMap_surjective starRingAut.surjective⟩

/-- Complex conjugation carries the idempotent of a set of places to that of its conjugate. -/
lemma star_idem (S : Set (FinPlace E)) : star (idem S : 𝔸f E) = idem (star ⁻¹' S) := by aesop

/-- If `w` is the conjugate of the place `u`, complex conjugation carries the adele supported at
`u` with component `x` to the adele supported at `w` with component the conjugate of `x`. -/
lemma star_singleAdele {u w : FinPlace E} (huw : star u = w) (x : LocField u) :
    star (singleAdele u x) = singleAdele w (conjLoc huw x) := by
  -- Write `u` as `star w` and compare components.
  obtain rfl : star w = u := by rw [← huw, star_star]
  ext v
  obtain rfl | hv := eq_or_ne v w
  · simp
  · simp [hv, star_injective.ne hv]

end NumberFields

end AdeleIdempotent

end
