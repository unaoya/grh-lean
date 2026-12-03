module

public import NumberTheory.NumberFields.Adelic.SemilocalAnalysis.LocalFactors
public import NumberTheory.NumberFields.Adelic.Adeles.IdeleModulus
public import Representations.UnitaryGroups.Adelic.UnitaryArithmetic.ComponentsAndBlockSums
public import Foundations.LinearAlgebra.General.LinearAlgebra.ValuationPairBasics

/-! # Moduli and reduction on the integral finite adeles -/

open Analysis ClassField Existence MatrixAlgebra NumberFields UnitaryGroups

@[expose] public section

noncomputable section

namespace NumberFields

open NumberField Ideal

section

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]

/-- A modulus: a nonzero ideal of O_E prime to its complex conjugate, that is, no prime w divides
it together with its conjugate w̄. -/
structure Modulus where
  /-- The ideal `𝔪` of the ring of integers of `E`. -/
  ideal : Ideal (𝓞 E)
  /-- The ideal is not zero. -/
  ne_bot : ideal ≠ ⊥
  /-- No prime `w` divides the ideal together with its complex conjugate `star w`. -/
  not_le_star (w : FinPlace E) : ideal ≤ w → ¬ideal ≤ star w

variable {E} (𝔪 : Modulus E)

namespace Modulus

/-- The residue ring O_E/𝔪 of the modulus 𝔪. -/
abbrev ResidueRing : Type _ := 𝓞 E ⧸ 𝔪.ideal

/-- The residue ring of a modulus is finite, as the ideal is nonzero. -/
instance : Fintype 𝔪.ResidueRing :=
  haveI := finiteQuotientOfFreeOfNeBot 𝔪.ideal 𝔪.ne_bot
  Fintype.ofFinite _

instance : DecidableEq 𝔪.ResidueRing := Classical.decEq _

/-- The set of finite places of E that divide 𝔪. -/
def places : Set (FinPlace E) := {w : FinPlace E | 𝔪.ideal ≤ w}

/-- Only finitely many primes divide a modulus. -/
instance : Finite 𝔪.places := by
  simpa [places, dvd_iff_le] using (finite_factors 𝔪.ne_bot).to_subtype

/-- A chosen ring homomorphism Ô → O_E/𝔪, on the integral finite adeles Ô, extending reduction on
O_E, with kernel tÔ for an integral idele t equal to 1 off 𝔪. -/
def reduction : Ô E →+* 𝔪.ResidueRing := (exists_reduction_and_idele_generator 𝔪.ne_bot).choose

open scoped Classical in
/-- A function `Ψ` of vectors modulo `𝔪`, read on finite adelic vectors `x`. Multiplying by
`idem 𝔪.places` keeps the components at the primes dividing `𝔪` and sets the others to `0`. If the
result is integral, the value is `Ψ` of its reduction modulo `𝔪`; otherwise it is `0`. -/
@[simps -isSimp]
def liftFn {n : Type*} : ((n → 𝔪.ResidueRing) → ℂ) →ₗ[ℂ] (n → 𝔸f E) → ℂ where
  toFun Ψ x :=
    if h : ∀ i : n, idem 𝔪.places * x i ∈ Ô E then
      Ψ fun i ↦ 𝔪.reduction ⟨idem 𝔪.places * x i, h i⟩
    else 0
  map_add' Ψ Ψ' := by ext x; simp [dite_add_dite]
  map_smul' c Ψ := by ext x; simp [apply_dite (c * ·)]

end Modulus

end

end NumberFields

namespace NumberFields.Modulus

open NumberField Finset RingHom Ideal Quotient Function

section

variable {E : Type _} [Field E] [NumberField E] [IsCMField E] {n : Type _} [Fintype n]
  [DecidableEq n] (𝔪 : Modulus E) (Ψ : (n → 𝔪.ResidueRing) → ℂ) (x : Ô E)

/-! ### Reduction modulo `𝔪` and the generator of its kernel -/

/-- The finite idele `t` generates the modulus `𝔪` in the integral finite adeles `Ô E`, and it is
`1` away from `𝔪`. -/
structure IsGenerator (𝔪 : Modulus E) (t : (𝔸f E)ˣ) : Prop where
  /-- The idele `t` is integral. -/
  mem : t.val ∈ Ô E
  /-- The component of `t` at a place not dividing `𝔪` is `1`. -/
  apply_of_notMem (w : FinPlace E) (hw : w ∉ 𝔪.places) : t.val w = 1
  /-- The kernel of `𝔪.reduction` consists of the multiples of `t` in `Ô E`. -/
  reduction_eq_zero_iff (x : Ô E) : 𝔪.reduction x = 0 ↔ t⁻¹.val * x ∈ Ô E
  /-- The order of `t` at every place `w` is the multiplicity of `w` in `𝔪`. -/
  valued_apply (w : FinPlace E) : Valued.v (t.val w) = .exp (-multiplicity w.asIdeal 𝔪.ideal)
  /-- For a finite adele `y`, `𝔪 y ⊆ Ô E` if and only if `t y ∈ Ô E`. -/
  forall_smul_mem_iff (y : 𝔸f E) : (∀ c ∈ 𝔪.ideal, c • y ∈ Ô E) ↔ t.val * y ∈ Ô E

/-- Every modulus `𝔪` is generated in `Ô E` by a finite idele that is `1` away from `𝔪`. -/
lemma exists_generator : ∃ t : (𝔸f E)ˣ, 𝔪.IsGenerator t := by
  obtain ⟨-, -, t, ⟨h_mem, h_one, h_ker⟩, h_order, h_smul⟩ :=
    (exists_reduction_and_idele_generator 𝔪.ne_bot).choose_spec
  exact ⟨t, h_mem, h_one, h_ker, h_order, h_smul⟩

/-- A finite idele `t` generating `𝔪` in `Ô E`, chosen from `exists_generator`. It is integral,
and equal to `1` at the places not dividing `𝔪`. The kernel of `𝔪.reduction` consists of the
multiples of `t` in `Ô E`. See `generator_mem`, `generator_apply_of_notMem`,
`reduction_eq_zero_iff_generator_inv_mul_mem` and `valued_generator`. -/
noncomputable def generator : (𝔸f E)ˣ := 𝔪.exists_generator.choose

lemma isGenerator_generator : 𝔪.IsGenerator 𝔪.generator := 𝔪.exists_generator.choose_spec

/-- The set of primes dividing a modulus is disjoint from its complex conjugate. -/
lemma isConjDisjoint_places : 𝔪.places.IsConjDisjoint :=
  Set.disjoint_left.2 𝔪.not_le_star

/-- On global integers, `𝔪.reduction` is the usual reduction `𝓞 E → 𝓞 E ⧸ 𝔪`. -/
@[simp]
lemma reduction_algebraMap (a : 𝓞 E) : 𝔪.reduction (algebraMap (𝓞 E) (Ô E) a) = a :=
  (exists_reduction_and_idele_generator 𝔪.ne_bot).choose_spec.left a

lemma reduction_surjective : Surjective 𝔪.reduction := by
  rintro ⟨a⟩
  exact ⟨algebraMap (𝓞 E) (Ô E) a, 𝔪.reduction_algebraMap a⟩

/-- For any a, b in O_E/𝔪 there is an idempotent e of O_E/𝔪 such that a and b both lie in the
principal ideal generated by (1 − e)a + eb; this is what `IsValuationPair` says for `⊤`. -/
lemma isValuationPair_residueRing : IsValuationPair (⊤ : Subring 𝔪.ResidueRing) := by
  refine 𝔪.reduction_surjective.forall₂.2 fun (a b : Ô E) ↦ ?_
  -- lift the pair to `Ô E` and reduce the idempotent `e` that patches it there; the spans in the
  -- conclusion become divisibility by `(1 - e) a + e b`
  obtain ⟨⟨e, he_mem⟩, he_idem, he_le⟩ := isValuationPair_Ô.top _ a b
  obtain ⟨ha, hb⟩ : a - e * (a - b) ∣ a ∧ a - e * (a - b) ∣ b := by simpa [dvd_def] using he_le
  refine ⟨⟨𝔪.reduction e, Subring.mem_top _⟩, by rw [← map_mul, he_idem], sup_le ?_ ?_⟩
  · simpa [dvd_def] using map_dvd 𝔪.reduction ha
  · simpa [dvd_def] using map_dvd 𝔪.reduction hb

lemma generator_mem : 𝔪.generator.val ∈ Ô E := 𝔪.isGenerator_generator.mem

lemma generator_apply_of_notMem {w : FinPlace E} (hw : w ∉ 𝔪.places) : 𝔪.generator.val w = 1 :=
  𝔪.isGenerator_generator.apply_of_notMem w hw

lemma reduction_eq_zero_iff_generator_inv_mul_mem (x : Ô E) :
    𝔪.reduction x = 0 ↔ 𝔪.generator⁻¹.val * x ∈ Ô E :=
  𝔪.isGenerator_generator.reduction_eq_zero_iff x

/-- The idele `t = 𝔪.generator` is integral, has component `1` at every place not dividing `𝔪`,
and an element `x` of `Ô E` reduces to `0` modulo `𝔪` exactly when `t⁻¹ x` is integral. -/
lemma generator_spec :
    𝔪.generator.val ∈ Ô E ∧ (∀ w : FinPlace E, w ∉ 𝔪.places → 𝔪.generator.val w = 1) ∧
    ∀ x : Ô E, 𝔪.reduction x = 0 ↔ 𝔪.generator⁻¹.val * x ∈ Ô E :=
  ⟨𝔪.generator_mem, fun _ ↦ 𝔪.generator_apply_of_notMem,
    𝔪.reduction_eq_zero_iff_generator_inv_mul_mem⟩

/-- The idele `t = 𝔪.generator` has order equal to the multiplicity of `w` in `𝔪` at every finite
place `w`. -/
lemma valued_generator (w : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) :
    Valued.v (𝔪.generator.val w) = .exp (-multiplicity w.asIdeal 𝔪.ideal) :=
  𝔪.isGenerator_generator.valued_apply w

/-- An element of `Ô E` reduces to `0` modulo `𝔪` exactly when it lies in the ideal of `Ô E`
generated by `𝔪`. -/
lemma reduction_eq_zero_iff {z : Ô E} :
    𝔪.reduction z = 0 ↔ z ∈ 𝔪.ideal.map (algebraMap (𝓞 E) (Ô E)) :=
  (exists_reduction_and_idele_generator 𝔪.ne_bot).choose_spec.right.left

/-- Two elements of `Ô E` with the same components at the primes dividing `𝔪` have the same
reduction modulo `𝔪`. -/
lemma reduction_congr {x y : Ô E} (hxy : ∀ w : FinPlace E, w ∈ 𝔪.places → x.val w = y.val w) :
    𝔪.reduction x = 𝔪.reduction y := by
  -- `x - y` vanishes on `𝔪.places` and `𝔪.generator` is `1` elsewhere, so `𝔪.generator` divides
  -- `x - y` in `Ô E`.
  have h_eq : (x - y : 𝔸f E) = 𝔪.generator * (idem 𝔪.placesᶜ * (x - y : 𝔸f E)) := by
    ext w
    by_cases hw : w ∈ 𝔪.places <;> simp [hw, hxy, generator_apply_of_notMem]
  rw [← sub_eq_zero, ← map_sub, reduction_eq_zero_iff_generator_inv_mul_mem,
    AddSubgroupClass.coe_sub, h_eq, Units.inv_mul_cancel_left]
  exact mul_mem (idem_mem_Ô _) (sub_mem x.2 y.2)

/-- Setting the components outside the primes dividing `𝔪` to `0` does not change the reduction
modulo `𝔪`. -/
lemma reduction_idem_mul :
    𝔪.reduction (⟨idem 𝔪.places, idem_mem_Ô 𝔪.places⟩ * x) = 𝔪.reduction x :=
  𝔪.reduction_congr fun w hw ↦ by simp [hw]

/-! ### Lifting functions modulo `𝔪` -/

/-- Let `f` and `g` be ring homomorphisms to `S` from `𝓞 E ⧸ 𝔪` and from `Ô E`. If they agree on
every global integer, then `f (𝔪.reduction x) = g x` for every `x` in `Ô E`. -/
lemma apply_reduction_eq_of_algebraMap {S : Type*} [CommRing S] {f : 𝔪.ResidueRing →+* S}
    {g : Ô E →+* S} (h_agree : ∀ a : 𝓞 E, f a = g (algebraMap (𝓞 E) (Ô E) a)) :
    f (𝔪.reduction x) = g x := by
  -- `x` is congruent to a global integer modulo a nonzero `d` in `𝔪`, and both maps kill `d`
  obtain ⟨d, hd_mem, hd₀⟩ := 𝔪.ideal.ne_bot_iff.1 𝔪.ne_bot
  obtain ⟨a, c, hc⟩ : ∃ (a : 𝓞 E) (c : Ô E),
      algebraMap (𝓞 E) (Ô E) a - x = algebraMap (𝓞 E) (Ô E) d * c :=
    exists_dvd_algebraMap_sub hd₀ x
  have hfd : f (d : 𝔪.ResidueRing) = 0 := by simp [eq_zero_iff_mem.2 hd_mem]
  rw [← sub_eq_iff_comm.1 hc]
  simp [← h_agree, hfd]

/-- If `𝔪` divides `𝔫`, reduction modulo `𝔫` followed by `𝔫.ResidueRing → 𝔪.ResidueRing` is
reduction modulo `𝔪`. -/
@[simp]
lemma factor_reduction {𝔫 : Modulus E} (h_le : 𝔫.ideal ≤ 𝔪.ideal) :
    factor h_le (reduction 𝔫 x) = 𝔪.reduction x :=
  𝔫.apply_reduction_eq_of_algebraMap x fun a ↦ by rw [factor_mk, reduction_algebraMap]

end

end NumberFields.Modulus

end
