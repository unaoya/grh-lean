module

public import NumberTheory.ClassField.Global.NormTheorems
public import NumberTheory.ClassField.Global.IdelicPowerIndices
public import NumberTheory.ClassField.Global.LocalCharacterApproximation

/-!
# Kummer characters and power classes of finite ideles

Kummer theory constructs characters from invariant units. The characters of S-units detect
the quotient by principal ideles and the prescribed local powers.

## Relation to the literature

Known; see `NumberTheory.ClassField.Global.AlbertBrauerHasseNoether` for sources.
-/

open NumberFields

@[expose] public section

namespace ClassField

open NumberField QuotientGroup Subgroup Set QZChar Cohomology Function QZ DiscreteUnits

attribute [local instance low] Fintype.ofFinite

section Kummer

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] {n : ℕ} [NeZero n]
  [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]

variable (K) in
include K in
omit [NumberField K] in
/-- Let `Γ` be the Galois group of `Ω/K`, where `Ω` is the fixed algebraic closure of `ℚ`, and let
`Γ` fix the `n`-th roots of unity. Let `ζ` be the root of unity of order `n` chosen in
`NumberFields.rootPowHom`. There is an additive map `κ` from the invariants of `Ωˣ` to the characters
`Γ → ℤ/n` such that `ζ ^ κ x g = g a / a` whenever `a ^ n = x` (written additively in
`NumberFields.DiscreteUnits Ω`). -/
lemma exists_kummer_hom (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1) :
    ∃ κ : (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants →+
        Z1 (Representation.trivial ℤ Γ (ZMod n)),
      ∀ (x : (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants) (a : DiscreteUnits Ω),
        n • a = ↑x → ∀ g : Γ, (rootPowHom Ω n).val ((κ x).val g) = unitsRep g a - a := by
  -- For each invariant `x`, choose an `n`-th root `root x` and the Kummer cocycle `κ₀ x`.
  choose root κ₀ h_root_pow h_kummer using exists_kummer_cocycle (K := K) h_fix
  -- `κ₀ x` may be computed from any root of `x`, and `root x + root y` is a root of `x + y`; so
  -- `κ₀` is additive.
  refine ⟨AddMonoidHom.mk' κ₀ fun x y ↦ ?_, h_kummer⟩
  have h_sum : n • (root x + root y) = ↑(x + y) := by simp [h_root_pow]
  ext g
  apply rootPowHom_injective
  calc (rootPowHom Ω n).val ((κ₀ (x + y)).val g)
      = unitsRep g (root x + root y) - (root x + root y) :=
        h_kummer (x + y) (root x + root y) h_sum g
    _ = (rootPowHom Ω n).val ((κ₀ x + κ₀ y).val g) := by
        simp [add_sub_add_comm, h_kummer x _ (h_root_pow x), h_kummer y _ (h_root_pow y)]

variable (K) in
/-- The Kummer map, when `Γ` fixes the `n`-th roots of unity. It sends an invariant `x` of `Ωˣ` to
the character `κ x : Γ → ℤ/n` with `ζ ^ κ x g = g a / a` for every `a` with `a ^ n = x`, where `ζ`
is the root of unity of order `n` chosen in `NumberFields.rootPowHom` (`ClassField.rootPowHom_kummerChar`). -/
noncomputable def kummerChar (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1) :
    (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants →+
      Z1 (Representation.trivial ℤ Γ (ZMod n)) :=
  (exists_kummer_hom K h_fix).choose

omit [NumberField K] in
/-- The defining property of the Kummer character `κ = kummerChar K h_fix`: if `a ^ n = x`, then
`ζ ^ κ x g = g a / a`, where `ζ` is the root of unity of order `n` chosen in `NumberFields.rootPowHom`
(written additively in `NumberFields.DiscreteUnits Ω`). -/
lemma rootPowHom_kummerChar (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1)
    (x : (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants)
    (a : DiscreteUnits Ω) (ha : n • a = ↑x) (g : Γ) :
    (rootPowHom Ω n).val ((kummerChar K h_fix x).val g) = unitsRep g a - a :=
  (exists_kummer_hom K h_fix).choose_spec x a ha g

omit [NumberField K] in
/-- The Kummer character of `x` vanishes at `g` exactly when `g` fixes an `n`-th root of `x`. -/
lemma kummerChar_apply_eq_zero_iff (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1)
    (x : (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants) {a : DiscreteUnits Ω}
    (ha : n • a = ↑x) (g : Γ) : (kummerChar K h_fix x).val g = 0 ↔ unitsRep g a = a := by
  rw [← (rootPowHom_injective (n := n)).eq_iff, rootPowHom_kummerChar h_fix x a ha, map_zero,
    sub_eq_zero]

omit [NumberField K] [NeZero n] in
/-- Let `x ∈ Kˣ` and let `r` be an `n`-th root of `x` in `Ωˣ` (both written additively). Then
`r ^ n = x` in `Ω`. -/
private lemma val_pow_eq_algebraMap_of_nsmul_eq_ofBase {x : Kˣ} {r : DiscreteUnits Ω}
    (hr : n • r = (ofBase Γ Ω (Additive.ofMul x)).val) :
    (r.toMul : Ω) ^ n = algebraMap K Ω x := by
  simpa [toMul_nsmul] using congrArg (fun z : DiscreteUnits Ω ↦ (z.toMul : Ω)) hr

/-- Let `Γ` fix the `n`-th roots of unity, and let `v` be a finite place of `K` at which `n` is a
unit. If `x ∈ Kˣ` is a unit at `v`, its Kummer character vanishes on the inertia group at the
chosen place `placeOver v` of `Ω` over `v`: inertia fixes an `n`-th root of `x`. -/
private lemma kummerChar_ofBase_apply_eq_zero_of_mem_inertiaGroup
    (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1) {v : FinPlace K}
    (hn_unit : (n : 𝓞 K) ∉ v.asIdeal) {x : Kˣ} (hx_unit : v.valuation K (x : K) = 1) {g : Γ}
    (hg : g ∈ inertiaGroup Γ (placeOver v)) :
    (kummerChar K h_fix (ofBase Γ Ω (Additive.ofMul x))).val g = 0 := by
  obtain ⟨r, hr⟩ : ∃ r : DiscreteUnits Ω, n • r = (ofBase Γ Ω (Additive.ofMul x)).val :=
    exists_nsmul _ (NeZero.ne n)
  have h_place : IsPlaceOver (placeOver v) v := v.isPlaceOver_placeOver
  rw [kummerChar_apply_eq_zero_iff h_fix _ hr g, DiscreteUnits.ext_iff, val_unitsRep]
  exact inertia_fixes_root_of_unit hg (h_place.valuation_natCast_eq_one_iff.mpr hn_unit)
    (val_pow_eq_algebraMap_of_nsmul_eq_ofBase hr) (h_place.valuationVia_eq_one_iff.mpr hx_unit)
    (smul_algebraMap g (x : K))

/-- Let `S` be a set of finite places of `K` and `u` an `S`-unit (an element of `Kˣ` that is a unit
at each place outside `S`). A `Γ`-invariant `n`-th root `y` of `u` in `Ωˣ` (both written
additively) comes from an `S`-unit `x` with `x ^ n = u`. -/
private lemma exists_unit_pow_eq_of_nsmul_eq_ofBase {S : Set (FinPlace K)} {u : S.unit K}
    {y : (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants}
    (hy : n • y = ofBase Γ Ω (Additive.ofMul (u : Kˣ))) :
    ∃ x : S.unit K, ofBase Γ Ω (Additive.ofMul (x : Kˣ)) = y ∧ x ^ n = u := by
  -- `y` comes from some `x ∈ Kˣ`, and `x ^ n = u` as `ofBase` is injective.
  obtain ⟨x, rfl⟩ : ∃ x : Additive Kˣ, ofBase Γ Ω x = y :=
    (ofBase_bijective (K := K) Γ).surjective y
  have h_nsmul : n • x = Additive.ofMul (u : Kˣ) :=
    (ofBase_bijective (K := K) Γ).injective ((map_nsmul (ofBase Γ Ω) n x).trans hy)
  have hx_pow : x.toMul ^ n = (u : Kˣ) := by rw [← toMul_nsmul, h_nsmul, toMul_ofMul]
  -- `x` is a unit outside `S`, as its `n`-th power is.
  have hx_unit (v : FinPlace K) (hv : v ∉ S) : v.valuation K (x.toMul : K) = 1 := by
    simpa [← hx_pow, NeZero.ne n] using S.unit_valuation_eq_one K u hv
  exact ⟨⟨x.toMul, hx_unit⟩, rfl, Subtype.ext hx_pow⟩

/-- Let `Γ`, the Galois group of `Ω/K` for the fixed algebraic closure `Ω` of `ℚ`, fix the `n`-th
roots of unity, and let `S` be a set of finite places of `K`. Then `n` divides the number of `n`-th
roots of unity among the `S`-units. -/
private lemma dvd_natCard_ker_powMonoidHom_of_cyclotomicCharMod_eq_one
    (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1) (S : Set (FinPlace K)) :
    n ∣ Nat.card (powMonoidHom n : S.unit K →* S.unit K).ker := by
  -- The root of unity `ζ` of order `n` chosen in `rootPowHom` is `Γ`-invariant, so it is an
  -- `S`-unit `x` with `x ^ n = 1`. The order of the group of such `x` kills `x`, hence `ζ`.
  set ζ : DiscreteUnits Ω := (rootPowHom Ω n).val 1
  have hζ : IsPrimitiveRoot ζ.toMul n := isPrimitiveRoot_rootPowHom_one Ω n
  have hζ_nsmul : n • ζ = 0 := ((rootPowHom Ω n).property.right ζ).mp ⟨1, rfl⟩
  have hζ_inv : ζ ∈ (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants :=
    (Representation.mem_invariants _ ζ).mpr fun g ↦
      cyclotomicCharMod_eq_one_iff.mp (h_fix g) ζ hζ_nsmul
  have hζ_root : n • (⟨ζ, hζ_inv⟩ : (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants) =
      ofBase Γ Ω (Additive.ofMul ((1 : S.unit K) : Kˣ)) :=
    Subtype.ext (by simp [hζ_nsmul])
  obtain ⟨x, hx_eq, hx_pow⟩ := exists_unit_pow_eq_of_nsmul_eq_ofBase hζ_root
  set c : ℕ := Nat.card (powMonoidHom n : S.unit K →* S.unit K).ker
  have hx_ker : x ∈ (powMonoidHom n : S.unit K →* S.unit K).ker := MonoidHom.mem_ker.mpr hx_pow
  have hx_card : ((x : Kˣ) : K) ^ c = 1 := by
    simpa [c] using congrArg (fun z ↦ (((z.val : S.unit K) : Kˣ) : K))
      (pow_card_eq_one' (x := (⟨x, hx_ker⟩ : (powMonoidHom n : S.unit K →* S.unit K).ker)))
  have hζ_val : (ζ.toMul : Ω) = algebraMap K Ω ((x : Kˣ) : K) := by
    simpa using congrArg (fun z ↦ ((Subtype.val z).toMul : Ω)) hx_eq.symm
  refine hζ.dvd_of_pow_eq_one c (Units.ext ?_)
  rw [Units.val_pow_eq_pow_val, hζ_val, ← map_pow, hx_card, map_one, Units.val_one]

/-- Let `Γ`, the Galois group of `Ω/K` for the algebraic closure `Ω` of `ℚ`, fix the `n`-th roots of
unity and let `S` be a set of finite places of `K`. An `S`-unit `u` whose Kummer character vanishes
is the `n`-th power of an `S`-unit: `Γ` fixes an `n`-th root of `u`, which therefore lies in `K`. -/
private lemma mem_range_powMonoidHom_of_kummerChar_eq_zero
    (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1) {S : Set (FinPlace K)} {u : S.unit K}
    (hu : ∀ g : Γ, (kummerChar K h_fix (ofBase Γ Ω (Additive.ofMul (u : Kˣ)))).val g = 0) :
    u ∈ (powMonoidHom n : S.unit K →* S.unit K).range := by
  obtain ⟨r, hr⟩ : ∃ r : DiscreteUnits Ω, n • r = (ofBase Γ Ω (Additive.ofMul (u : Kˣ))).val :=
    exists_nsmul _ (NeZero.ne n)
  have hr_inv : r ∈ (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants :=
    (Representation.mem_invariants _ r).mpr fun g ↦
      (kummerChar_apply_eq_zero_iff h_fix _ hr g).mp (hu g)
  obtain ⟨x, -, hx_pow : x ^ n = u⟩ :=
    exists_unit_pow_eq_of_nsmul_eq_ofBase (y := ⟨r, hr_inv⟩) (Subtype.ext hr)
  exact ⟨x, hx_pow⟩

/-- Let `K` be totally complex and let `Γ`, the Galois group of `Ω/K` for the algebraic closure `Ω`
of `ℚ`, fix the `n`-th roots of unity. Let `S` be a set of finite places of `K` that contains the
places above `n`, such that `Kˣ` and the ideles that are units outside `S` generate the finite
ideles. An `S`-unit that is an `n`-th power at each place of `S` is the `n`-th power of an
`S`-unit. -/
private lemma subgroupOf_comap_idelesPowAt_le_range_powMonoidHom
    (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1) [IsTotallyComplex K] {S : Set (FinPlace K)}
    (h_gen : principalIdele.range ⊔ idelesUnitOff S = ⊤)
    (hS : ∀ v : FinPlace K, ↑n ∈ v.asIdeal → v ∈ S) :
    ((idelesPowAt S n).comap principalIdele).subgroupOf (S.unit K) ≤
      (powMonoidHom n : S.unit K →* S.unit K).range := by
  -- The Kummer character of `u` vanishes on the decomposition groups at `S`, where `u` is an
  -- `n`-th power, on the inertia groups off `S` and on the complex conjugations (there are none).
  intro u hu
  set κu : Z1 (Representation.trivial ℤ Γ (ZMod n)) :=
    kummerChar K h_fix (ofBase Γ Ω (Additive.ofMul (u : Kˣ)))
  obtain ⟨r, hr⟩ : ∃ r : DiscreteUnits Ω, n • r = (ofBase Γ Ω (Additive.ofMul (u : Kˣ))).val :=
    exists_nsmul _ (NeZero.ne n)
  have h_decomp (v : FinPlace K) (hv : v ∈ S) (g : Γ) (hg : g ∈ decompGroup Γ (placeOver v)) :
      κu.val g = 0 := by
    have hu_pow : ideleAt v (principalIdele (u : Kˣ)) ∈ (powMonoidHom n).range :=
      mem_iInf.mp hu ⟨v, hv⟩
    refine (kummerChar_apply_eq_zero_iff h_fix _ hr g).mpr (DiscreteUnits.ext ?_)
    rw [val_unitsRep]
    exact v.isPlaceOver_placeOver.smul_root_eq_of_local_pow hu_pow
      (val_pow_eq_algebraMap_of_nsmul_eq_ofBase hr) g hg (h_fix g)
  have h_conj (c : Γ) (hc : IsComplexConj c) : κu.val c = 0 :=
    (hc.false_of_isTotallyComplex (K := K)).elim
  have h_inertia (v : FinPlace K) (hv : v ∉ S) (g : Γ) (hg : g ∈ inertiaGroup Γ (placeOver v)) :
      κu.val g = 0 :=
    kummerChar_ofBase_apply_eq_zero_of_mem_inertiaGroup h_fix (mt (hS v) hv)
      (S.unit_valuation_eq_one K u hv) hg
  exact mem_range_powMonoidHom_of_kummerChar_eq_zero h_fix
    (eq_zero_of_unramified_off S h_gen κu h_conj h_decomp h_inertia)

/-- Let `K` be totally complex, and let `Γ`, the Galois group of `Ω/K` for the algebraic closure `Ω`
of `ℚ`, fix the `n`-th roots of unity, so that the Kummer map `κ = kummerChar K h_fix` is defined.
Let `S` be a finite set of finite places of `K` that contains the places above `n`, such that `Kˣ`
and the ideles that are units outside `S` generate the finite ideles. Let `a` be a finite idele
whose Artin symbol is killed by `κ u` for every `S`-unit `u` (an element of `Kˣ` that is a unit at
each place outside `S`); here `κ u` is `κ (ofBase Γ Ω u)`, a map `Γ → ℤ/n`, read in `ℚ/ℤ` and lifted
to `Γ^ab`. Then `a` is a principal idele times an idele that is an `n`-th power at each place of `S`
and a unit elsewhere. -/
lemma mem_sup_of_kummerChar_artinMap_eq_one (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1)
    [IsTotallyComplex K] {S : Set (FinPlace K)}
    (hS_fin : S.Finite) (h_gen : principalIdele.range ⊔ idelesUnitOff S = ⊤)
    (hS : ∀ v : FinPlace K, ↑n ∈ v.asIdeal → v ∈ S) (a : (𝔸f K)ˣ)
    (ha : ∀ u : S.unit K,
      abelianLift (ofZModCocycle n (kummerChar K h_fix (ofBase Γ Ω (Additive.ofMul u.val))))
        (artinMap Γ a) = 1) :
    a ∈ principalIdele.range ⊔ idelesPowAt S n ⊓ idelesUnitOff S := by
  -- Let `E` be the `S`-units and `G₀` the subgroup in the conclusion. The map `u ↦ κ u ∘ artinMap`
  -- embeds `E / E ^ n` into the characters of the quotient by `G₀`; counting shows that it is
  -- onto, so an idele killed by all `κ u` is killed by all characters of the quotient.
  let κ (u : S.unit K) : Z1 (Representation.trivial ℤ Γ (ZMod n)) :=
    kummerChar K h_fix (ofBase Γ Ω (Additive.ofMul (u : Kˣ)))
  set G₀ : Subgroup (𝔸f K)ˣ := principalIdele.range ⊔ idelesPowAt S n ⊓ idelesUnitOff S
  let En : Subgroup (S.unit K) := (powMonoidHom n : S.unit K →* S.unit K).range
  have h_loc : ((idelesPowAt S n).comap principalIdele).subgroupOf (S.unit K) ≤ En :=
    subgroupOf_comap_idelesPowAt_le_range_powMonoidHom h_fix h_gen hS
  obtain ⟨hG₀, h_le⟩ : G₀.index ≠ 0 ∧ G₀.index ≤ En.index :=
    index_sup_idelesPowAt_le hS_fin h_gen h_loc
      (dvd_natCard_ker_powMonoidHom_of_cyclotomicCharMod_eq_one h_fix S)
  have hG₀_fin : G₀.FiniteIndex := ⟨hG₀⟩
  -- `κ u ∘ artinMap` kills `G₀`: there are no complex conjugations, `n` kills `κ u`, and `κ u` is
  -- unramified off `S`, where `n` and `u` are units.
  have h_kills (u : S.unit K) :
      G₀ ≤ (abelianLift (ofZModCocycle n (κ u))).ker.comap (artinMap Γ) := by
    refine sup_le_ker_abelianLift_artinMap S n _ (fun c hc ↦ ?_) (fun v _ g _ ↦ ?_)
      fun v hv g hg ↦ ?_
    · exact (hc.false_of_isTotallyComplex (K := K)).elim
    · simp [← map_nsmul, ZMod.natCast_self]
    · have h_unram : (κ u).val g = 0 := kummerChar_ofBase_apply_eq_zero_of_mem_inertiaGroup h_fix
        (mt (hS v) hv) (S.unit_valuation_eq_one K u hv) hg
      simp [h_unram]
  -- `f` sends the class of `u` to `κ u ∘ artinMap`; it is injective as `artinMap` is onto.
  let f (q : S.unit K ⧸ En) : Additive ((𝔸f K)ˣ ⧸ G₀) →+ QZ :=
    (lift G₀ ((abelianLift (ofZModCocycle n (κ q.out))).comp (artinMap Γ))
      (h_kills q.out)).toAdditiveLeft
  have hf_inj : Injective f := by
    intro p q hpq
    refine Quotient.out_equiv_out.mp
      (leftRel_apply.mpr (mem_range_powMonoidHom_of_kummerChar_eq_zero h_fix fun g ↦ ?_))
    obtain ⟨y, hy⟩ : ∃ y : (𝔸f K)ˣ, artinMap Γ y = g := artinMap_surjective Γ g
    have h_val_eq : (κ p.out).val g = (κ q.out).val g := by
      simpa [f, hy, ofZMod_injective.eq_iff] using DFunLike.congr_fun hpq (.ofMul y)
    calc (κ (p.out⁻¹ * q.out)).val g = -(κ p.out).val g + (κ q.out).val g := by simp [κ]
      _ = 0 := by rw [h_val_eq, neg_add_cancel]
  -- The quotient by `G₀` has `G₀.index ≤ En.index` characters, so `f` is onto.
  have hf_surj : Surjective f :=
    (hf_inj.bijective_of_nat_card_le ((card_hom_QZ _).le.trans h_le)).surjective
  -- So every character of the quotient by `G₀` is some `f q`, and kills the class of `a` by `ha`.
  have h_all : ∀ χ : Additive ((𝔸f K)ˣ ⧸ G₀) →+ QZ, χ (.ofMul (a : (𝔸f K)ˣ ⧸ G₀)) = 0 :=
    hf_surj.forall.mpr fun q ↦ ha q.out
  exact (eq_one_iff a).mp (eq_zero_of_forall_hom_eq_zero h_all)

end Kummer

end ClassField
