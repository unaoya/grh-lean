module

public import NumberTheory.ClassField.Global.NormTheorems
public import NumberTheory.ClassField.Global.IdelicPowerIndices

/-!
# Class field characters with prescribed local behaviour

Restrictions of a Galois character at decomposition and inertia groups determine which
ideles it kills. An index bound compares those ideles with principal ideles and powers of S-units.

## Relation to the literature

Known; see `NumberTheory.ClassField.Global.AlbertBrauerHasseNoether` for sources.
-/

open FormalSeries NumberFields
open scoped Existence

@[expose] public section

namespace ClassField

open NumberField QuotientGroup Subgroup Set QZChar Cohomology Function QZ DiscreteUnits Module Nat

attribute [local instance low] Fintype.ofFinite

section

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] (n : ℕ) [NeZero n]
  (S : Set (FinPlace K))
  {L M : Type*} [Field L] [NumberField L] [Algebra K L] [Field M] [NumberField M]

variable {n} [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]

/-! ### Characters with prescribed local behaviour -/

/-- Let `Γ` be the Galois group of `Ω/K`, where `Ω` is the fixed algebraic closure of `ℚ`, let `n`
be any natural number (zero is allowed) and let `S` be a set of finite places of `K`. For a finite
place `w`, `placeOver w` is the chosen place of `Ω` over `w`. Let the character `χ` of `Γ` vanish on
the complex conjugations and on the inertia groups at `placeOver w` for `w ∉ S`, and let `n • χ`
vanish on the decomposition groups at `placeOver w` for `w ∈ S`. Then `χ` composed with the Artin
map (through `abelianLift`) kills the principal ideles and the ideles that are `n`-th powers at `S`
and units off `S`. -/
lemma QZChar.sup_le_ker_abelianLift_artinMap (n : ℕ) (χ : QZChar Γ)
    (h_conj : ∀ c : Γ, IsComplexConj c → χ.val c = 0)
    (h_decomp : ∀ w ∈ S, ∀ g ∈ decompGroup Γ (placeOver w), n • χ.val g = 0)
    (h_inertia : ∀ w ∉ S, ∀ g ∈ inertiaGroup Γ (placeOver w), χ.val g = 0) :
    principalIdele.range ⊔ idelesPowAt S n ⊓ idelesUnitOff S ≤
      (abelianLift χ).ker.comap (artinMap Γ) := by
  refine sup_le ?_ ?_
  · -- Principal ideles are killed by Artin reciprocity, as `χ` kills the complex conjugations.
    exact forall_mem_range.2 fun x ↦ abelianLift_artinMap_principalIdele_eq_one χ x h_conj
  · rintro a ⟨h_pow, h_unit⟩
    -- Every local factor of `χ (artinMap a)` is trivial.
    rw [mem_comap, MonoidHom.mem_ker, abelianLift_artinMap_eq_finprod]
    refine finprod_eq_one_of_forall_eq_one fun v ↦ ?_
    by_cases hvS : v ∈ S
    · -- At `S`, `a_v = b ^ n` and the symbol of `b` is a value `χ g` on the decomposition group.
      obtain ⟨b, hb⟩ : ∃ b : (LocField v)ˣ, b ^ n = ideleAt v a := mem_iInf.1 h_pow ⟨v, hvS⟩
      obtain ⟨g, hg_decomp, hgb⟩ : ∃ g ∈ decompGroup Γ (placeOver v),
          toHom χ g = abelianLift χ (artinAt Γ v b) :=
        (v.isPlaceOver_placeOver.range_abelianLift_comp_artinAt χ).le ⟨b, rfl⟩
      calc abelianLift χ (artinAt Γ v (ideleAt v a)) = toHom χ g ^ n := by
            rw [← hb, map_pow, map_pow, hgb]
        _ = 1 := by rw [QZChar.toHom_apply, ← ofAdd_nsmul, h_decomp v hvS g hg_decomp, ofAdd_zero]
    · -- Off `S`, `a_v` is a unit and `χ` is unramified.
      exact (v.isPlaceOver_placeOver.artinAt_units_trivial_iff_inertiaGroup_le χ).2
        (h_inertia v hvS) _
        (mem_idelesUnitOff.1 h_unit v hvS)

/-- Let `S` be a set of finite places of `K` such that `Kˣ` and the ideles that are units outside
`S` generate the finite ideles. Let `z` be a continuous 1-cocycle of `Γ` with values in a discrete
abelian group `V` with trivial action, that is, a continuous homomorphism. If `z` vanishes on the
complex conjugations, on the decomposition groups at `placeOver w` for `w ∈ S` and on the inertia
groups at `placeOver w` for `w ∉ S`, then `z` is zero. -/
lemma QZChar.eq_zero_of_unramified_off (h_gen : principalIdele.range ⊔ idelesUnitOff S = ⊤)
    {V : Type*} [AddCommGroup V] [TopologicalSpace V] [DiscreteTopology V]
    (z : Z1 (Representation.trivial ℤ Γ V))
    (h_conj : ∀ c : Γ, IsComplexConj c → z.val c = 0)
    (h_decomp : ∀ w ∈ S, ∀ g ∈ decompGroup Γ (placeOver w), z.val g = 0)
    (h_inertia : ∀ w ∉ S, ∀ g ∈ inertiaGroup Γ (placeOver w), z.val g = 0) (g : Γ) :
    z.val g = 0 := by
  -- Test `z g` against every `u : V →+ ℚ/ℤ`. The character `χ = u ∘ z` kills all Artin symbols by
  -- `sup_le_ker_abelianLift_artinMap` with `n = 1`, and `artinMap` is onto.
  refine eq_zero_of_forall_hom_eq_zero fun u ↦ ?_
  obtain ⟨hz_cont, hz_add⟩ := z.property
  let χ : QZChar Γ := ⟨u ∘ z.val, by fun_prop, fun g h ↦ by simp [hz_add]⟩
  have hχ_apply (g : Γ) : χ.val g = u (z.val g) := rfl
  obtain ⟨a, ha⟩ : ∃ a : (𝔸f K)ˣ, artinMap Γ a = g := artinMap_surjective Γ g
  have h_le : principalIdele.range ⊔ idelesPowAt S 1 ⊓ idelesUnitOff S ≤
      (abelianLift χ).ker.comap (artinMap Γ) :=
    sup_le_ker_abelianLift_artinMap S 1 χ (fun c hc ↦ by simp [hχ_apply, h_conj c hc])
      (fun w hw g hg ↦ by simp [hχ_apply, h_decomp w hw g hg])
      (fun w hw g hg ↦ by simp [hχ_apply, h_inertia w hw g hg])
  -- Every idele is a first power at `S`.
  rw [idelesPowAt_one, top_inf_eq, h_gen] at h_le
  simpa [ha, hχ_apply] using h_le (mem_top a)

/-- Artin's law for the symbol `(χ, x)`, read on valuations. Let `χ` be killed by `n` and kill the
Artin symbol of `x ∈ Kˣ`; let the `w j` be distinct, and `s j` a Frobenius at a place `A j` over
`w j` where `χ` is unramified. If at every other finite place `v` either (a) the local symbol of `x`
is trivial, or (b) `x / r ^ n` is a unit at `placeOver v` for some `r ∈ Ωˣ` fixed by inertia there
and `χ` is unramified at `v`, then `∑ j, ord_{w j} x • χ (s j) = 0`, where
`ord_w x = -log (w.valuation K x)`. -/
lemma sum_ord_smul_frob_eq_zero {n : ℕ} {χ : QZChar Γ} (hχ_tors : n • χ = 0) {x : Kˣ}
    (h_art : abelianLift χ (artinMap Γ (principalIdele x)) = 1)
    {J : Type*} [Fintype J] {w : J → FinPlace K} (hw : Injective w)
    {A : J → ClosurePlace} (hA : ∀ j : J, IsPlaceOver (A j) (w j))
    {s : J → Γ} (hs : ∀ j : J, IsFrob (A j) (w j).q (s j))
    (hχ_unram : ∀ j : J, inertiaGroup Γ (A j) ≤ ker χ)
    (h_rest : ∀ v ∉ range w,
      abelianLift χ (artinAt Γ v (ideleAt v (principalIdele x))) = 1 ∨
      (∃ r : DiscreteUnits Ω,
        placeOver v ((ofBase Γ Ω (Additive.ofMul x)).val - n • r).toMul.val = 1 ∧
          ∀ g ∈ inertiaGroup Γ (placeOver v), unitsRep g r = r) ∧
        inertiaGroup Γ (placeOver v) ≤ ker χ) :
    ∑ j : J, -((w j).valuation K x).log • χ.val (s j) = 0 := by
  have h_nχ (g : Γ) : n • χ.val g = 0 := by
    simpa using congr_arg (fun ψ : QZChar Γ ↦ ψ.val g) hχ_tors
  -- In the product formula for `χ (artinMap x)` the factors off the `w j` are trivial.
  have h_off (v : FinPlace K) (hv : v ∉ range w) :
      abelianLift χ (artinAt Γ v (ideleAt v (principalIdele x))) = 1 := by
    rcases h_rest v hv with h_triv | ⟨⟨r, h_unit, hr_fixed⟩, h_unram⟩
    · exact h_triv
    · -- `r` has an integer order `k`, so `ord_v x = n * k`, and `n • χ = 0`.
      have hP : IsPlaceOver (placeOver v) v := v.isPlaceOver_placeOver
      let k := (ordRat K (placeOver v) r).num
      have hk : ordRat K (placeOver v) r = k := hP.ordRat_eq_num hr_fixed
      obtain ⟨F, hF⟩ : ∃ F : Γ, IsFrob (placeOver v) v.q F := hP.exists_isFrob Γ
      have h_ord : -(v.valuation K x).log = n * k := by
        have h_ord_zero :
            ordRat K (placeOver v) ((ofBase Γ Ω (Additive.ofMul x)).val - n • r) = 0 :=
          hP.ordRat_eq_zero_iff.2 h_unit
        rw [map_sub, map_nsmul, hP.ordRat_ofBase, hk, sub_eq_zero, nsmul_eq_mul] at h_ord_zero
        exact_mod_cast h_ord_zero
      calc abelianLift χ (artinAt Γ v (ideleAt v (principalIdele x)))
          = Multiplicative.ofAdd (-((n * k : ℤ) • χ.val F)) := by
            rw [hP.abelianLift_artinAt_of_inertiaGroup_le_ker χ h_unram hF, ← h_ord, neg_smul,
              neg_neg]
        _ = 1 := by simp [mul_zsmul', h_nχ F]
  have h_support : mulSupport (fun v ↦ abelianLift χ (artinAt Γ v (ideleAt v (principalIdele x))))
      ⊆ ↑(Finset.univ.map ⟨w, hw⟩) :=
    mulSupport_subset_iff'.2 fun v hv ↦ h_off v (by simpa using hv)
  rw [abelianLift_artinMap_eq_finprod, finprod_eq_prod_of_mulSupport_subset _ h_support] at h_art
  -- The factor at `w j` is the inverse of the `j`-th term, as `χ` is unramified there
  -- (uniformisers go to geometric Frobenii).
  have h_factor (j : J) :
      abelianLift χ (artinAt Γ (w j) (ideleAt (w j) (principalIdele x))) =
        Multiplicative.ofAdd (((w j).valuation K x).log • χ.val (s j)) :=
    (hA j).abelianLift_artinAt_of_inertiaGroup_le_ker χ (hχ_unram j) (hs j) x
  have h_prod :
      ∏ j : J, Multiplicative.ofAdd (((w j).valuation K x).log • χ.val (s j)) = 1 := by
    simpa [h_factor] using h_art
  simpa only [neg_smul, Finset.sum_neg_distrib, neg_eq_zero, ← ofAdd_sum, ofAdd_eq_one] using h_prod

open NumberFields.IsPlaceOver in
/-- Let `x ∈ Kˣ` be an `n`-th power in `K_v`. An element of the decomposition group at a place above
`v` that fixes the `n`-th roots of unity fixes every `n`-th root of `x`. -/
lemma _root_.NumberFields.IsPlaceOver.smul_root_eq_of_local_pow {A : ClosurePlace} {v : FinPlace K}
    (h_over : IsPlaceOver A v) {x : Kˣ}
    (hx_pow : ideleAt v (principalIdele x) ∈ (powMonoidHom n).range)
    {r : Ω} (hr : r ^ n = algebraMap K Ω x) (g : Γ) (hg : g ∈ decompGroup Γ A)
    (h_fix : cyclotomicCharMod Ω n g = 1) : g • r = r := by
  -- Embed `Ω` by `j` into `ℚ̄_p`. If `x = z ^ n` in `K_v`, then `j r / z` is an `n`-th root of
  -- unity; `g` fixes it, and fixes `z`.
  obtain ⟨z, hzx⟩ : ∃ z : (LocField v)ˣ, z ^ n = ideleAt v (principalIdele x) := hx_pow
  obtain ⟨p, hp_prime, h_alg, j, ⟨hj⟩⟩ : ∃ (p : ℕ) (_ : Fact p.Prime)
      (_ : Algebra (LocField v) (PadicAlgCl p)) (j : Ω →+* PadicAlgCl p),
      Nonempty (IsCompletionEmb v p Γ A j) :=
    h_over.exists_isCompletionEmb Γ
  have h_cyc : cyclotomicCharMod (PadicAlgCl p) n (⟨g, hg⟩ : decompGroup Γ A) = 1 :=
    (cyclotomicCharMod_eq_of_equivariant (hj.equivariant ⟨g, hg⟩)).symm.trans h_fix
  have h_fix_roots :
      ∀ ζ : PadicAlgCl p, ζ ^ n = 1 → (⟨g, hg⟩ : decompGroup Γ A) • ζ = ζ ^ 1 := by
    rwa [← Units.val_eq_one, ← cast_one, cyclotomicCharMod_eq_iff] at h_cyc
  have hz_val : (z : LocField v) ^ n = algebraMap K (LocField v) x := by
    simp [← val_ideleAt_principalIdele, ← hzx]
  have h_root : (j r / algebraMap (LocField v) (PadicAlgCl p) z) ^ n = 1 := by
    rw [div_pow, ← map_pow j, hr, ← map_pow (algebraMap (LocField v) (PadicAlgCl p)), hz_val,
      ← hj.map_algebraMap]
    exact div_self (by simp)
  have h_jr : j (g • r) = j r := by
    simpa [smul_div₀', ← hj.equivariant] using h_fix_roots _ h_root
  exact j.injective h_jr

omit [Algebra K Ω] in
/-- Let `K` be totally complex and let `S` be a finite set of places such that `Kˣ` and the ideles
that are units outside `S` generate the finite ideles. Let `E` be the group of `S`-units. Suppose
that every element of `E` that is an `n`-th power at each place of `S` lies in `E ^ n`, and that
`n` divides the number of `n`-th roots of unity in `E`. Then the subgroup generated by `Kˣ` and the
ideles that are `n`-th powers at `S` and units elsewhere has finite index, at most `[E : E ^ n]`. -/
lemma index_sup_idelesPowAt_le [IsTotallyComplex K] {S : Set (FinPlace K)} (hS_fin : S.Finite)
    (h_gen : principalIdele.range ⊔ idelesUnitOff S = ⊤)
    (h_loc : ((idelesPowAt S n).comap principalIdele).subgroupOf (S.unit K) ≤
      (powMonoidHom n : S.unit K →* S.unit K).range)
    (h_tors : n ∣ Nat.card (powMonoidHom n : S.unit K →* S.unit K).ker) :
    (principalIdele.range ⊔ idelesPowAt S n ⊓ idelesUnitOff S).index ≠ 0 ∧
      (principalIdele.range ⊔ idelesPowAt S n ⊓ idelesUnitOff S).index ≤
        (powMonoidHom n : S.unit K →* S.unit K).range.index := by
  -- Idea: `G₀.index * [E : E ^ n]` divides `N.index`, which is at most `[E : E ^ n] ^ 2`.
  set N : Subgroup (𝔸f K)ˣ := idelesPowAt S n
  set G₀ : Subgroup (𝔸f K)ˣ := principalIdele.range ⊔ N ⊓ idelesUnitOff S
  set En : Subgroup (S.unit K) := (powMonoidHom n : S.unit K →* S.unit K).range
  let hS_fintype : Fintype S := hS_fin.fintype
  obtain ⟨hN, hN_le⟩ := index_idelesPowAt_ne_zero_and_le n S
  -- `G₀.index` times the index in `E` of the local powers is the index of `N` in `idelesUnitOff S`
  -- (`relIndex_mul_index_sup`); `En.index` divides that index in `E` by `h_loc`.
  have h_dvd : En.index * G₀.index ∣ N.index := calc
    En.index * G₀.index ∣ (N.comap principalIdele).relIndex (S.unit K) * G₀.index :=
      mul_dvd_mul_right (index_dvd_of_le h_loc) _
    _ = N.relIndex (idelesUnitOff S) :=
      relIndex_mul_index_sup h_gen principalIdele_mem_idelesUnitOff
    _ ∣ N.index := relIndex_dvd_index_of_normal N (idelesUnitOff S)
  -- Dirichlet: `E` is finitely generated, and `rank E + 1 = |S| + #(infinite places)`.
  obtain ⟨hE_fg, h_rank⟩ : Module.Finite ℤ (Additive (S.unit K)) ∧
      finrank ℤ (Additive (S.unit K)) + 1 = S.ncard + Fintype.card (InfinitePlace K) :=
    SUnit.dirichlet_unit_theorem hS_fin
  -- `[E : E ^ n] = n ^ rank E * #E[n]`.
  obtain ⟨hEn, hEn_eq⟩ : En.index ≠ 0 ∧ En.index =
      n ^ finrank ℤ (Additive (S.unit K)) * Nat.card (powMonoidHom n : S.unit K →* S.unit K).ker :=
    index_range_pow_eq (Y := S.unit K) (mod_cast cokerKerIndex_eq_pow_finrank)
  -- As `K` is totally complex, `2 |S| + [K : ℚ] = 2 (rank E + 1)`, so `N.index ≤ En.index ^ 2`.
  have h_deg : finrank ℚ K = 2 * Fintype.card (InfinitePlace K) := by
    simp [← InfinitePlace.sum_mult_eq, mul_comm]
  have h_sq : N.index ≤ En.index ^ 2 :=
    calc N.index ≤ n ^ (2 * S.ncard + finrank ℚ K) := hN_le
      _ = (n ^ finrank ℤ (Additive (S.unit K)) * n) ^ 2 := by
        rw [← pow_succ, ← pow_mul, h_deg]
        congr 1
        omega
      _ ≤ (n ^ finrank ℤ (Additive (S.unit K)) *
          Nat.card (powMonoidHom n : S.unit K →* S.unit K).ker) ^ 2 := by
        gcongr
        exact Nat.le_of_dvd (by lia) h_tors
      _ = En.index ^ 2 := by rw [hEn_eq]
  -- Cancel `En.index` in `En.index * G₀.index ≤ N.index ≤ En.index ^ 2`.
  have h_mul_le : En.index * G₀.index ≤ En.index * En.index :=
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) h_dvd).trans (h_sq.trans_eq (sq En.index))
  exact ⟨right_ne_zero_of_mul (ne_zero_of_dvd_ne_zero hN h_dvd),
    Nat.le_of_mul_le_mul_left h_mul_le (Nat.pos_of_ne_zero hEn)⟩

/-- The map `a ↦ ζ ^ a` from `ℤ/n` to `Ωˣ` of `NumberFields.rootPowHom`, for the primitive `n`-th root of
unity `ζ` chosen there, is injective. -/
lemma rootPowHom_injective : Injective (rootPowHom Ω n).val := (rootPowHom Ω n).property.left

end

end ClassField
