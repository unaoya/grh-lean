module

public import NumberTheory.ClassField.LocalDuality.KummerFiniteness
public import NumberTheory.NumberFields.Adelic.Adeles.IdeleModulus
public import NumberTheory.NumberFields.ClassField.Places.DecompositionCompletion
public import NumberTheory.NumberFields.ClassField.Places.Ideles

/-!
# Indices of local and idelic power subgroups

The local field computation bounds the index of powers of local units. Multiplying over
the places of a finite set gives the bound for the corresponding subgroup of finite ideles.

## Relation to the literature

Known; see `NumberTheory.ClassField.Global.AlbertBrauerHasseNoether` for sources.
-/

open NumberFields

@[expose] public section

namespace ClassField

open NumberField Subgroup Set NeZero Module

attribute [local instance low] Fintype.ofFinite

section

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] (n : ℕ) [NeZero n]
  (S : Set (FinPlace K))
  {L M : Type*} [Field L] [NumberField L] [Algebra K L] [Field M] [NumberField M]

/-- The norm maps of finite adeles compose along a tower `K ⊆ L ⊆ M`: the norm from `M` to `L`
followed by the norm from `L` to `K` is the norm from `M` to `K`. -/
@[simp]
lemma adeleNorm_adeleNorm [Algebra K M] [Algebra L M] [IsScalarTower K L M] :
    ∀ y : 𝔸f M, adeleNorm K L (adeleNorm L M y) = adeleNorm K M y := by
  -- Both sides are continuous and agree on the dense image of `M`, by the tower law for norms.
  exact denseRange_algebraMap_finAdele.eq fun x ↦ by simp [Algebra.norm_norm]

/-- For a set `S` of finite places of `K`, the group of finite ideles of `K` whose components at
all places of `S` are `n`-th powers. -/
noncomputable abbrev idelesPowAt (n : ℕ) : Subgroup (𝔸f K)ˣ :=
  ⨅ v : S, (powMonoidHom n).range.comap (ideleAt v.val)

lemma idelesPowAt_one : idelesPowAt S 1 = ⊤ :=
  eq_top_iff.2 fun x _ ↦ mem_iInf.2 fun v ↦ ⟨ideleAt v.val x, pow_one _⟩

/-- The component at `v` of the principal idele of `x ∈ Kˣ` is the image of `x` in `K_v`. -/
lemma val_ideleAt_principalIdele (v : FinPlace K) (x : Kˣ) :
    ((ideleAt v (principalIdele x) : (LocField v)ˣ) : LocField v) = algebraMap K (LocField v) x :=
  rfl

/-- As a rational number, the index `ClassField.cokerKerIndex` of multiplication by `n` on `Additive Y` is
`[Y : Y ^ n] / #Y[n]`. -/
private lemma cokerKerIndex_natCast_eq_index_range_powMonoidHom_div {Y : Type} [CommGroup Y]
    (n : ℕ) :
    cokerKerIndex (n : End ℤ (Additive Y)) =
      ((powMonoidHom n : Y →* Y).range.index : ℚ) / Nat.card (powMonoidHom n : Y →* Y).ker :=
  rfl

/-- Let `Y` be a commutative group and let `q = #(Y / Y ^ n) / #Y[n]` be the index
(`ClassField.cokerKerIndex`) of multiplication by `n` on `Y` written additively. If `q ≠ 0` and `q = t`,
then the `n`-th powers have finite index `t * #Y[n]` in `Y`. -/
lemma index_range_pow_eq {Y : Type} [CommGroup Y] {n t : ℕ}
    (h_coker :
      let q := cokerKerIndex (n : End ℤ (Additive Y))
      q ≠ 0 ∧ q = t) :
    let f := (powMonoidHom n : Y →* Y)
    f.range.index ≠ 0 ∧ f.range.index = t * Nat.card f.ker := by
  intro f
  obtain ⟨h_coker_ne, h_coker_eq⟩ := h_coker
  rw [cokerKerIndex_natCast_eq_index_range_powMonoidHom_div] at h_coker_ne h_coker_eq
  obtain ⟨h_index_ne, h_ker_ne⟩ := div_ne_zero_iff.1 h_coker_ne
  exact ⟨Nat.cast_ne_zero.1 h_index_ne, mod_cast (div_eq_iff h_ker_ne).1 h_coker_eq⟩

/-! ### Indices of local powers -/

/-- Let `n ≠ 0` and let `v` be a finite place of `K`, with completion `LocField v`. The `n`-th
powers have finite index in `(LocField v)ˣ`, at most `n ^ 2` times the absolute norm of `v ^ a`,
where `a` is the multiplicity of `v` in the ideal `(n)`; that is, at most `n ^ 2 / |n|_v`. -/
lemma index_pow_local_le (v : FinPlace K) :
    let i := (powMonoidHom n : (LocField v)ˣ →* (LocField v)ˣ).range.index
    i ≠ 0 ∧ i ≤ n ^ 2 * (v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {(n : 𝓞 K)})).absNorm := by
  -- View `K_v` as a local field inside `ℚ̄_p`, with integers `O`. The index of the `n`-th powers is
  -- `n * #(O / n)` times the number of `n`-th roots of unity, which is at most `n`
  -- (`cokerKerIndex_local_units`).
  let algebra_K_Ω : Algebra K Ω := (Ω.fieldEmb K).toAlgebra
  obtain ⟨p, hp_prime, h_alg, _j, ⟨hF⟩⟩ : ∃ (p : ℕ) (_ : Fact p.Prime)
      (_ : Algebra (LocField v) (PadicAlgCl p)) (j : Ω →+* PadicAlgCl p),
      Nonempty (IsCompletionEmb v p Gal(Ω/K) (placeOver v) j) :=
    v.isPlaceOver_placeOver.exists_isCompletionEmb Gal(Ω/K)
  set a : ℕ := multiplicity v.asIdeal (Ideal.span {(n : 𝓞 K)})
  -- `n` has the valuation of `π ^ a` for a uniformiser `π`, so `#(O / n) = q ^ a = N(v ^ a)`.
  have h_val :
      (intQpBar p).valuation
          (algebraMap (LocField v) (PadicAlgCl p)
            ((n : valRingBelow (LocField v) (intQpBar p)) : LocField v)) =
        (intQpBar p).valuation
          (algebraMap (LocField v) (PadicAlgCl p) (uniformizer v : LocField v)) ^ a := by
    -- The valuation of `ℚ̄_p` restricts to one on `K_v` with the same valuation ring as `v`.
    have h_equiv : ((intQpBar p).valuation.comap (algebraMap (LocField v) (PadicAlgCl p))).IsEquiv
        (Valued.v : Valuation (LocField v) _) :=
      (Valuation.isEquiv_iff_valuationSubring _ _).mpr hF.valRingBelow_eq
    rw [← map_pow, ← map_pow, ← Valuation.comap_apply, ← Valuation.comap_apply, h_equiv.eq_iff]
    simpa [v.intValuation_eq_exp_neg_multiplicity, NeZero.ne n] using
      v_algebraMap_eq_intValuation (w := v) n
  have h_card :
      (v.asIdeal ^ a).absNorm =
        Nat.card (valRingBelow (LocField v) (intQpBar p) ⧸
          Ideal.span {(n : valRingBelow (LocField v) (intQpBar p))}) := by
    rw [map_pow, ← FinPlace.q, ← hF.residueCard_eq,
      (hF.isUniformiser_iff.2 (v_uniformizer v)).card_quotient_span_eq_pow hF.toIsLocalGalois _
        h_val]
  rw [h_card, sq, mul_right_comm]
  intro i
  -- `[K_v^× : K_v^× ^ n] = n * #(O / n) * #μ_n(K_v)`, and `#μ_n(K_v) ≤ n`.
  obtain ⟨h_index_ne, h_index_eq⟩ :
      i ≠ 0 ∧
        i = n * Nat.card (valRingBelow (LocField v) (intQpBar p) ⧸
            Ideal.span {(n : valRingBelow (LocField v) (intQpBar p))}) *
          Nat.card (powMonoidHom n : (LocField v)ˣ →* (LocField v)ˣ).ker :=
    index_range_pow_eq
      (mod_cast cokerKerIndex_local_units hF.toIsLocalGalois n (AddEquiv.refl _))
  have h_roots_le :
      Nat.card (powMonoidHom n : (LocField v)ˣ →* (LocField v)ˣ).ker ≤ n :=
    card_rootsOfUnity (LocField v) n
  exact ⟨h_index_ne, h_index_eq.trans_le (mul_right_mono h_roots_le)⟩

/-- For `n ≠ 0` and a finite set `S` of finite places of `K`, the ideles that are `n`-th powers at
the places of `S` have finite index, at most `n ^ (2 |S| + [K : ℚ])`. -/
lemma index_idelesPowAt_ne_zero_and_le [Finite S] :
    (idelesPowAt S n).index ≠ 0 ∧
      (idelesPowAt S n).index ≤ n ^ (2 * S.ncard + finrank ℚ K) := by
  let : Fintype S := Fintype.ofFinite S
  have h_index_comap (v : FinPlace K) (H : Subgroup (LocField v)ˣ) :
      (H.comap (ideleAt v)).index = H.index :=
    index_comap_of_surjective _ fun x ↦ ⟨locIdele v x, ideleAt_locIdele v x⟩
  refine ⟨index_iInf_ne_zero fun v ↦
    (h_index_comap v.val _).trans_ne (index_pow_local_le n v.val).left, ?_⟩
  -- Multiply the bounds `n ^ 2 * N(v-part of (n))` of `index_pow_local_le`. The `v`-parts of
  -- `(n)` are coprime, so their product divides `(n)`, of norm `n ^ [K : ℚ]`.
  have h_dvd : ∏ v : S, v.val.asIdeal ^ multiplicity v.val.asIdeal (Ideal.span {(n : 𝓞 K)}) ∣
      Ideal.span {(n : 𝓞 K)} :=
    Fintype.prod_dvd_of_coprime
      (fun v w h_ne ↦ (v.val.isCoprime_of_ne w.val (Subtype.val_injective.ne h_ne)).pow)
      fun v ↦ pow_multiplicity_dvd v.val.asIdeal _
  have h_norm : (Ideal.span {(n : 𝓞 K)}).absNorm = n ^ finrank ℚ K := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  calc (idelesPowAt S n).index
      ≤ ∏ v : S, n ^ 2 *
          (v.val.asIdeal ^ multiplicity v.val.asIdeal (Ideal.span {(n : 𝓞 K)})).absNorm := by
        grw [index_iInf_le, (h_index_comap _ _).le, (index_pow_local_le n _).right]
    _ = (n ^ 2) ^ S.ncard * (∏ v : S,
          v.val.asIdeal ^ multiplicity v.val.asIdeal (Ideal.span {(n : 𝓞 K)})).absNorm := by
        simp [Finset.prod_mul_distrib]
    _ ≤ (n ^ 2) ^ S.ncard * n ^ finrank ℚ K := by
        grw [Nat.le_of_dvd (by simp [h_norm, pos]) (map_dvd Ideal.absNorm h_dvd), h_norm]
    _ = n ^ (2 * S.ncard + finrank ℚ K) := by rw [pow_add, pow_mul]

end

end ClassField
