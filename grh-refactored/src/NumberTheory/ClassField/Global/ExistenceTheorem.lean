module

public import NumberTheory.ClassField.Global.NormTheorems
public import NumberTheory.ClassField.Global.IdelicPowerIndices
public import NumberTheory.ClassField.Global.LocalCharacterApproximation
public import NumberTheory.ClassField.Global.KummerIdeleClasses

/-!
# The existence theorem for totally complex fields

A continuous homomorphism from the finite ideles of a totally complex number field to a
T₁ group that kills the principal ideles factors through the Artin map. The proof applies
Kummer theory over a field containing the required roots of unity and descends by the norm.

## Relation to the literature

Known; see `NumberTheory.ClassField.Global.AlbertBrauerHasseNoether` for sources.
-/

open FormalSeries MatrixAlgebra NumberFields

@[expose] public section

namespace ClassField

open NumberField QuotientGroup Subgroup Set QZChar Cohomology Function QZ DiscreteUnits NeZero Module Nat Pi Fact

attribute [local instance low] Fintype.ofFinite

section Kummer

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] {n : ℕ} [NeZero n]
  [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]

/-- A point lies in the kernel of a continuous character `χ` with values in `ℚ/ℤ` exactly when `χ`
vanishes there. -/
private lemma QZChar.mem_ker_iff_val_eq_zero {G : Type*} [Group G] [TopologicalSpace G]
    (χ : QZChar G) (g : G) : g ∈ ker χ ↔ χ.val g = 0 :=
  ofAdd_eq_one

/-! ### Kummer theory and the existence theorem -/

/-- Let `Γ`, the Galois group of `Ω/K`, fix the `n`-th roots of unity, and let `ζ` be the root of
unity of order `n` chosen in `NumberFields.rootPowHom`. There is an additive map `κ` from the `Γ`-invariant
units of `Ω` to the characters `Γ → ℤ/n` such that (a) `ζ ^ κ x g = g a / a` whenever `a ^ n = x`,
and (b) for `K` totally complex and `S` a finite set of finite places such that `Kˣ` and the ideles
that are units outside `S` generate the finite ideles and that contains the places above `n` (the
three unnamed hypotheses, in this order), an idele whose Artin symbol is killed by `κ u` (short for
`κ (ofBase Γ Ω u)`) for every `S`-unit `u` is a principal idele times an idele that is an `n`-th
power at each place of `S` and a unit elsewhere. The map is `ClassField.kummerChar`. -/
lemma exists_kummer_chars (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1) :
    ∃ κ : (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants →+
        Z1 (Representation.trivial ℤ Γ (ZMod n)),
      (∀ (x : (unitsRep : Representation ℤ Γ (DiscreteUnits Ω)).invariants) (a : DiscreteUnits Ω),
        n • a = ↑x → ∀ g : Γ, (rootPowHom Ω n).val ((κ x).val g) = unitsRep g a - a) ∧
      ∀ [IsTotallyComplex K] {S : Set (FinPlace K)}, S.Finite →
        principalIdele.range ⊔ idelesUnitOff S = ⊤ →
        (∀ v : FinPlace K, ↑n ∈ v.asIdeal → v ∈ S) →
        ∀ a : (𝔸f K)ˣ,
          (∀ u : S.unit K,
            abelianLift (ofZModCocycle n (κ (ofBase Γ Ω (Additive.ofMul u.val))))
              (artinMap Γ a) = 1) →
          a ∈ principalIdele.range ⊔ idelesPowAt S n ⊓ idelesUnitOff S :=
  ⟨kummerChar K h_fix, rootPowHom_kummerChar h_fix, mem_sup_of_kummerChar_artinMap_eq_one h_fix⟩

/-- Let `K` be totally complex, and let `Γ`, the Galois group of `Ω/K` for the algebraic closure `Ω`
of `ℚ`, fix the `n`-th roots of unity. Let `ψ` be a continuous character of the finite ideles with
values in `ℚ/ℤ` that vanishes on `Kˣ` and is killed by `n` (`toHom ψ` is `ψ` written
multiplicatively). Then `ψ` vanishes on the kernel of the Artin map. -/
lemma QZChar.apply_eq_zero_of_artinMap_eq_one (h_fix : ∀ g : Γ, cyclotomicCharMod Ω n g = 1)
    [IsTotallyComplex K] (ψ : QZChar (𝔸f K)ˣ)
    (hψ_rat : ∀ x : Kˣ, ψ.val (principalIdele x) = 0)
    (hψ_pow : ∀ b : (𝔸f K)ˣ, toHom ψ b ^ n = 1)
    {a : (𝔸f K)ˣ} (ha : artinMap Γ a = 1) : ψ.val a = 0 := by
  -- Take `S` large, containing the places above `n` and those where `ψ` ramifies.
  set R : Set (FinPlace K) := {v | (n : 𝓞 K) ∈ v.asIdeal} ∪
    {v | ¬ ∀ x : (LocField v)ˣ, Valued.v x.val = 1 → toHom ψ (locIdele v x) = 1}
  have hR_fin : R.Finite := (finite_natCast_mem n).union
    (Filter.eventually_cofinite.mp (eventually_unramified (toHom ψ) (isOpen_ker ψ)))
  obtain ⟨S, hS_fin, hS_sub, h_gen⟩ : ∃ S : Set (FinPlace K),
      S.Finite ∧ R ⊆ S ∧ principalIdele.range ⊔ idelesUnitOff S = ⊤ :=
    exists_superset_sup_idelesUnitOff_eq_top hR_fin
  have hS_n (v : FinPlace K) (hv : (n : 𝓞 K) ∈ v.asIdeal) : v ∈ S := hS_sub (Or.inl hv)
  have h_unram (v : FinPlace K) (hv : v ∉ S) :
      ∀ x : (LocField v)ˣ, Valued.v x.val = 1 → toHom ψ (locIdele v x) = 1 :=
    by_contra fun h_ram ↦ hv (hS_sub (Or.inr h_ram))
  -- `ψ` kills the ideles that are `n`-th powers at `S` and units elsewhere, place by place.
  have h_kills : idelesPowAt S n ⊓ idelesUnitOff S ≤ ker ψ := by
    rintro b ⟨hb_pow, hb_unit⟩
    refine mem_of_locIdele_mem ((ker ψ).isClosed_of_isOpen (isOpen_ker ψ)) fun v ↦ ?_
    by_cases hv : v ∈ S
    · obtain ⟨y, hy⟩ : ∃ y : (LocField v)ˣ, y ^ n = ideleAt v b := mem_iInf.mp hb_pow ⟨v, hv⟩
      rw [MonoidHom.mem_ker, ← hy, map_pow, map_pow, hψ_pow]
    · exact h_unram v hv (ideleAt v b) (mem_idelesUnitOff.mp hb_unit v hv)
  have h_principal : principalIdele.range ≤ ker ψ :=
    forall_mem_range.mpr fun x ↦ (QZChar.mem_ker_iff_val_eq_zero ψ _).mpr (hψ_rat x)
  -- `a` is killed by all Kummer characters, so it is such an idele times a principal one.
  have ha_mem : a ∈ principalIdele.range ⊔ idelesPowAt S n ⊓ idelesUnitOff S :=
    mem_sup_of_kummerChar_artinMap_eq_one h_fix hS_fin h_gen hS_n a fun u ↦ by rw [ha, map_one]
  exact (QZChar.mem_ker_iff_val_eq_zero ψ a).mp (sup_le h_principal h_kills ha_mem)

end Kummer

universe u_1 u_2 u_3

section ExistenceTheorem

variable (Γ : Type) {K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] {n : ℕ}
  [NeZero n] (S : Set (FinPlace K)) [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
  {C : Type u_3} [Group C] [TopologicalSpace C]

/-- Factor the idele character through the Artin map and the abelianization. -/
noncomputable def artinMapLift (θ : (𝔸f K)ˣ →* C) (h_ker : (artinMap Γ).ker ≤ θ.ker) :
    Γ →* C :=
  ((artinMap Γ).liftOfSurjective (artinMap_surjective Γ) ⟨θ, h_ker⟩).comp (mk' _)

/-- The factorization is continuous and agrees with the given idele character. -/
lemma artinMapLift_spec (θ : (𝔸f K)ˣ →* C) (hθ : Continuous θ)
    (h_ker : (artinMap Γ).ker ≤ θ.ker) :
    Continuous (artinMapLift Γ θ h_ker) ∧
      ∀ (x : (𝔸f K)ˣ) (g : Γ), artinMap Γ x = g → artinMapLift Γ θ h_ker g = θ x := by
  -- `artinMap` is onto, so `θ = μ ∘ artinMap` for a homomorphism `μ` on the abelianisation;
  -- `artinMap` is an open map, hence a quotient map, so `μ` is continuous.
  have h_surj : Surjective (artinMap (K := K) Γ) := artinMap_surjective Γ
  let μ : TopologicalAbelianization Γ →* C := (artinMap Γ).liftOfSurjective h_surj ⟨θ, h_ker⟩
  have hμ_comp (x : (𝔸f K)ˣ) : μ (artinMap Γ x) = θ x :=
    (artinMap Γ).liftOfRightInverse_comp_apply _ _ ⟨θ, h_ker⟩ x
  have h_open : IsOpenMap (artinMap (K := K) Γ) :=
    (artinMap Γ).isOpenMap_of_sigmaCompact h_surj continuous_artinMap
  have hμ : Continuous μ :=
    (h_open.isQuotientMap continuous_artinMap h_surj).continuous_iff.mpr
      (hθ.congr fun x ↦ (hμ_comp x).symm)
  refine ⟨hμ.comp continuous_mk, fun x g h_art ↦ ?_⟩
  change μ (g : TopologicalAbelianization Γ) = θ x
  rw [← h_art, hμ_comp]

/-- Let `χ` be a continuous character of the group `G` with a topology with values in `ℚ/ℤ`, such
that `G ⧸ ker χ` is finite. Then the commutator subgroup of `G` lies in `⁅G, ker χ⁆`. -/
lemma QZChar.commutator_le_commutator_ker {G : Type*} [Group G] [TopologicalSpace G] (χ : QZChar G)
    [Finite (G ⧸ ker χ)] :
    commutator G ≤ ⁅(⊤ : Subgroup G), ker χ⁆ := by
  -- With `U = ker χ`, the group `G / ⁅G, U⁆` is commutative: the image of `U` is central, and the
  -- quotient by it is `G / U`, which `χ` maps by `e` onto a finite, hence cyclic, subgroup of `ℂˣ`.
  set U : Subgroup G := ker χ
  let e : G ⧸ U →* ℂˣ := expUnit.comp (kerLift (toHom χ))
  let f : G ⧸ ⁅(⊤ : Subgroup G), U⁆ →* e.range :=
    e.rangeRestrict.comp (map ⁅(⊤ : Subgroup G), U⁆ U (MonoidHom.id G) (commutator_le_right ⊤ U))
  refine Normal.quotient_commutative_iff_commutator_le.mp
    (f.isMulCommutative_of_isCyclic_of_ker_le_center ?_)
  intro k' hk'
  obtain ⟨k, rfl⟩ := mk_surjective k'
  -- `k` lies in `U`, so its commutators with all of `G` lie in `⁅G, U⁆`, and its class is central.
  have h_exp : expUnit (toHom χ k) = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hk')
  have hkU : k ∈ U := MonoidHom.mem_ker.mpr (expUnit_eq_one_iff.mp h_exp)
  refine mem_center_iff.mpr fun q ↦ ?_
  obtain ⟨g, rfl⟩ := mk_surjective q
  have h_comm : g * k * g⁻¹ * k⁻¹ ∈ ⁅(⊤ : Subgroup G), U⁆ :=
    commutator_mem_commutator (mem_top g) hkU
  rwa [← commutatorElement_eq_one_iff_mul_comm, commutatorElement_def, ← mk_inv, ← mk_inv,
    ← mk_mul, ← mk_mul, ← mk_mul, QuotientGroup.eq_one_iff]

omit [NumberField K] in
/-- Let `χ` be a continuous character of `Γ` with values in `ℚ/ℤ` such that `Γ ⧸ ker χ` is finite,
and let `μ` be a continuous homomorphism from `ker χ` to `ℚ/ℤ` (written multiplicatively) that is
invariant under conjugation by `Γ`. Then the closure of the commutator subgroup of `Γ` lies in the
kernel of `μ`, viewed as a subgroup of `Γ`. -/
private lemma QZChar.topologicalClosure_commutator_le_map_ker (χ : QZChar Γ) [Finite (Γ ⧸ ker χ)]
    (μ : ker χ →* Multiplicative QZ) (hμ_cont : Continuous μ)
    (hμ_conj : ∀ (g : Γ) (k : ker χ), μ (MulAut.conjNormal g k) = μ k) :
    (commutator Γ).topologicalClosure ≤ μ.ker.map (ker χ).subtype := by
  -- `μ` kills the commutators of `Γ` with `ker χ`, which contain those of `Γ`; the kernel of `μ`
  -- is closed in `ker χ`, which is closed in `Γ`.
  have h_comm : commutator Γ ≤ μ.ker.map (ker χ).subtype := by
    refine (commutator_le_commutator_ker χ).trans (commutator_le.mpr fun g _ k hk ↦ ?_)
    have h_mem : MulAut.conjNormal g (⟨k, hk⟩ : ker χ) / ⟨k, hk⟩ ∈ μ.ker :=
      μ.div_mem_ker_iff.mpr (hμ_conj g ⟨k, hk⟩)
    exact ⟨_, h_mem, division_def _ _⟩
  have h_ker_closed : IsClosed ((ker χ : Subgroup Γ) : Set Γ) := inferInstance
  exact closure_minimal h_comm
    (h_ker_closed.isClosedMap_subtype_val _ (isClosed_singleton.preimage hμ_cont))

/-- Let `Γ` be the Galois group of `Ω/K` for the algebraic closure `Ω` of `ℚ`. Let `χ` be a
continuous character of `Γ` with values in `ℚ/ℤ`, let `L` be the fixed field of `ker χ`, and let `ψ` be a continuous character of the finite ideles of `K`. A
homomorphism `μ` on `ker χ` with `μ k = ψ (N z)` whenever the class of `k` is the Artin symbol over
`L` of `z`, where `N` is the norm from `L` to `K`, is invariant under conjugation by `Γ`: the norm
does not see the action of `Γ` on `L`. -/
private lemma map_conjNormal_eq_of_forall_artinMap_eq (χ : QZChar Γ)
    (ψ : QZChar (𝔸f K)ˣ) (μ : ker χ →* Multiplicative QZ)
    (hμ : ∀ (z : (𝔸f (fixedFieldOf (K := K) (Ω := Ω) (ker χ)))ˣ) (k : ker χ),
      artinMap (ker χ) z = k →
        μ k = toHom ψ (z.map (adeleNorm K (fixedFieldOf (K := K) (Ω := Ω) (ker χ)))))
    (g : Γ) (k : ker χ) :
    μ (MulAut.conjNormal g k) = μ k := by
  let L : IntermediateField K Ω := fixedFieldOf (ker χ)
  obtain ⟨z, hz⟩ : ∃ z : (𝔸f L)ˣ, artinMap (ker χ) z = k := artinMap_surjective (ker χ) k
  -- Make `L` an `L`-algebra through `σ = g⁻¹` rather than the identity. This extension has degree
  -- one, so its norm `adeleNorm L L` is the inverse of `σ` on ideles, that is, the action of `g`.
  -- All uses of `adeleNorm L L` below refer to this algebra structure.
  let σ : Ω →ₐ[K] Ω := MulSemiringAction.toAlgHom K Ω g⁻¹
  let algebraViaσ : Algebra L L := (σ.restrictNormal L).toAlgebra
  have hσ_conj (t : Ω) : σ (MulAut.conjNormal g k • t) = k • σ t := by
    simp [σ, (ker χ).smul_def, mul_smul]
  have h_art : artinMap (ker χ) (z.map (adeleNorm L L)) = MulAut.conjNormal g k :=
    artinMap_map_adeleNorm hz σ (fun t ↦ (σ.restrictNormal_commutes L t).symm) hσ_conj
  have h_norm : (z.map (adeleNorm L L)).map (adeleNorm K L) = z.map (adeleNorm K L) :=
    Units.ext (by simp)
  calc μ (MulAut.conjNormal g k) = toHom ψ ((z.map (adeleNorm L L)).map (adeleNorm K L)) :=
        hμ _ _ h_art
    _ = toHom ψ (z.map (adeleNorm K L)) := by rw [h_norm]
    _ = μ k := (hμ _ _ hz).symm

/-- Let `K` be totally complex and `Γ` the Galois group of `Ω/K`, and let `ψ` be a continuous
character of the finite ideles with values in `ℚ/ℤ` that vanishes on `Kˣ` and is killed by `n`.
Then `ψ` vanishes on the kernel of the Artin map. -/
private lemma QZChar.apply_eq_zero_of_pow_eq_one_of_artinMap_eq_one [IsTotallyComplex K]
    (ψ : QZChar (𝔸f K)ˣ) (hψ_rat : ∀ x : Kˣ, ψ.val (principalIdele x) = 0)
    (hψ_pow : ∀ b : (𝔸f K)ˣ, toHom ψ b ^ n = 1) {a : (𝔸f K)ˣ} (ha : artinMap Γ a = 1) :
    ψ.val a = 0 := by
  -- Induct on the index `d` of the subgroup of `Γ` that fixes the `n`-th roots of unity. If
  -- `d = 1`, use Kummer theory. Else pass to a cyclic extension `L` of `K` inside `K(μ_n)`, over
  -- which the index is smaller, and compose `ψ` with the norm from `L`.
  induction h_deg : (cyclotomicCharMod Ω n : Γ →* _).ker.index using Nat.strongRec
      generalizing Γ K with
  | _ d ih =>
    rcases forall_or_exists_not (fun g : Γ ↦ cyclotomicCharMod Ω n g = 1) with h_triv | ⟨g₀, hg₀⟩
    · exact apply_eq_zero_of_artinMap_eq_one h_triv ψ hψ_rat hψ_pow ha
    -- Otherwise a character `χ ≠ 0` of `Gal(K(μ_n)/K)` cuts out `L`, and `a` is a norm from `L`
    -- times a principal idele.
    let f := cyclotomicCharMod (Γ := Γ) Ω n
    let V : OpenSubgroup Γ := ⟨f.ker, isOpen_ker_cyclotomicCharMod.out⟩
    have hV : V.map f = ⊥ := Subgroup.map_ker_self f
    have h_ne : Additive.ofMul (mk' (V.map f) (f g₀)) ≠ 0 := by
      intro h_zero
      exact hg₀ (Subgroup.mem_bot.mp (hV.le ((QuotientGroup.eq_one_iff (f g₀)).mp h_zero)))
    obtain ⟨u, hu⟩ := not_forall.1 (mt eq_zero_of_forall_hom_eq_zero h_ne)
    let χ := QZChar.ofOpenQuotient f V u
    have hχ_ker (g : Γ) (hg : g ∈ f.ker) : χ.val g = 0 := by
      rw [QZChar.ofOpenQuotient_apply, MonoidHom.mem_ker.mp hg]
      simp
    have hχ_ne : χ.val g₀ ≠ 0 := hu
    let U : Subgroup Γ := ker χ
    let L : IntermediateField K Ω := fixedFieldOf U
    have hL_cplx : IsTotallyComplex L := isTotallyComplex_of_algebra K L
    have hU_fin : Finite (Γ ⧸ U) := U.quotient_finite_of_isOpen (isOpen_ker χ)
    obtain ⟨x, y, hx_pos, rfl⟩ : ∃ (x : Kˣ) (y : (𝔸f L)ˣ),
        IsTotallyPositive x.val ∧ a = principalIdele x * Units.map (adeleNorm K L) y :=
      (abelianLift_artinMap_eq_one_iff (L := L) χ a).mp (by rw [ha, map_one])
    -- By induction `ρ = ψ ∘ N`, with `N` the norm from `L`, kills the kernel of the Artin map of
    -- `L`, so `ρ = μ ∘ artinMap`.
    let ρ : QZChar (𝔸f L)ˣ :=
      comap ⟨Units.map (adeleNorm K L), (continuous_adeleNorm K L).units_map _⟩ ψ
    have hρ_apply (b : (𝔸f L)ˣ) : toHom ρ b = toHom ψ (b.map (adeleNorm K L)) := rfl
    have h_lt : (cyclotomicCharMod Ω n : U →* _).ker.index < d := by
      have h_ker_le : (cyclotomicCharMod Ω n).ker ≤ U := fun g hg ↦
        (mem_ker_iff_val_eq_zero χ g).mpr (hχ_ker g hg)
      have hU_ne_top : U ≠ ⊤ := fun hU_top ↦
        hχ_ne ((mem_ker_iff_val_eq_zero χ g₀).mp (hU_top.ge (mem_top g₀)))
      calc _ < (cyclotomicCharMod Ω n).ker.relIndex U * U.index :=
          lt_mul_of_one_lt_right card_pos (one_lt_index_of_ne_top hU_ne_top)
        _ = d := (relIndex_mul_index h_ker_le).trans h_deg
    have hρ_rat (z : Lˣ) : ρ.val (principalIdele z) = 0 :=
      calc ρ.val (principalIdele z) = ψ.val ((principalIdele z).map (adeleNorm K L)) := rfl
        _ = ψ.val (principalIdele (z.map (Algebra.norm K))) := by rw [map_adeleNorm_principalIdele]
        _ = 0 := hψ_rat _
    have hρ_pow (b : (𝔸f L)ˣ) : toHom ρ b ^ n = 1 := by rw [hρ_apply, hψ_pow]
    have h_ker_ρ : (artinMap U).ker ≤ (toHom ρ).ker := fun b hb ↦
      (mem_ker_iff_val_eq_zero ρ b).mpr (ih _ h_lt U ρ hρ_rat hρ_pow hb rfl)
    let μ := artinMapLift U (toHom ρ) h_ker_ρ
    obtain ⟨hμ_cont, hμ⟩ := artinMapLift_spec U (toHom ρ) ρ.property.left h_ker_ρ
    -- `μ` is invariant under conjugation by `Γ`, so it kills what is trivial in `Γ^ab`.
    have hμ_conj : ∀ (g : Γ) (k : U), μ (MulAut.conjNormal g k) = μ k :=
      map_conjNormal_eq_of_forall_artinMap_eq Γ χ ψ μ hμ
    have h_ker : (commutator Γ).topologicalClosure ≤ μ.ker.map U.subtype :=
      topologicalClosure_commutator_le_map_ker Γ χ μ hμ_cont hμ_conj
    -- If `artinMap y` is the class of `u ∈ U`, then `u` is trivial in `Γ^ab` (norm compatibility
    -- and `ha`), so `ρ y = μ u` is trivial.
    obtain ⟨u, hu⟩ : ∃ u : U, (u : TopologicalAbelianization U) = artinMap U y := mk_surjective _
    have h_norm : artinMap Γ (y.map (adeleNorm K L)) = (u : Γ) :=
      artinMap_map_adeleNorm hu.symm 1 (fun _ ↦ rfl) fun _ ↦ rfl
    have h_art_norm : artinMap Γ (y.map (adeleNorm K L)) = 1 := by
      rwa [map_mul, artinMap_principalIdele_eq_one_of_isTotallyPositive hx_pos, one_mul] at ha
    have hu_comm : (u : Γ) ∈ (commutator Γ).topologicalClosure := by
      rwa [h_norm, QuotientGroup.eq_one_iff] at h_art_norm
    have hu_ker : u ∈ μ.ker := (mem_map_iff_mem U.subtype_injective).mp (h_ker hu_comm)
    have hρy : toHom ρ y = 1 := (hμ y u hu.symm).symm.trans hu_ker
    -- `ψ a = ψ x + ρ y`, and both terms vanish.
    have hψ_a : toHom ψ (principalIdele x * y.map (adeleNorm K L)) = 1 := by
      rw [map_mul, ← hρ_apply, hρy, mul_one]
      exact (mem_ker_iff_val_eq_zero ψ _).mpr (hψ_rat x)
    exact (mem_ker_iff_val_eq_zero ψ _).mp hψ_a

/-- An idele character trivial on principal ideles kills the Artin kernel. -/
lemma artinMap_ker_le_of_principal [IsTotallyComplex K] [T1Space C] (θ : (𝔸f K)ˣ →* C)
    (hθ : Continuous θ) (hθ_rat : ∀ x : Kˣ, θ (principalIdele x) = 1) :
    (artinMap Γ).ker ≤ θ.ker := by
  -- Q/Z characters separate closed subgroups from points. Those trivial on principal ideles
  -- kill the Artin kernel by Kummer theory and induction on the cyclotomic degree.
  intro a ha
  suffices key : ∀ ψ : QZChar (𝔸f K)ˣ, (∀ x : Kˣ, ψ.val (principalIdele x) = 0) → ψ.val a = 0 by
    by_contra h_not
    let π := mk' θ.ker
    have h_closed : IsClosed (π.ker : Set (𝔸f K)ˣ) := by
      have hθ_closed : IsClosed (θ.ker : Set (𝔸f K)ˣ) := isClosed_singleton.preimage hθ
      simpa only [π, ker_mk'] using hθ_closed
    have ha_not : a ∉ π.ker := by simpa [π, ker_mk'] using h_not
    obtain ⟨V, u, hu⟩ := QZChar.exists_openQuotientCharacter π a h_closed ha_not
    let ψ := QZChar.ofOpenQuotient π V u
    have hψ_rat (x : Kˣ) : ψ.val (principalIdele x) = 0 := by
      have hπ : π (principalIdele x) = 1 := (QuotientGroup.eq_one_iff _).2 (hθ_rat x)
      simp [ψ, hπ]
    exact hu (key ψ hψ_rat)
  intro ψ hψ_rat
  -- `ker ψ` is open and contains `Kˣ`, so it has a finite index `n`, and `n` kills `ψ`.
  have hψ_fin : (ker ψ).FiniteIndex := finiteIndex_idele_subgroup_of_isOpen (ker ψ) (isOpen_ker ψ)
    fun x _ ↦ (QZChar.mem_ker_iff_val_eq_zero ψ _).mpr (hψ_rat x)
  have hn : NeZero (ker ψ).index := ⟨hψ_fin.index_ne_zero⟩
  have hψ_pow : ∀ b : (𝔸f K)ˣ, toHom ψ b ^ (ker ψ).index = 1 := by
    simpa using (ker ψ).pow_index_mem
  exact QZChar.apply_eq_zero_of_pow_eq_one_of_artinMap_eq_one Γ ψ hψ_rat hψ_pow ha
/-- The Galois character arising from an idele character trivial on principal ideles. -/
noncomputable def artinMapLiftOfPrincipal [IsTotallyComplex K] [T1Space C]
    (θ : (𝔸f K)ˣ →* C) (hθ : Continuous θ) (hθ_rat : ∀ x : Kˣ, θ (principalIdele x) = 1) :
    Γ →* C :=
  artinMapLift Γ θ (artinMap_ker_le_of_principal Γ θ hθ hθ_rat)

/-- The lift is continuous and its values at Artin symbols are the idele character values. -/
lemma artinMapLiftOfPrincipal_spec [IsTotallyComplex K] [T1Space C] (θ : (𝔸f K)ˣ →* C)
    (hθ : Continuous θ) (hθ_rat : ∀ x : Kˣ, θ (principalIdele x) = 1) :
    Continuous (artinMapLiftOfPrincipal Γ θ hθ hθ_rat) ∧
      ∀ (x : (𝔸f K)ˣ) (g : Γ), artinMap Γ x = g → artinMapLiftOfPrincipal Γ θ hθ hθ_rat g = θ x :=
  artinMapLift_spec Γ θ hθ (artinMap_ker_le_of_principal Γ θ hθ hθ_rat)


open NumberFields.OddPart in
variable {Γ} in
/-- Let `Γ` be the Galois group of `Ω/K` and `S` a set of finite places of `K`. The map `x : Γ → B`
is a locally constant homomorphism to the additive group `B`, killed by `m`, and zero on the inertia
groups at the places off `S`. -/
structure OddPart.IsUnramifiedTorsionHom (m : ℕ) {B : Type*} [AddCommGroup B] (x : Γ → B) :
    Prop where
  /-- `x` is locally constant. -/
  isLocallyConstant : IsLocallyConstant x
  /-- `x` is a homomorphism to the additive group `B`. -/
  map_mul (g h : Γ) : x (g * h) = x g + x h
  /-- `m` kills the values of `x`. -/
  nsmul_eq_zero (g : Γ) : m • x g = 0
  /-- `x` vanishes on the inertia group at the chosen place `placeOver v` of `Ω` over each finite
  place `v ∉ S`. -/
  unramified : ∀ v : FinPlace K, v ∉ S → ∀ g : Γ, g ∈ inertiaGroup Γ (placeOver v) → x g = 0

/-- Let `Γ` be the Galois group of `Ω/K` and `S` a set of finite places of `K`. The image under the
Artin map of the group generated by `Kˣ` and the ideles that are `m`-th powers at the places of `S`
and units elsewhere has an index that divides the class number of `K` times the index of the ideles
that are `m`-th powers at `S`. -/
private lemma index_map_artinMap_dvd_classNumber_mul_index (m : ℕ) :
    ((principalIdele.range ⊔ idelesPowAt S m ⊓ idelesUnitOff S).map (artinMap Γ)).index ∣
      classNumber K * (idelesPowAt S m).index := by
  set N : Subgroup (𝔸f K)ˣ := idelesPowAt S m
  set A : Subgroup (𝔸f K)ˣ := principalIdele.range ⊔ N ⊓ idelesUnitOff S
  -- `A ⊔ idelesUnitOff S` contains the kernel of the map `c` to the class group, which is
  -- generated by the principal ideles and the ideles that are units everywhere.
  have h_class : (A ⊔ idelesUnitOff S).index ∣ classNumber K := by
    let c := ideleClassGroup (K := K)
    have hc : c.ker = principalIdele.range ⊔ idelesUnitOff ∅ := ideleClassGroup_ker
    have h_ker_le : c.ker ≤ A ⊔ idelesUnitOff S :=
      hc.trans_le (sup_le_sup le_sup_left (idelesUnitOff_mono (Set.empty_subset S)))
    calc (A ⊔ idelesUnitOff S).index ∣ c.ker.index := index_dvd_of_le h_ker_le
      _ = Nat.card c.range := index_ker c
      _ ∣ Nat.card (ClassGroup (𝓞 K)) := card_subgroup_dvd_card c.range
      _ = classNumber K := Nat.card_eq_fintype_card
  have h_rel : A.relIndex (idelesUnitOff S) ∣ N.relIndex (idelesUnitOff S) := by
    rw [← inf_relIndex_right N]
    exact relIndex_dvd_of_le_left _ le_sup_right
  calc (A.map (artinMap Γ)).index ∣ A.index := index_map_dvd _ (artinMap_surjective Γ)
    _ = (A ⊔ idelesUnitOff S).index * A.relIndex (idelesUnitOff S) := by
      rw [← relIndex_mul_index le_sup_left, relIndex_sup_left, mul_comm]
    _ ∣ classNumber K * N.index :=
      mul_dvd_mul h_class (h_rel.trans (relIndex_dvd_index_of_normal N _))

open NumberFields.OddPart in
/-- Lift the generator of one factor of a supplied cyclic decomposition. -/
def OddPart.detectingPointFromCyclicProduct {C G ι : Type*} [Group C] [DecidableEq ι]
    {n : ι → ℕ}
    (ε : C ≃* ((i : ι) → Multiplicative (ZMod (n i)))) (lift : C → G) (i : ι) : G :=
  lift (ε.symm (mulSingle i (.ofAdd 1)))

open NumberFields.OddPart in
/-- Let `K` be totally complex, `Γ` the Galois group of `Ω/K` and `S` a set of finite places of `K`,
and let the group of finite ideles that are `m`-th powers at the places of `S` have finite index.
There are finitely many points `p i ∈ Γ` and integers `n i ≥ 2`, with `∏ n i` dividing the class
number of `K` times this index, such that every locally constant homomorphism `x` on `Γ` that is
killed by `m` and unramified off `S` (`ClassField.OddPart.IsUnramifiedTorsionHom`) has `n i • x (p i) = 0`,
and is zero if it vanishes at all `p i`. -/
lemma OddPart.exists_detecting_points_hom [IsTotallyComplex K] (m : ℕ)
    (h_finite : (idelesPowAt S m).index ≠ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → Γ) (n : ι → ℕ),
      -- (a) the orders `n i` are at least `2`
      (∀ i : ι, 2 ≤ n i) ∧
      -- (b) their product is bounded
      ∏ i : ι, n i ∣ classNumber K * (idelesPowAt S m).index ∧
      -- (c) a locally constant homomorphism `x`, killed by `m` and unramified off `S`, has
      -- `n i • x (p i) = 0` and is determined by its values at the `p i`
      ∀ {B : Type*} [AddCommGroup B] {x : Γ → B}, IsUnramifiedTorsionHom S m x →
        (∀ i : ι, n i • x (p i) = 0) ∧ ((∀ i : ι, x (p i) = 0) → x = 0) := by
  classical
  -- Let `A` be generated by the principal ideles and the ideles that are `m`-th powers at `S` and
  -- units off `S`, and `H` its image under the Artin map. The quotient of `Γ^ab` by `H` is finite,
  -- so a product of cyclic groups of orders `n i`. For every `f : B →+ ℚ/ℤ` the character `f ∘ x`
  -- factors through the quotient, and these `f` separate the points of `B`.
  set A : Subgroup (𝔸f K)ˣ := principalIdele.range ⊔ idelesPowAt S m ⊓ idelesUnitOff S
  set H : Subgroup (TopologicalAbelianization Γ) := A.map (artinMap Γ)
  have h_index : H.index ∣ classNumber K * (idelesPowAt S m).index :=
    index_map_artinMap_dvd_classNumber_mul_index Γ S m
  have hQ_fin : Finite (TopologicalAbelianization Γ ⧸ H) := finite_of_card_ne_zero
    (ne_zero_of_dvd_ne_zero (mul_ne_zero (classNumber_pos K).ne' h_finite) h_index)
  obtain ⟨ι, hι, n, hn, ⟨ε⟩⟩ : ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ), (∀ i : ι, 1 < n i) ∧
      Nonempty ((TopologicalAbelianization Γ ⧸ H) ≃* ((i : ι) → Multiplicative (ZMod (n i)))) :=
    CommGroup.equiv_prod_multiplicative_zmod_of_finite _
  -- `p i` is a representative in `Γ` of a representative in `Γ^ab` of the generator of factor `i`
  let p := OddPart.detectingPointFromCyclicProduct ε (fun x ↦ x.out.out : _ → Γ)
  have hn_ne (i : ι) : NeZero (n i) := ⟨(Nat.zero_lt_of_lt (hn i)).ne'⟩
  have h_card : H.index = ∏ i : ι, n i :=
    calc H.index = Nat.card ((i : ι) → Multiplicative (ZMod (n i))) := Nat.card_congr ε.toEquiv
      _ = ∏ i : ι, n i := by simp
  refine ⟨ι, hι, p, n, hn, by rwa [← h_card], fun {B} hB x hx ↦ ?_⟩
  -- The character `f ∘ x` kills `H`: by Artin reciprocity, `χ ∘ artinMap` kills `A` as soon as `χ`
  -- kills complex conjugations (`K` has none), is killed by `m` and is unramified off `S`.
  let χ (f : B →+ QZ) : QZChar Γ :=
    ⟨f ∘ x, (hx.isLocallyConstant.comp f).continuous, by simp [hx.map_mul]⟩
  have h_ker (f : B →+ QZ) {a : TopologicalAbelianization Γ} (ha : ε (mk a) = 1) :
      abelianLift (χ f) a = 1 := by
    have h_conj (c : Γ) (hc : IsComplexConj c) : (χ f).val c = 0 :=
      (hc.false_of_isTotallyComplex (K := K)).elim
    have h_decomp (w : FinPlace K) (_hw : w ∈ S) (g : Γ) (_hg : g ∈ decompGroup Γ (placeOver w)) :
        m • (χ f).val g = 0 := by simp [χ, ← map_nsmul, hx.nsmul_eq_zero]
    have h_inertia (w : FinPlace K) (hw : w ∉ S) (g : Γ) (hg : g ∈ inertiaGroup Γ (placeOver w)) :
        (χ f).val g = 0 := by simp [χ, hx.unramified w hw g hg]
    have h_le : H ≤ (abelianLift (χ f)).ker := map_le_iff_le_comap.mpr
      (sup_le_ker_abelianLift_artinMap S m (χ f) h_conj h_decomp h_inertia)
    exact h_le ((QuotientGroup.eq_one_iff a).mp (ε.map_eq_one_iff.mp ha))
  refine ⟨fun i ↦ eq_zero_of_forall_hom_eq_zero fun f ↦ ?_,
    fun h_zero ↦ funext fun g ↦ eq_zero_of_forall_hom_eq_zero fun f ↦ ?_⟩
  · -- `p i ^ n i` lies in `H`
    have h_pow : ε (mk (mk (p i) ^ n i)) = 1 := by
      simp [p, OddPart.detectingPointFromCyclicProduct, ← mulSingle_pow, ← ofAdd_nsmul, ZMod.natCast_self]
    simpa [χ, ← ofAdd_nsmul, ← map_nsmul] using h_ker f h_pow
  · -- modulo `H`, `g` is a product of powers of the `p i`
    have h_prod : ε (mk (mk g / ∏ i, mk (p i) ^ (ε (mk g) i).toAdd.valMinAbs)) = 1 := by
      ext
      simp [p, OddPart.detectingPointFromCyclicProduct, mulSingle, update]
    simpa [χ, h_zero] using h_ker f h_prod

end ExistenceTheorem

end ClassField
