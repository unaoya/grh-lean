module

public import NumberTheory.NumberFields.Adelic.Adeles.IdeleModulus
public import NumberTheory.ClassField.LocalDuality.DualityInequality
public import NumberTheory.ClassField.Local.GlobalArtinMap
public import NumberTheory.ClassField.Local.ArtinMap

/-!
# The image of the local Artin map

Local reciprocity gives density and identifies the image using inertia and Frobenius.
The map to the abelianised global group agrees with the local symbol used by the global Artin map.

## Relation to the literature

Known; see J.-P. Serre, *Local Fields* (1979), XII–XIV, and J. S. Milne,
*Class Field Theory* (v4.03), I and III.2.
-/

open NumberFields

@[expose] public section


noncomputable section

namespace ClassField

open Filter WithZero Units Module LinearMap Subgroup Cohomology DFunLike QZChar
  IsProGalois Valued
open scoped Classical

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] {w : FinPlace K}

section

variable [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
  {A : ClosurePlace} (h : IsPlaceOver A w)

section  -- declarations of `NumberFields.IsPlaceOver`
open NumberFields.IsPlaceOver

include h
/-! ### The image of the local Artin map -/

/-- If `A` lies over `w`, the local Artin map `ClassField.localArtin Γ A w` from `K_w^×` to the abelianised
decomposition group of `A` has dense range.

A consequence of the local reciprocity law, stating only that the image is dense. -/
lemma _root_.NumberFields.IsPlaceOver.denseRange_localArtin : DenseRange (localArtin Γ A w) := by
  -- By duality it is enough that a character `χ` killing the closure of the range is zero.
  obtain ⟨p, hp_prime, alg, j, ⟨emb⟩⟩ := h.exists_isCompletionEmb Γ
  rintro ⟨g⟩
  refine mem_of_forall_abelianLift (localArtin Γ A w).range.isClosed_topologicalClosure
    (g : TopologicalAbelianization (decompGroup Γ A)) fun χ hχ ↦ ?_
  -- The formula `classOfInvariant (χ (Art x)) = -(χ, x)` makes all classes `(χ, x)` vanish.
  have h_cyc (x : Additive (LocField w)ˣ) :
      cyclicClass unitsRep χ (DiscreteUnits.ofBase (decompGroup Γ A) (PadicAlgCl p) x) = 0 := by
    simpa [hχ _ (subset_closure ⟨x.toMul, rfl⟩)] using
      (h.isLocalArtin_localArtin emb).left χ x.toMul
  have h_zero : χ.val g = 0 :=
    char_eq_zero_of_cyclicClass_eq_zero (k := LocField w) (A := intQpBar p) h_cyc g
  simp [abelianLift_mk, h_zero]

/-- The local Artin symbol of a uniformiser of `K_w` is the class of the inverse of a Frobenius
element at `A`. This is the clause on uniformisers of the local reciprocity law, for completions of
number fields. -/
lemma _root_.NumberFields.IsPlaceOver.exists_isFrob_localArtin_eq_inv {x : (LocField w)ˣ} (hx : v x.val = exp (-1)) :
    ∃ s : decompGroup Γ A, IsFrob A w.q s.val ∧ localArtin Γ A w x = s⁻¹ := by
  obtain ⟨p, p_prime, algebra_w, j, ⟨emb⟩⟩ := h.exists_isCompletionEmb Γ
  obtain ⟨s, hs, s_art⟩ := (h.isLocalArtin_localArtin emb).left.exists_frob_of_isUniformiser
    (emb.isUniformiser_iff.mpr hx)
  -- A Frobenius for `intQpBar p` in `ℚ̄_p` is one for `A = (intQpBar p).comap j`, for the same `q`.
  have frob : IsFrob ((intQpBar p).comap j) (residueCard (LocField w) (intQpBar p)) s.val :=
    hs.map emb.equivariant
  exact ⟨s, by rwa [emb.comap_eq, emb.residueCard_eq] at frob, s_art⟩

/-- Divide the Frobenius symbols of the two uniformisers to represent the symbol of the unit. -/
def _root_.NumberFields.IsPlaceOver.unitArtinRepresentative (φ ψ : decompGroup Γ A) : decompGroup Γ A :=
  ψ⁻¹ * φ

omit h in
/-- The difference of the two Frobenii lies in inertia and represents the unit's symbol. -/
lemma _root_.NumberFields.IsPlaceOver.unitArtinRepresentative_spec {x : (LocField w)ˣ} {φ ψ : decompGroup Γ A}
    (hφ : IsFrob A w.q φ.val) (hψ : IsFrob A w.q ψ.val)
    (φ_art : localArtin Γ A w (uniformizer w) = φ⁻¹)
    (ψ_art : localArtin Γ A w (x * uniformizer w) = ψ⁻¹) :
    ↑(unitArtinRepresentative φ ψ) ∈ inertiaGroup Γ A ∧
      localArtin Γ A w x = unitArtinRepresentative φ ψ := by
  rw [map_mul, φ_art] at ψ_art
  exact ⟨hψ.inv_mul_mem_inertiaGroup hφ,
    by simpa [unitArtinRepresentative] using eq_mul_of_mul_inv_eq ψ_art⟩

/-- The local Artin symbol of a unit of `K_w` is the class of an element of the inertia group of
`A`. This is the clause on units of the local reciprocity law, for completions of number fields. -/
lemma _root_.NumberFields.IsPlaceOver.exists_mem_inertiaGroup_localArtin_eq {x : (LocField w)ˣ} (hx : v x.val = 1) :
    ∃ s : decompGroup Γ A, ↑s ∈ inertiaGroup Γ A ∧ localArtin Γ A w x = s := by
  -- The uniformisers `uniformizer w` and `x * uniformizer w` have symbols `φ⁻¹` and `ψ⁻¹` with `φ`,
  -- `ψ` Frobenii, so `x` has symbol `ψ⁻¹ * φ`, which lies in inertia.
  obtain ⟨φ, hφ, φ_art⟩ := h.exists_isFrob_localArtin_eq_inv (Γ := Γ) (v_uniformizer w)
  obtain ⟨ψ, hψ, ψ_art⟩ :=
    h.exists_isFrob_localArtin_eq_inv (Γ := Γ) (x := x * uniformizer w) (by simpa)
  exact ⟨unitArtinRepresentative φ ψ, unitArtinRepresentative_spec hφ hψ φ_art ψ_art⟩

/-- Restore the prescribed order of the preimage by multiplying by the power of the uniformiser. -/
noncomputable def _root_.NumberFields.IsPlaceOver.localArtinPreimageOfUnit (w : FinPlace K) (u : (LocField w)ˣ) (n : ℕ) : (LocField w)ˣ :=
  u * uniformizer w ^ n

/-- Let `g⁻¹` stabilise `A` and act on residues as `x ↦ x ^ q ^ n`, where `q` is the residue order
of `w`. Then the class of `g` is the local Artin symbol of an element of `K_wˣ` of order `n`.

This is the surjectivity part of the local reciprocity law, onto the image of the elements of the
Weil group of non-negative degree. -/
lemma _root_.NumberFields.IsPlaceOver.exists_localArtin_eq_of_isFrob_pow {g : Γ} {n : ℕ} (hg : IsFrob A (w.q ^ n) g⁻¹) :
    ∃ x : (LocField w)ˣ, v x.val = exp (-(n : ℤ)) ∧
      localArtin Γ A w x = (⟨g, inv_mem_iff.mp hg.left⟩ : decompGroup Γ A) := by
  obtain ⟨local_galois, q_eq, -⟩ := h.isLocalGalois_and_residueCard_eq_and_isUniformiser Γ
  obtain ⟨φ, hφ : IsFrob A w.q φ.val, φ_art : localArtin Γ A w (uniformizer w) = φ⁻¹⟩ :=
    h.exists_isFrob_localArtin_eq_inv (Γ := Γ) (v_uniformizer w)
  -- `s = g φ ^ n` lies in inertia. If it is the symbol of a unit `u`, take
  -- `x = u * uniformizer w ^ n`.
  let s : decompGroup Γ A := ⟨g, inv_mem_iff.mp hg.left⟩ * φ ^ n
  have s_mem : s.val ∈ inertiaGroup Γ A := by simpa [s] using hg.inv_mul_mem_inertiaGroup (hφ.pow n)
  let H : Subgroup (TopologicalAbelianization (decompGroup Γ A)) :=
    ((idelesUnitOff ∅).map (ideleAt w)).map (localArtin Γ A w)
  suffices s_mem_H : ↑s ∈ H by
    obtain ⟨u, ⟨a, ha_unit, rfl⟩, hu_art⟩ := s_mem_H
    have hu_val : v (ideleAt w a).val = 1 := mem_idelesUnitOff.mp ha_unit w (Set.notMem_empty w)
    exact ⟨localArtinPreimageOfUnit w (ideleAt w a) n,
      by simp [localArtinPreimageOfUnit, hu_val],
      by simp [localArtinPreimageOfUnit, hu_art, φ_art, s]⟩
  -- The image `H` of the units is compact; test against a character `χ` that kills it.
  have H_compact : IsCompact H.carrier :=
    (isCompact_idelesUnitOff_empty.image (continuous_ideleAt w)).image
      (continuous_hom_locField_units _)
  refine mem_of_forall_abelianLift H_compact.isClosed _ fun χ hχ ↦ ?_
  -- The `ψ` that kills inertia and has `ψ φ = χ φ` agrees with `χ` on the symbols of
  -- `uniformizer w` and of all units, hence on the dense range of `localArtin`; so `χ s = ψ s = 0`.
  have hφ_residue : IsFrob A (residueCard (fixedFieldOf (K := K) (decompGroup Γ A)) A) φ := by
    rwa [q_eq]
  let ψ := unramifiedChar hφ_residue (χ.val φ)
  have ψ_unr : ∀ t ∈ inertiaGroup (decompGroup Γ A) A, ψ.val t = 0 :=
    (unramifiedChar_spec hφ_residue (χ.val φ)).1
  have ψ_frob : ψ.val φ = χ.val φ :=
    (unramifiedChar_spec hφ_residue (χ.val φ)).2
  let E : Subgroup (LocField w)ˣ :=
    ((abelianLift ψ).eqLocus (abelianLift χ)).comap (localArtin Γ A w)
  have unif_mem : uniformizer w ∈ E := by simpa [E, φ_art]
  have unit_mem (u : (LocField w)ˣ) (hu : v u.val = 1) : u ∈ E := by
    obtain ⟨t, ht, t_art⟩ := h.exists_mem_inertiaGroup_localArtin_eq (Γ := Γ) hu
    have hψu : abelianLift ψ (localArtin Γ A w u) = 1 := by
      rw [t_art]
      exact ψ_unr t ht
    have hχu : abelianLift χ (localArtin Γ A w u) = 1 :=
      hχ _ ⟨u, ⟨locIdele w u, locIdele_mem_idelesUnitOff hu, ideleAt_locIdele ..⟩, rfl⟩
    exact hψu.trans hχu.symm
  -- Every `x` is a unit times a power of `uniformizer w`.
  have cancel_log (x : (LocField w)ˣ) : v x.val * exp (-(v x.val).log) = 1 := by
    rw [exp_neg, exp_log (by simp), mul_inv_cancel₀ (by simp)]
  have mem_E (x : (LocField w)ˣ) : x ∈ E :=
    (mul_mem_cancel_right (zpow_mem unif_mem (v x.val).log)).mp
      (unit_mem _ (by simpa using cancel_log x))
  have agree : ∀ σ : TopologicalAbelianization (decompGroup Γ A),
      abelianLift ψ σ = abelianLift χ σ := h.denseRange_localArtin.eq mem_E
  exact (agree s).symm.trans (ψ_unr s s_mem)

/-- For a place `A` of `Ω` lying over the finite place `w` of the number field `K` (hypothesis `h`),
with `Γ` the Galois group of `Ω/K`, every `g` in the inertia group of `A` is hit by the local Artin
map on units. That is, there is a unit `x` of the completion `K_w` with `v x = 1` whose local Artin
symbol `localArtin Γ A w x` equals the image of `g` in the abelianised decomposition group of
`A`. -/
lemma _root_.NumberFields.IsPlaceOver.exists_localArtin_eq_of_mem_inertiaGroup {g : Γ} (hg : g ∈ inertiaGroup Γ A) :
    ∃ x : (LocField w)ˣ, v x.val = 1 ∧
      localArtin Γ A w x = (⟨g, hg.left⟩ : decompGroup Γ A) :=
  h.exists_localArtin_eq_of_isFrob_pow (n := 0) (inv_mem hg : IsFrob A 1 g⁻¹)

/-- For a place `A` of `Ω` lying over the finite place `w` of the number field `K` (hypothesis `h`),
with `Γ` the Galois group of `Ω/K`, suppose `g⁻¹` is an arithmetic Frobenius at `A`, i.e.
`IsFrob A w.q g⁻¹` with `w.q` the size of the residue field. Then there is a uniformiser `x` of the
completion `K_w` (`v x = exp (-1)`) whose local Artin symbol `localArtin Γ A w x` equals
the image of `g` in the abelianised decomposition group of `A`. -/
lemma _root_.NumberFields.IsPlaceOver.exists_localArtin_eq_of_isFrob {g : Γ} (hg : IsFrob A w.q g⁻¹) :
    ∃ x : (LocField w)ˣ, v x.val = exp (-1) ∧
      localArtin Γ A w x = (⟨g, inv_mem_iff.mp hg.left⟩ : decompGroup Γ A) :=
  h.exists_localArtin_eq_of_isFrob_pow (n := 1) (by rwa [pow_one])

/-- Let `g⁻¹` stabilise `A` and act on residues as `x ↦ x ^ q`, where `q = w.q ^ n`. Then the class
of `g` is the local Artin symbol of an element of `K_wˣ` of order `n`.

This is one inclusion of the local reciprocity law's description of the image of the Artin map:
classes of Weil group elements are attained. It covers completions of number fields and one sign of
the Frobenius exponent. -/
lemma _root_.NumberFields.IsPlaceOver.exists_localArtin_eq {q : ℕ} {g : Γ} (hg : IsFrob A q g⁻¹) (n : ℕ)
    (hq : q = w.q ^ n := by simp) :
    ∃ x : (LocField w)ˣ, v x.val = exp (-(n : ℤ)) ∧
      localArtin Γ A w x = (⟨g, inv_mem_iff.mp hg.left⟩ : decompGroup Γ A) :=
  h.exists_localArtin_eq_of_isFrob_pow (by rwa [← hq])

/-! ### The map to the abelianised global group -/

/-- Let `A` lie over `w` and let the local Artin symbol of `x` be the class of `g` in the
abelianised decomposition group of `A`. Then `ClassField.artinAt Γ w x` is the class of `g` in the
abelianisation of `Γ`: `ClassField.artinAt Γ w` may be computed at any place over `w`. -/
lemma _root_.NumberFields.IsPlaceOver.artinAt_eq_of_localArtin_eq {x : (IsDedekindDomain.HeightOneSpectrum.adicCompletion K w)ˣ}
    {g : decompGroup Γ A} (hg : localArtin Γ A w x = g) :
    artinAt Γ w x = g := by
  -- The chosen place above `w` is a conjugate of `A`: `ht : t • A = placeOver w`.
  obtain ⟨t, ht⟩ := h.exists_smul Γ w.isPlaceOver_placeOver
  -- `rw!` because the place occurs in the type of the decomposition group.
  rw! [ClassField.artinAt, ← ht, smul_eq_comap]
  -- The local norm from `K_w` to itself is the identity, as the idele norm of `K / K` is.
  have h_at_w : adeleNorm K K (finAdeleIncl K K (locIdele w x).val) w =
      ((locIdele w x).val ^ finrank K K) w :=
    congrArg (fun a : 𝔸f K ↦ a w) (adeleNorm_finAdeleIncl K K (locIdele w x).val)
  have norm_self : x = localNorm K w x := by
    show x = ideleAt w (Units.map (adeleNorm K K) (locIdele w x))
    refine Units.ext ?_
    simpa [finAdeleIncl, ideleAt] using h_at_w.symm
  -- Transport of the local symbol along `t` is the case `k = K` of norm compatibility: the symbol
  -- of `x` at the conjugate place is the class of `t * g * t⁻¹`.
  let τ : Ω →+* Ω := MulSemiringAction.toRingHom Γ Ω t⁻¹
  have hτ : ∀ (g : Γ) (x : Ω), τ ((MulAut.conj t).toMonoidHom g • x) = g • τ x := by
    simp [τ, mul_smul]
  obtain ⟨h_conj_mem, h_conj⟩ : ∃ h_mem : t * g * t⁻¹ ∈ decompGroup Γ (A.comap τ),
      localArtin Γ (A.comap τ) (w.below K) (localNorm K w x) = ⟦⟨t * g * t⁻¹, h_mem⟩⟧ :=
    ⟨_, (h.isNormCompatible _ τ hτ (by simp [τ])).localArtin_localNorm hg⟩
  rw [← norm_self] at h_conj
  -- Conjugate elements have the same class in the abelianisation. (`congrArg _`: the map is the one
  -- of `ClassField.artinAt`, and `h_conj` is stated at `w.below K`, which is `w` only after unfolding.)
  exact (congrArg _ h_conj).trans (mul_inv_cancel_comm (t : TopologicalAbelianization Γ) g)

/-- Let `A` lie over `w`. The value of a character `χ` of `Γ` at `ClassField.artinAt Γ w x` equals the
value of its restriction `QZChar.comap (subgroupIncl _) χ` to the decomposition group of `A` at
the local symbol of `x`. -/
lemma _root_.NumberFields.IsPlaceOver.abelianLift_artinAt (χ : ↥(QZChar Γ))
    (x : (IsDedekindDomain.HeightOneSpectrum.adicCompletion K w)ˣ) :
    abelianLift χ (ClassField.artinAt Γ w x) =
      abelianLift (QZChar.comap (subgroupIncl (decompGroup Γ A)) χ) (localArtin Γ A w x) := by
  obtain ⟨g, hg⟩ := Quot.exists_rep (localArtin Γ A w x)
  rw [h.artinAt_eq_of_localArtin_eq hg.symm, ← hg]
  -- Both sides are `χ g`.
  rfl

/-- Let `A` lie over `w`, `χ` a character of `Γ` and `x` in `K^×`. The class (`classOfInvariant` of
the decomposition field) with invariant the value of `χ` at `ClassField.artinAt Γ w x` is minus the
restriction (`resH2`) to the decomposition group of `A` of the global class `(χ, x) = δχ ∪ x` in
`H²(Γ, Ω^×)`. -/
lemma _root_.NumberFields.IsPlaceOver.abelianLift_artinAt_principal (χ : ↥(QZChar Γ)) (x : Kˣ) :
    classOfInvariant (decompGroup Γ A) (fixedFieldOf (decompGroup Γ A)) A
        (abelianLift χ (ClassField.artinAt Γ w (ideleAt w (principalIdele x)))).toAdd =
      -(unitsModule Γ).resH2 (decompGroup Γ A)
        (cyclicClass (unitsModule Γ).ρ χ (DiscreteUnits.ofBase Γ Ω (Additive.ofMul x))) := by
  obtain ⟨p, hp_prime, alg, j, ⟨emb⟩⟩ := h.exists_isCompletionEmb Γ
  rw [h.abelianLift_artinAt]
  -- The formula over the decomposition field, for the restriction of `χ`; restricting `(χ, x)` is
  -- the same as pairing the restricted character with `x`.
  exact (h.isLocalArtin_localArtin emb).right (QZChar.comap (subgroupIncl (decompGroup Γ A)) χ) x

/-- Let `A` lie over `w`, `χ` a character of `Γ` and `x` in `K^×`. Then `χ` kills
`ClassField.artinAt Γ w x` if and only if the global class `(χ, x) = δχ ∪ x` restricts to zero on the
decomposition group of `A`. -/
lemma _root_.NumberFields.IsPlaceOver.abelianLift_artinAt_eq_one_iff {χ : ↥(QZChar Γ)} {x : Kˣ} :
    abelianLift χ (ClassField.artinAt Γ w (ideleAt w (principalIdele x))) = 1 ↔
      (unitsModule Γ).resH2 (decompGroup Γ A)
        (cyclicClass (unitsModule Γ).ρ χ (DiscreteUnits.ofBase Γ Ω (Additive.ofMul x))) = 0 := by
  -- `classOfInvariant` is injective, so the left side says that the class in
  -- `abelianLift_artinAt_principal` vanishes.
  rw [← neg_eq_zero, ← h.abelianLift_artinAt_principal]
  exact (map_eq_zero_iff _
    (h.isLocalGalois_decompGroup Γ).isClassOfInvariant_classOfInvariant.left).symm

end

end

end ClassField

end
