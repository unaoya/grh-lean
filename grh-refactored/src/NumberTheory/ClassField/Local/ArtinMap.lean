module

public import NumberTheory.NumberFields.Adelic.Adeles.IdeleModulus
public import NumberTheory.ClassField.LocalDuality.InvariantMap
public import NumberTheory.NumberFields.ClassField.Places.DecompositionCompletion

/-!
# The local Artin map and its norm compatibility

The local Artin formula sends a uniformiser to inverse Frobenius. At a finite place of
a number field the formula applies via an embedding into the completed algebraic closure,
and local norms commute with the Artin maps.

## Relation to the literature

Known; see J.-P. Serre, *Local Fields* (1979), XII–XIV, and J. S. Milne,
*Class Field Theory* (v4.03), I and III.2.
-/

open ClassField FormalSeries NumberFields

namespace NumberFields.IsPadicAt
end NumberFields.IsPadicAt

@[expose] public section


noncomputable section

/-!
## The local Artin map on uniformisers

One property of a homomorphism `F` with `ClassField.IsLocalArtin Γ k A F`, the local Artin map of a local
field `k` with absolute Galois group `Γ` (`NumberFields.IsLocalGalois`).
-/

section LocalArtinMap

open QuotientGroup

/-- Correct a Frobenius representative by the supplied inertia element. -/
def ClassField.frobeniusCorrectedByInertia {Γ : Type*} [Group Γ] (φ τ : Γ) : Γ :=
  φ * τ

/-- The corrected Frobenius represents the prescribed abelian symbol. -/
lemma ClassField.frobeniusCorrectedByInertia_spec {Γ Ω : Type} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [Field Ω] [MulSemiringAction Γ Ω] {A : ValuationSubring Ω} {q : ℕ} {φ τ : Γ}
    {z : TopologicalAbelianization Γ} (hφ : IsFrob A q φ) (hτ : τ ∈ inertiaGroup Γ A)
    (h_eq : mk' (commutator Γ).topologicalClosure τ = ↑φ⁻¹ / z) :
    IsFrob A q (frobeniusCorrectedByInertia φ τ) ∧ z = ↑(frobeniusCorrectedByInertia φ τ)⁻¹ := by
  refine ⟨by simpa [frobeniusCorrectedByInertia] using hφ.mul_iff.mpr hτ, ?_⟩
  calc z = ↑φ⁻¹ / mk' (commutator Γ).topologicalClosure τ := by rw [h_eq, div_div_cancel]
    _ = ↑(frobeniusCorrectedByInertia φ τ)⁻¹ := by
      simp [frobeniusCorrectedByInertia, div_eq_mul_inv, mul_comm]

/-- Let `F` be a local Artin map of the local field `k` (`ClassField.IsLocalArtin`) and `π` a uniformiser
of `k`. Then `F π` is the class of `φ⁻¹` for some arithmetic Frobenius `φ` (`NumberFields.IsFrob` for
the order of the residue field of `k`). -/
lemma ClassField.IsLocalArtin.exists_frob_of_isUniformiser {Γ k Ω : Type} [Group Γ] [TopologicalSpace Γ]
    [Field k] [Field Ω] [Algebra k Ω] [MulSemiringAction Γ Ω] {A : ValuationSubring Ω}
    [L : IsLocalGalois Γ k A] {π : kˣ} {F : kˣ →* TopologicalAbelianization Γ}
    (hF : IsLocalArtin Γ k A F) (h : IsUniformiser A π.val) :
    ∃ φ : Γ, IsFrob A (residueCard k A) φ ∧ F π = φ⁻¹ := by
  obtain ⟨⟨φ, hφ⟩, -, -⟩ := L.frobenius_spec
  obtain ⟨h_inj, h_unram⟩ := L.isClassOfInvariant_classOfInvariant
  -- An unramified character takes the same value at `φ⁻¹` and at `F π`, so `φ⁻¹ / F π` lies in the
  -- closed image of inertia (characters separate a closed subgroup from a point outside it).
  obtain ⟨τ, hτ, h_eq⟩ :
      ↑φ⁻¹ / F π ∈ (inertiaGroup Γ A).map (mk' (commutator Γ).topologicalClosure) := by
    refine QZChar.mem_of_forall_abelianLift (continuous_mk.isClosedMap _ isClosed_inertiaGroup) _
      fun χ hχ ↦ Multiplicative.ext (h_inj ?_)
    -- `χ` kills inertia, so by `h_unram` the cyclic class of `χ` and `π` is
    -- `classOfInvariant (χ φ)`, as `π` has order one; by `hF` it is also minus
    -- `classOfInvariant (χ (F π))`, and the two cancel.
    simp_all [IsLocalArtin, h.ordRat_eq_one, h_unram _ _ _ hφ _ 1]
  -- Correct `φ` by the element `τ` of inertia: `h_eq` says that the class of `τ` is `φ⁻¹ / F π`.
  exact ⟨frobeniusCorrectedByInertia φ τ, frobeniusCorrectedByInertia_spec hφ hτ h_eq⟩

end LocalArtinMap

/-!
## The local Artin map at a place of a number field

Let `A` be a valuation subring of an algebraically closed `Ω` over the prime `w` of a number field
`K`, with decomposition group `D`. The map `ClassField.localArtin` goes from `K_w^×` to `D^ab` and is
pinned down by `ClassField.IsLocalArtin`: writing `Art` for `ClassField.localArtin Γ A w`,
`χ (Art x) = -inv (χ, x)`, where `inv` is the local invariant (`ClassField.Cohomology.classOfInvariant`
read backwards); so uniformisers go to inverse Frobenii.

`Γ` is the Galois group of `Ω / K`, and `(χ, x)` is the class `cyclicClass _ χ x` in `H²(D, Ω^×)`.
Valuations are multiplicative: `Valued.v x = exp (-n)` says that `x` has order `n` at `w`.
`NumberFields.FinPlace.q w`, written `w.q` or `q`, is the number of elements of the residue field.
-/

namespace ClassField

open Filter WithZero Units Module LinearMap Subgroup Cohomology DFunLike QZChar
  IsProGalois Valued
open scoped Classical

variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] {w : FinPlace K}

/-! ### Continuity of homomorphisms on `K_w^×` -/

/-- For a finite place `w` of a number field `K` and `n ≠ 0`, every subgroup `T` of `K_w^×` that
contains all `n`-th powers is open. -/
lemma isOpen_of_forall_pow_mem {n : ℕ} (hn : n ≠ 0) {T : Subgroup (LocField w)ˣ}
    (h_pow : ∀ y : (LocField w)ˣ, y ^ n ∈ T) :
    T.IsOpen := by
  -- The map `y ↦ y ^ n` has derivative `n ≠ 0` at `1`, so its range is a neighbourhood of `1`.
  let : NontriviallyNormedField (LocField w) := toNontriviallyNormedField (LocField w) _
  have range_mem : Set.range (fun y : LocField w ↦ y ^ n) ∈ nhds (1 ^ n) :=
    ((hasStrictDerivAt_pow n 1).map_nhds_eq (by simpa using hn)).ge range_mem_map
  -- An `n`-th root `y` of a unit `x` is itself a unit.
  refine T.isOpen_of_mem_nhds <| mem_of_superset (continuous_val.tendsto (1 ^ n) range_mem) ?_
  rintro x ⟨y, hy⟩
  have root : x.ofPow y hn hy ^ n = x := ext hy
  simpa [root] using h_pow (x.ofPow y hn hy)

/-- Every homomorphism from `K_w^×` to the topological abelianisation of a profinite group `Γ`
(compact, totally disconnected) is continuous. -/
lemma continuous_hom_locField_units [IsTopologicalGroup Γ] [CompactSpace Γ]
    [TotallyDisconnectedSpace Γ] (f : (LocField w)ˣ →* TopologicalAbelianization Γ) :
    Continuous f := by
  -- For a character `χ`, `ker (abelianLift χ)` is open, so it has finite index `n` and contains all
  -- `n`-th powers. Hence so does the kernel of `abelianLift χ ∘ f`, which is therefore open.
  refine continuous_iff_forall_isOpen_ker_comp.mpr fun χ ↦ ?_
  have ker_open : IsOpen (SetLike.coe (abelianLift χ).ker) :=
    (continuous_abelianLift χ).isOpen_preimage {1} ⟨⟩
  refine isOpen_of_forall_pow_mem (quotient_finite_of_isOpen _ ker_open).card_pos.ne' fun y ↦ ?_
  simpa [Subgroup.index_eq_card] using (abelianLift χ).ker.pow_index_mem (f y)

section

variable [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
  {A : ClosurePlace} (h : IsPlaceOver A w)

/-- The union of all inertia groups in the Galois group of Ω over K at places of Ω above the
places in S. -/
def inertiaAbove (S : Set (FinPlace K)) : Set Gal(Ω/K) :=
  {g : Gal(Ω/K) | ∃ v ∈ S, ∃ A : ClosurePlace, IsPlaceOver A v ∧ g ∈ inertiaGroup Gal(Ω/K) A}

section  -- declarations of `NumberFields.IsPlaceOver`
open NumberFields.IsPlaceOver

include h
/-! ### The defining formula and norms -/

/-- Let `A` lie over the finite place `w` of `K`, and let `emb` embed `K_w` continuously in `ℚ̄_p`
and give an equivariant `K`-embedding `j : Ω → ℚ̄_p` inducing `A` (`NumberFields.IsCompletionEmb`); write `D`
for the decomposition group of `A`. Suppose `f : K_wˣ → D^ab` is a local Artin map for `K_w`,
meaning `IsLocalArtin` holds with invariants taken relative to the valuation ring of `ℚ̄_p`:
`classOfInvariant (χ (f x)) = -cyclicClass χ x` for every continuous character `χ : D → ℚ/ℤ`. Then
the restriction of `f` to `Kˣ` satisfies the same identity for the fixed field of `D`, with
invariants taken relative to `A`, because `j` keeps a uniformiser and the order of the residue field
and so preserves invariants. -/
lemma _root_.NumberFields.IsPlaceOver.isLocalArtin_comp_unitsMap {p : ℕ} [Fact p.Prime] [Algebra (LocField w) (PadicAlgCl p)]
    {j : Ω →+* PadicAlgCl p} (emb : IsCompletionEmb w p Γ A j)
    {f : (LocField w)ˣ →* TopologicalAbelianization (decompGroup Γ A)}
    (hf : IsLocalArtin (decompGroup Γ A) (LocField w) (intQpBar p) f) :
    IsLocalArtin (decompGroup Γ A) (fixedFieldOf (decompGroup Γ A)) A
      (f.comp (Units.map (algebraMap K (LocField w)).toMonoidHom)) := by
  obtain ⟨L, q_eq, -⟩ := h.isLocalGalois_and_residueCard_eq_and_isUniformiser Γ
  obtain ⟨π, hπ, π_unif⟩ := h.exists_uniformiser Γ
  let D := decompGroup Γ A
  intro χ x
  obtain ⟨r, hr⟩ :=
    L.classOfInvariant_bijective.surjective (-cyclicClass _ χ (DiscreteUnits.ofBase D Ω (.ofMul x)))
  -- `π` stays a uniformiser in `K_w`, so its image under `j` has order one.
  have π_unif_w : IsUniformiser (intQpBar p) (algebraMap K (LocField w) π) :=
    emb.isUniformiser_iff.mpr (by rw [v_algebraMap_eq_valuation, hπ])
  have π_ord : ordRat (LocField w) (intQpBar p)
      ((Units.map j).toAdditive (DiscreteUnits.ofBase D Ω (.ofMul π)).val) = 1 :=
    (congrArg _ (ext (emb.map_algebraMap π))).trans (π_unif_w.ordRat_eq_one emb.toIsLocalGalois
      (π := Units.map (algebraMap K (LocField w)).toMonoidHom π))
  obtain ⟨h_inj_w, -⟩ := emb.isClassOfInvariant_classOfInvariant
  have h_card : residueCard (LocField w) (intQpBar p) = residueCard (fixedFieldOf D) A ^ 1 := by
    rw [emb.residueCard_eq, q_eq, pow_one]
  -- The class of invariant `r` goes to the class of invariant `(1 * 1) • r`.
  -- (left untyped: its statement carries the equivariance proof that `pairMapH2` takes)
  have pair :=
    L.pairMapH2_classOfInvariant (L' := emb.toIsLocalGalois) (e := 1) (f := 1) (.id _) j
      emb.comap_eq emb.equivariant ⟨π_unif.ordRat_eq_one L, mod_cast π_ord⟩ h_card r
  rw [mul_one, one_nsmul] at pair
  -- By injectivity of the invariant of `K_w`, it is enough to compare the classes over `ℚ̄_p`.
  refine (congrArg _ (h_inj_w ?_)).trans hr
  -- It remains to see that `j` carries the cocycle of `(χ, x)` over `Ω` to the one over `ℚ̄_p`.
  rw [MonoidHom.comp_apply, hf, ← pair, hr, map_neg, neg_inj]
  -- both are classes of cocycles, which agree as `j` extends the embedding of `K` in `K_w`
  apply congrArg (Quotient.mk _)
  ext
  simp [emb.map_algebraMap]

/-- Let `A` lie over `w` (`h`) and let `emb` embed `K_w`, and `Ω` by `j`, in `ℚ̄_p`, inducing `A`
(`NumberFields.IsCompletionEmb`). Then `f = ClassField.localArtin Γ A w` satisfies `χ (f x) = -inv (χ, x)` for every
character `χ` of the decomposition group: (a) for `x` in `K_w^×`, with the invariant of `K_w` read
in `ℚ̄_p`, relative to its valuation ring `intQpBar p`; (b) for `x` in `K^×`, with the invariant of
the fixed field of the decomposition group.

This is the characterisation of the local Artin map by invariants from the local reciprocity law,
for completions of number fields. -/
lemma _root_.NumberFields.IsPlaceOver.isLocalArtin_localArtin {p : ℕ} [Fact p.Prime] [Algebra (LocField w) (PadicAlgCl p)]
    {j : Ω →+* PadicAlgCl p} (emb : IsCompletionEmb w p Γ A j) :
    let f := localArtin Γ A w
    -- (a)
    IsLocalArtin (decompGroup Γ A) (LocField w) (intQpBar p) f ∧
    -- (b)
    IsLocalArtin (decompGroup Γ A) (fixedFieldOf (decompGroup Γ A)) A
      (f.comp (Units.map (algebraMap K (LocField w)).toMonoidHom)) := by
  obtain ⟨L, -, -⟩ := h.isLocalGalois_and_residueCard_eq_and_isUniformiser Γ
  obtain ⟨h_inj, -⟩ := L.isClassOfInvariant_classOfInvariant
  let D := decompGroup Γ A
  -- Pontryagin duality gives `f` on `K_wˣ` with `χ (f x) = -inv (χ, x)`, the invariant of `K_w`.
  let inv := (AddEquiv.ofBijective _ emb.classOfInvariant_bijective).symm
  obtain ⟨f, hf_lift⟩ := exists_hom_abelianLift_eq
    (((-cyclicClass _).compr₂ inv.toAddMonoidHom).flip.comp
      (DiscreteUnits.ofBase D (K := LocField w) _))
  have hf : IsLocalArtin D (LocField w) (intQpBar p) f := fun χ x ↦ by simp [hf_lift, inv, D]
  -- On `Kˣ`, `f` obeys the formula `P` for the invariant of the decomposition field.
  let ι : Kˣ →* (LocField w)ˣ := map (algebraMap K (LocField w)).toMonoidHom
  let P (f : (LocField w)ˣ →* TopologicalAbelianization D) :=
    IsLocalArtin D (fixedFieldOf D) A (f.comp ι)
  have hf_fix : P f := h.isLocalArtin_comp_unitsMap emb hf
  -- `localArtin` is chosen with this property on `Kˣ`, and `f` shows that a choice exists.
  have spec : P (localArtin Γ A w) :=
    isLocalArtin_localArtin_comp_of_exists Γ A w ⟨f, hf_fix⟩
  -- So `localArtin` and `f` agree on the dense `Kˣ`, and both are continuous.
  have agree : localArtin Γ A w = f := by
    refine ext' <| (continuous_hom_locField_units _).ext_on ((w.denseRange_algebraMap K).preimage
      isOpenMap_val) (continuous_hom_locField_units f) fun y ⟨x, hx⟩ ↦ ?_
    have hy : ι (mk0 x (by grind [ne_zero])) = y := ext hx
    rw [← hy]
    exact abelianization_ext fun χ ↦ h_inj ((spec χ _).trans (hf_fix χ _).symm)
  rw [← agree] at hf
  exact ⟨hf, spec⟩

omit h [Algebra K Ω] in
/-- Let `k` be a number field below `K` and `u` the place of `k` below `w`. The completion `K_w` is
finite over `k_u`, along `NumberFields.locMap`, the map of completions induced by `k → K`, and the local norm
`NumberFields.localNorm k w` is the norm of this extension. -/
lemma _root_.NumberFields.IsPlaceOver.finite_and_localNorm_eq_norm (k : Type) [Field k] [NumberField k] [Algebra k K]
    (w : FinPlace K) :
    letI : Algebra (LocField (w.below k)) (LocField w) := (locMap (algebraMap k K) rfl).toAlgebra
    Module.Finite (LocField (w.below k)) (LocField w) ∧
    ∀ y : (LocField w)ˣ, localNorm k w y = y.map (Algebra.norm (LocField (w.below k))) := by
  set u : FinPlace k := w.below k
  let V := LocField u
  let W := LocField w
  -- `K_w` is the quotient of `k_u ⊗[𝔸f k] 𝔸f K` by the kernel of `π`.
  algebraize [locMap _ (refl u), evalAt u, (locMap _ rfl).comp (evalAt u)]
  let evalAlg : 𝔸f K →ₐ[𝔸f k] LocField w := ⟨evalAt w, by aesop⟩
  let π : TensorProduct (𝔸f k) V (𝔸f K) →ₗ[V] LocField w := evalAlg.toLinearMap.liftBaseChange V
  have π_single (x : LocField w) : π ((1 : V) ⊗ₜ[𝔸f k] singleAdele w x) = x := by aesop
  let ε : (TensorProduct (𝔸f k) V (𝔸f K) ⧸ π.ker) ≃ₗ[V] LocField w :=
    π.quotKerEquivOfSurjective fun x ↦ ⟨_, π_single x⟩
  refine ⟨Finite.equiv ε, fun y ↦ ?_⟩
  -- Multiplication `M` by `locIdele w y` is the identity on `ker π` (the places other than `w`)
  -- and is multiplication by `y` on the quotient, so `det M` is the local norm.
  let M : TensorProduct (𝔸f k) V (𝔸f K) →ₗ[V] TensorProduct (𝔸f k) V (𝔸f K) :=
    (mulLeft (𝔸f k) (locIdele w y).val).baseChange V
  have one_tmul_surj : Function.Surjective (TensorProduct.mk (𝔸f k) V (𝔸f K) 1) :=
    TensorProduct.mk_surjective (R := 𝔸f k) (S := V) (M := 𝔸f K) fun x ↦
      ⟨singleAdele u x, dite_eq_left rfl⟩
  have fixes_ker : ∀ x ∈ π.ker, M x = x := by
    refine one_tmul_surj.forall.mpr fun z hz ↦ ?_
    -- `z` has component `0` at `w`, and `locIdele w y` has component `1` at the other places
    have h_fix : (locIdele w y).val * z = z := ext_iff.mpr ((and_forall_ne w).mp (by aesop))
    exact congrArg (TensorProduct.mk (𝔸f k) V (𝔸f K) 1) h_fix
  have stable : ∀ x ∈ π.ker, M x ∈ π.ker := by grind
  have on_ker : M.restrict stable = 1 :=
    LinearMap.ext fun x ↦ Subtype.ext (fixes_ker x x.property)
  have on_quot : π.ker.mapQ π.ker M stable = ε.symm ∘ₗ Algebra.lmul V W y ∘ₗ ε.symm.symm := by
    ext z
    have h_mul : π ((1 : V) ⊗ₜ[𝔸f k] ((locIdele w y).val * z)) =
        (y : LocField w) * π ((1 : V) ⊗ₜ[𝔸f k] z) := by aesop
    exact ε.eq_symm_apply.mpr h_mul
  -- `det M` is the determinant of multiplication by `y`, and it is the `u`-component of the adelic
  -- norm of `locIdele w y`.
  have h_det : M.det = (Algebra.lmul V W y).det := by
    rw [M.det_eq_det_mul_det π.ker stable, on_ker, on_quot, map_one, one_mul, det_conj]
  exact ext ((det_baseChange _).symm.trans h_det)

open NumberFields.IsPadicAt in
omit h in
/-- Let `j : Ω → Ω` extend `k → K`. An embedding of `K_w` in `ℚ̄_p` that induces `A` along `i`
restricts to an embedding of the completion of `k` below `w` that induces `A.comap j` along
`i ∘ j`. -/
lemma _root_.NumberFields.IsPadicAt.below {k : Type} [Field k] [EmbeddedNumberField k] [Algebra k K]
    {p : ℕ} [Fact p.Prime] [Algebra (LocField w) (PadicAlgCl p)] {i : Ω →+* PadicAlgCl p}
    (h_at : IsPadicAt w p A i) {j : Ω →+* Ω}
    (hj : ∀ x : k, j (algebraMap k Ω x) = algebraMap K Ω (algebraMap k K x)) :
    letI : Algebra (LocField (w.below k)) (PadicAlgCl p) :=
      ((algebraMap (LocField w) (PadicAlgCl p)).comp (locMap (algebraMap k K) rfl)).toAlgebra
    IsPadicAt (w.below k) p (A.comap j) (i.comp j) := by
  let ι : LocField (w.below k) →+* LocField w := locMap (algebraMap k K) rfl

  have ι_comm (x : k) : i (j (algebraMap k Ω x)) =
      algebraMap (LocField w) (PadicAlgCl p) (ι (algebraMap k (LocField (w.below k)) x)) := by
    simp [hj, h_at.map_algebraMap, ι]
  -- the integers of `ℚ̄_p` meet `K_w` in `LocInt w`, and `i` pulls them back to `A`
  have val_eq : (valRingBelow (LocField w) (intQpBar p)).comap ι = LocInt (w.below k) := by
    rw [h_at.valRingBelow_eq]
    exact SetLike.ext fun _ ↦ v_locMap_le_one_iff ..
  let : Algebra (LocField (w.below k)) (PadicAlgCl p) :=
    ((algebraMap (LocField w) (PadicAlgCl p)).comp ι).toAlgebra
  exact
    { continuous := h_at.continuous.comp (continuous_locMap ..)
      valRingBelow_eq := val_eq
      comap_eq := congrArg (·.comap j) h_at.comap_eq
      map_algebraMap := ι_comm }

section Norm

variable {Γ' k : Type} [Group Γ'] [TopologicalSpace Γ'] [Field k] [EmbeddedNumberField k]
  [MulSemiringAction Γ' Ω] [IsProGalois Γ' k Ω] [Algebra k K]

omit h in
/-- Let `K / k` be number fields with Galois groups `Γ` and `Γ'`, and let `ψ : Γ → Γ'` be the map
induced by `j : Ω → Ω`. The local Artin maps at `A` over `w` and at `A.comap j` over the place of
`k` below `w` are compatible with the local norm from `K_w`. -/
structure _root_.ClassField.IsNormCompatible (A : ClosurePlace) (w : FinPlace K) (ψ : Γ →* Γ')
    (j : Ω →+* Ω) (hψ : ∀ (g : Γ) (x : Ω), j (ψ g • x) = g • j x) : Prop where
  /-- If `y` has the symbol `g`, then the norm of `y` has the symbol `ψ g`. -/
  localArtin_localNorm {y : (LocField w)ˣ} {g : decompGroup Γ A} (hy : localArtin Γ A w y = g) :
    localArtin Γ' (A.comap j) (w.below k) (localNorm k w y) =
      (⟨ψ g, decompGroup.map hψ g.property⟩ : decompGroup Γ' (A.comap j))
  /-- If the kernel of `χ` is the image of the decomposition group of `A` under `ψ` and `χ` kills
  the symbol of `x`, then `x` is a local norm. -/
  exists_localNorm_eq {χ : QZChar (decompGroup Γ' (A.comap j))} {x : (LocField (w.below k))ˣ}
    (hχ : ∀ g' : decompGroup Γ' (A.comap j), χ.val g' = 0 ↔ ∃ g : decompGroup Γ A, ψ g = g')
    (hx : abelianLift χ (localArtin Γ' (A.comap j) (w.below k) x) = 1) :
    ∃ y : (LocField w)ˣ, localNorm k w y = x

omit h in
/-- The symbol of a norm, computed in `ℚ̄_p`. Let `emb_w` and `emb_u` embed `K_w` and `k_u`, for the
place `u` of `k` below `w`, in `ℚ̄_p` through `i` and `i ∘ j`, and let `φ` be the inclusion of the
Galois group of `ℚ̄_p` over `K_w` in that over `k_u` (`hφ`, continuous by `φ_cont`). Let the local
norm be the field norm of `K_w` over `k_u` (`norm_eq`), and let both local Artin maps satisfy the
defining formula of `ClassField.IsLocalArtin` (`art_w`, `art_u`). If `y` in `K_w^×` has the symbol `g`,
then its local norm has the symbol `φ g`. -/
lemma _root_.NumberFields.IsPlaceOver.localArtin_localNorm_eq_of_isCompletionEmb {p : ℕ} [Fact p.Prime]
    [Algebra (LocField (w.below k)) (LocField w)]
    [Module.Finite (LocField (w.below k)) (LocField w)]
    [Algebra (LocField w) (PadicAlgCl p)] [Algebra (LocField (w.below k)) (PadicAlgCl p)]
    [IsScalarTower (LocField (w.below k)) (LocField w) (PadicAlgCl p)]
    {i : Ω →+* PadicAlgCl p} (emb_w : IsCompletionEmb w p Γ A i) {j : Ω →+* Ω}
    (emb_u : IsCompletionEmb (w.below k) p Γ' (A.comap j) (i.comp j))
    (φ : decompGroup Γ A →* decompGroup Γ' (A.comap j)) (φ_cont : Continuous φ)
    (hφ : ∀ (g : decompGroup Γ A) (x : PadicAlgCl p), φ g • x = g • x)
    (norm_eq : ∀ y : (LocField w)ˣ,
      localNorm k w y = y.map (Algebra.norm (LocField (w.below k))))
    (art_u : IsLocalArtin (decompGroup Γ' (A.comap j)) (LocField (w.below k)) (intQpBar p)
      (localArtin Γ' (A.comap j) (w.below k)))
    (art_w : IsLocalArtin (decompGroup Γ A) (LocField w) (intQpBar p) (localArtin Γ A w))
    {y : (LocField w)ˣ} {g : decompGroup Γ A} (hy : localArtin Γ A w y = g) :
    localArtin Γ' (A.comap j) (w.below k) (localNorm k w y) =
      ((φ g : decompGroup Γ' (A.comap j)) :
        TopologicalAbelianization (decompGroup Γ' (A.comap j))) := by
  -- Write `(χ|_U, y)` as the restriction of the class of invariant `r` over `k_u`, where `U` is
  -- the image of `φ`. Corestriction gives `inv (χ, N y) = n r` with `n` the index of `U`, and
  -- restriction multiplies invariants by `n`, so `inv (χ ∘ φ, y) = n r` over `K_w` as well.
  let V := LocField (w.below k)
  let W := LocField w
  let D := decompGroup Γ A
  let D' := decompGroup Γ' (A.comap j)
  have inj_u : Function.Injective (classOfInvariant D' V (intQpBar p)) :=
    emb_u.isClassOfInvariant_classOfInvariant.left
  have inj_w : Function.Injective (classOfInvariant D W (intQpBar p)) :=
    emb_w.isClassOfInvariant_classOfInvariant.left
  have gal_W : IsProGalois D W (PadicAlgCl p) := emb_w.toIsProGalois
  have gal_V : IsProGalois D' V (PadicAlgCl p) := emb_u.toIsProGalois
  -- The image `U` of `φ` is open, and it is the Galois group of `ℚ̄_p` over `K_w`.
  let U : OpenSubgroup D' :=
    ⟨φ.range, (isOpenEmbedding_galois_restrict (L := W) φ hφ).isOpen_range⟩
  have U_open : Fact (IsOpen U.toSubgroup.carrier) := ⟨U.isOpen'⟩
  obtain ⟨-, range_eq, -⟩ := isClosedEmbedding_galois_restrict (L := W) φ hφ
  have gal_U : IsProGalois φ.range W (PadicAlgCl p) := of_fixingSubgroup_eq (K := V) range_eq.symm
  refine abelianization_ext fun χ ↦ Multiplicative.ext (inj_u ?_)
  let Φ : D →ₜ* D' := ⟨φ, φ_cont⟩
  obtain ⟨r, hr⟩ := emb_u.exists_resH2_classOfInvariant_eq U
    (cyclicClass _ (comap (subgroupIncl U.1) χ) (DiscreteUnits.ofBase _ _ (.ofMul y)))
  have cor : cyclicClass _ χ (DiscreteUnits.ofBase _ _ (.ofMul (y.map (Algebra.norm V)))) =
      classOfInvariant D' V (intQpBar p) (U.1.index • r) :=
    (DiscreteModule.cyclicClass_corestrictH0 U χ _ (corestrictH0_ofBase_eq_norm U y) _ hr).trans
      (map_nsmul (classOfInvariant D' V (intQpBar p)) U.1.index r).symm
  -- `e` and `f` are the ramification index and residue degree of `K_w` over `k_u`; `e f = [D' : U]`
  have h_data := (emb_u.of_finite U W).ramificationData.1
  have unif_ord : ordRat (LocField (w.below k)) (intQpBar p)
      (DiscreteUnits.ofBase D' (PadicAlgCl p) (.ofMul (uniformizer (w.below k)))) = 1 :=
    (emb_u.isUniformiser_iff.mpr (v_uniformizer (w.below k))).ordRat_eq_one emb_u.toIsLocalGalois
  have res : cyclicClass _ (comap Φ χ) (DiscreteUnits.ofBase _ _ (.ofMul y)) =
      classOfInvariant D W (intQpBar p) (U.1.index • r) := by
    rw [← h_data.mul_eq, ← emb_u.pairMapH2_classOfInvariant Φ (.id _) rfl hφ
      ⟨unif_ord, by simp [h_data.ordRat_eq, unif_ord]⟩ h_data.residueCard_eq r]
    -- Pulling back along `φ` is restriction to `U` followed by the isomorphism onto `U`.
    let Φ' : D →ₜ* U.1 := ⟨φ.rangeRestrict, φ_cont.subtype_mk _⟩
    refine (congrArg (pairMapH2 (ρ' := unitsRep) Φ' .id fun g _ ↦ DiscreteUnits.ext (hφ g _))
      hr).symm.trans ?_
    obtain ⟨z, hz⟩ := Quot.exists_rep (classOfInvariant D' V (intQpBar p) r)
    rw [← hz]
    rfl
  -- So `χ` at the symbol of the norm of `y` and at `φ (Art y)` both have invariant `-n r`, over
  -- `k_u` and over `K_w`.
  have h_norm : classOfInvariant D' V (intQpBar p)
      (abelianLift χ (localArtin Γ' (A.comap j) (w.below k) (localNorm k w y))).toAdd =
        -classOfInvariant D' V (intQpBar p) (U.1.index • r) := by
    rw [norm_eq, art_u, cor]
  have h_sym : classOfInvariant D W (intQpBar p)
    (abelianLift (comap Φ χ) (localArtin Γ A w y)).toAdd =
      -classOfInvariant D W (intQpBar p) (U.1.index • r) := by
    rw [art_w, res]
  rw [h_norm, ← map_neg]
  congr 1
  apply inj_w
  rw [map_neg, ← h_sym, hy]
  -- `comap Φ χ` at `g` is `χ` at `φ g`, by definition
  rfl

/-- Let `K / k` be number fields, with `Γ` and `Γ'` acting on `Ω` as their Galois groups. Let
`j : Ω → Ω` extend `k → K` (`hj`) and induce `ψ : Γ → Γ'` (`hψ`), and let the valuation subring `A`
of `Ω` lie over the finite place `w` of `K` (`h`). Then local class field theory is norm functorial
here: the local Artin map at `A` over `w` and the local Artin map at `A.comap j` over the place of
`k` below `w` are compatible with the local norm from `K_w` and with `ψ`
(`ClassField.IsNormCompatible`). -/
lemma _root_.NumberFields.IsPlaceOver.isNormCompatible (ψ : Γ →* Γ') (j : Ω →+* Ω)
    (hψ : ∀ (g : Γ) (x : Ω), j (ψ g • x) = g • j x)
    (hj : ∀ x : k, j (algebraMap k Ω x) = algebraMap K Ω (algebraMap k K x)) :
    IsNormCompatible (k := k) A w ψ j hψ := by
  -- Both local Artin maps are computed in one `ℚ̄_p`, where they are given by invariants of cyclic
  -- classes. Compatibility with the norm is then the behaviour of invariants under corestriction
  -- and restriction; the criterion is that `(χ, x)` vanishes exactly on norms.
  set u : FinPlace k := w.below k
  let V := LocField u
  let W := LocField w
  algebraize [locMap _ (refl u)]
  obtain ⟨finite_W : Module.Finite V W,
      norm_eq : ∀ y : Wˣ, localNorm k w y = y.map (Algebra.norm V)⟩ :=
    finite_and_localNorm_eq_norm k w
  -- Embed `K_w`, and through it `k_u`, in `ℚ̄_p`; the decomposition groups become the Galois
  -- groups of `ℚ̄_p` over `K_w` and `k_u`, and `φ` is the inclusion of the first in the second.
  obtain ⟨p, p_prime, algebra_W, i, ⟨emb_w⟩⟩ := h.exists_isCompletionEmb Γ
  algebraize [(algebraMap W (PadicAlgCl p)).comp (algebraMap V W)]
  have padic_u : IsPadicAt u p (A.comap j) (i.comp j) := emb_w.toIsPadicAt.below hj
  obtain ⟨emb_u⟩ := nonempty_isCompletionEmb_of_isPadicAt Γ' (i.comp j) padic_u
  let D := decompGroup Γ A
  let D' := decompGroup Γ' (A.comap j)
  have gal_W : IsProGalois D W (PadicAlgCl p) := emb_w.toIsProGalois
  have gal_V : IsProGalois D' V (PadicAlgCl p) := emb_u.toIsProGalois
  have h_fix (g : D) (x : V) : g • algebraMap V (PadicAlgCl p) x = algebraMap V _ x :=
    smul_algebraMap g (_ : W)
  let res := galoisRestrict D' (G := gal_V) D (L := W) (.id _) h_fix
  let φ := res.toMonoidHom
  have φ_cont : Continuous φ := res.continuous_toFun
  have hφ (g : D) (x : PadicAlgCl p) : φ g • x = g • x :=
    galoisRestrict_spec D' (G := gal_V) D (L := W) (.id _) h_fix g x
  have over_u : IsPlaceOver (A.comap j) u := by
    simp [IsPlaceOver, hj, comap_apply_lt_one_iff, ← h _, u]
  have art_u : IsLocalArtin D' V (intQpBar p) (localArtin Γ' (A.comap j) u) :=
    (over_u.isLocalArtin_localArtin emb_u).left
  have art_w : IsLocalArtin D W (intQpBar p) (localArtin Γ A w) :=
    (h.isLocalArtin_localArtin emb_w).left
  -- On the decomposition group `ψ` is `φ`, as both act on `Ω` in the same way.
  have ψ_eq (g : D) : ψ g = φ g := by
    refine (IsGaloisGroup.faithful k).eq_of_smul_eq_smul fun x ↦ j.injective (i.injective ?_)
    have h_w : i (j (ψ g • x)) = g • i (j x) := (congrArg i (hψ g x)).trans (emb_w.equivariant g _)
    have h_u : i (j ((φ g : Γ') • x)) = φ g • i (j x) := emb_u.equivariant (φ g) x
    rw [h_w, h_u, hφ]
  -- The image of `φ` is open (hence closed), the Galois group of `ℚ̄_p` over `K_w`.
  have range_open : Fact (IsOpen φ.range.carrier) :=
    ⟨(isOpenEmbedding_galois_restrict (L := W) φ hφ).isOpen_range⟩
  obtain ⟨-, range_eq, -⟩ := isClosedEmbedding_galois_restrict (L := W) φ hφ
  have gal_U : IsProGalois φ.range W (PadicAlgCl p) := of_fixingSubgroup_eq (K := V) range_eq.symm
  refine ⟨fun {y g} hy ↦ ?_, fun {χ x} hχ hx ↦ ?_⟩
  · -- the symbol of the norm, computed in `ℚ̄_p`
    simp_rw [ψ_eq]
    exact localArtin_localNorm_eq_of_isCompletionEmb emb_w emb_u φ φ_cont hφ norm_eq art_u art_w hy
  · -- `ker χ` is the subgroup fixing `K_w`, and `χ (Art x) = 0` forces `(χ, x) = 0`, so `x` is a
    -- norm from `K_w`.
    simp_rw [ψ_eq] at hχ
    -- (`using!`: `hχ` matches the kernel and the range only after unfolding.)
    have ker_eq : QZChar.ker χ = φ.range := by
      ext g'
      simpa using! hχ g'
    have cyc_zero : cyclicClass _ χ (DiscreteUnits.ofBase _ (PadicAlgCl p) (.ofMul x)) = 0 := by
      simpa [u, hx] using art_u χ x
    have gal_ker : IsProGalois (QZChar.ker χ) W (PadicAlgCl p) := by rwa [ker_eq]
    obtain ⟨z, hz⟩ := (cyclicClass_eq_zero_iff_norm (J := gal_ker) x).mp cyc_zero
    exact ⟨z, (norm_eq z).trans hz⟩

/-- Norm compatibility of the local Artin maps (`ClassField.IsNormCompatible`) at `A` over `w`, as in
`NumberFields.IsPlaceOver.isNormCompatible`; `j` is the identity of `Ω` unless given, and the two hypotheses
on `j` then default to the tactic proofs `by tauto` and `by simp`, which may fail. -/
lemma _root_.NumberFields.IsPlaceOver.localArtin_localNorm (ψ : Γ →* Γ') (j : Ω →+* Ω := 1)
    (hψ : ∀ (g : Γ) (x : Ω), j (ψ g • x) = g • j x := by tauto)
    (hj : ∀ x : k, j (algebraMap k Ω x) = algebraMap K Ω (algebraMap k K x) := by simp) :
    IsNormCompatible (k := k) A w ψ j hψ :=
  h.isNormCompatible ψ j hψ hj

end Norm

end

end

end ClassField

end
