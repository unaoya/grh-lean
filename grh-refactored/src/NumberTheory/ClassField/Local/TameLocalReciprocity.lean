module

public import NumberTheory.ClassField.LocalDuality.DualityInequality
public import NumberTheory.NumberFields.ClassField.Places.TameInertia
public import NumberTheory.ClassField.Local.ArtinMap
public import NumberTheory.ClassField.Local.LocalArtinRange

/-!
# The tame symbol and generators of tame inertia

The tame reciprocity formula relates the symbol of a unit to its residue. It identifies
a tame inertia generator whose local symbol comes from a residue field generator.

## Relation to the literature

Known; see J.-P. Serre, *Local Fields* (1979), XII–XIV, and J. S. Milne,
*Class Field Theory* (v4.03), I and III.2.
-/

open FormalSeries NumberFields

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
open Valuation

/-! ### The tame symbol, the tame generator and tame inertia -/

omit h in
/-- The tame formula for a local field `k`, whose Galois group `G` acts on `E` with valuation ring
`B`, and a local Artin map `F` for it (`ClassField.IsLocalArtin`). Let `q` be the number of residues of
`k`. If the unit `u` of `k` has symbol `F u = g` and `y ^ (q - 1) = π` for a uniformiser `π` of `k`,
then `g • y / y` is congruent to `u` modulo the maximal ideal of `B`. -/
lemma _root_.NumberFields.IsPlaceOver.valuation_smul_div_sub_lt_one {G k E : Type} [Group G] [TopologicalSpace G] [Field k]
    [Field E] [Algebra k E]
    [MulSemiringAction G E] {B : ValuationSubring E} [L : IsLocalGalois G k B]
    {F : kˣ →* TopologicalAbelianization G} (hF : IsLocalArtin G k B F) {π u : kˣ}
    (hπ : IsUniformiser B π.val) (hu : B.valuation (algebraMap k E u) = 1) {g : G} (hg : F u = g)
    {y : E} (hy : y ^ (residueCard k B - 1) = algebraMap k E π) :
    B.valuation (g • y / y - algebraMap k E u) < 1 := by
  -- Write the residue order as `n + 1`; then `n` is a unit of `B`.
  obtain ⟨n, hq⟩ : ∃ n : ℕ, residueCard k B = n + 1 :=
    Nat.exists_eq_add_one.mpr L.finite_residue.card_pos
  have hn_unit : B.valuation n = 1 := by
    simpa [hq] using map_one_sub_of_lt _ (valuation_residueCard_lt_one (k := k) (A := B))
  rw [hq, Nat.add_sub_cancel] at hy
  obtain ⟨hy_ne, hn⟩ := ne_zero_of_tame_root hn_unit hy
  obtain ⟨φ, hφ, hFπ⟩ : ∃ φ : G, IsFrob B (residueCard k B) φ ∧ F π = φ⁻¹ :=
    hF.exists_frob_of_isUniformiser hπ
  -- `k` contains the `n`-th roots of unity: `cyclotomicCharMod` is trivial on inertia and at `φ`,
  -- and the products `φ ^ m * i` with `i` in inertia are dense.
  have h_cyc : ∀ g : G, cyclotomicCharMod E n g = 1 := by
    obtain ⟨-, h_dense, -⟩ := L.frobenius_spec
    refine (h_dense hφ).eq ?_ (.of_isOpen_ker _ isOpen_ker_cyclotomicCharMod.out)
    simp [cyclotomicCharMod_eq_one_of_mem_inertiaGroup _ hn_unit, hφ.cyclotomicCharMod_eq hn_unit,
      hq, ← val_inj, ZMod.natCast_self]
  -- For `x` in `kˣ`, `a x` is an `n`-th root of `x` and `f x : G → ZMod n` its Kummer character.
  let ι (x : kˣ) : unitsRep.invariants := DiscreteUnits.ofBase G E (Additive.ofMul x)
  have h_kummer_exists (x : kˣ) :
      ∃ (a : (unitsModule G).V) (f : Z1 (Representation.trivial ℤ G (ZMod n))), n • a = ι x ∧
        ∀ b : (unitsModule G).V, n • b = ι x → ∀ g : G,
          (rootPowHom E n).val (f.val g) = unitsRep g b - b :=
    exists_kummer_cocycle h_cyc (ι x)
  choose a f ha hf using h_kummer_exists
  -- `c` is the cup product for the pairing `(i, j) ↦ μ (i * j)` into the `n`-th roots of unity;
  -- `c (f x) ξ` is minus the class `δξ ∪ x` that defines the Artin map.
  let μ : ZMod n →+ DiscreteUnits E := (rootPowHom E n).val
  let T : DiscreteModule ℤ G := .of (.trivial ℤ G (ZMod n))
  have equiv (g : G) (i j : T) : μ (T.ρ g i * T.ρ g j) = (unitsModule G).ρ g (μ (i * j)) := by
    simp [T, ← map_cyclotomicCharMod_mul, h_cyc]
  let c : ↥(Z1 T.ρ) →+ ↥(Z1 T.ρ) →+ (unitsModule G).H2 :=
    cupProduct (unitsModule G) T T (.compr₂ .mul μ) equiv
  have h_cup (x : kˣ) (ξ : ↥(Z1 T.ρ)) :
      c (f x) ξ = -cyclicClass unitsRep (ofZModCocycle n ξ) (ι x) :=
    mk_eq_neg_cyclicClass_ofZModCocycle (ha x) ξ _ fun g₁ g₂ ↦ by
      simp [μ, T, ← hf x (a x) (ha x), ← map_nsmul, mul_comm]
  -- The cup product is anticommutative. Through `h_cup` and the definition of the Artin map this
  -- says that `f π` at `g` equals `f u` at `φ`.
  have h_anti : c (f u) (f π) = -c (f π) (f u) := by
    rw [← cupProduct_flip (W := unitsModule G) (M := T) (N := T) (.compr₂ .mul μ) equiv]
    -- The flipped pairing `(i, j) ↦ μ (j * i)` is the pairing itself, as `ZMod n` is commutative.
    have h_flip : (AddMonoidHom.compr₂ .mul μ : T →+ T →+ DiscreteUnits E).flip =
        .compr₂ .mul μ := by
      ext i j
      simp [mul_comm]
    simp only [c, h_flip]
  have h_symbol : (f π).val g = (f u).val φ := by
    -- By `h_cup` and the defining formula `hF` at `F u = g` and `F π = φ⁻¹`, `h_anti` says that two
    -- invariants agree; `classOfInvariant` and `QZ.ofZMod` are injective.
    have h_inv :
        classOfInvariant G k B (abelianLift (ofZModCocycle n (f π)) g).toAdd =
          -classOfInvariant G k B (abelianLift (ofZModCocycle n (f u)) (φ⁻¹ : G)).toAdd := by
      rw [← hg, ← hFπ, hF, hF, ← h_cup, ← h_cup, h_anti]
    obtain ⟨h_inj, -⟩ := L.isClassOfInvariant_classOfInvariant
    simpa [h_inj.eq_iff, QZ.ofZMod_injective.eq_iff] using h_inv
  -- In terms of the root `r = a u` of `u` in `E` this is `g • y / y = φ • r / r`.
  let r : E := (Additive.toMul (α := Eˣ) (a u)).val
  have hr_pow : r ^ n = algebraMap k E u := by simpa [ι, DiscreteUnits.ext_iff] using ha u
  have hr_unit : B.valuation r = 1 := by simpa [← hr_pow, hn.out] using hu
  have h_kummer : g • y / y = φ • r / r := by
    let Y : DiscreteUnits E := Additive.ofMul (mk0 y hy_ne)
    have h_Y : (rootPowHom E n).val ((f π).val g) = unitsRep g Y - Y := hf π Y (ext hy) g
    simpa [Y, r, DiscreteUnits.ext_iff, h_symbol, hf u (a u) (ha u)] using h_Y.symm
  -- `φ • r / r` is congruent to `r ^ n = u`, as `φ` is a Frobenius and `r` is a unit.
  have h_frob : B.valuation (φ • r - r ^ (n + 1)) < 1 := by simpa [hq] using hφ.right r hr_unit.le
  have h_eq : φ • r / r - algebraMap k E u = (φ • r - r ^ (n + 1)) / r := by
    rw [← hr_pow, sub_div, pow_succ, mul_div_cancel_right₀ _ (Units.ne_zero _)]
  rw [h_kummer, h_eq, map_div₀, hr_unit, div_one]
  exact h_frob

/-- Let `A` lie over `w`, let `π` in `K` be a uniformiser for `A` and `y ^ (w.q - 1) = π`, where
`w.q` is the number of residues of `w`, and let `u` be a unit of `K_w` (`v u = 1`, with `v` the
valuation of `K_w`) with local Artin symbol `s`. Then for `x` in `K`, `u` is congruent to `x` modulo
the maximal ideal of `K_w` if and only if `s • y / y` is congruent to `x` modulo the maximal ideal
of `A`.

A variant of the tame symbol congruence of local reciprocity. Residue classes are compared only
through elements of `K`. -/
lemma _root_.NumberFields.IsPlaceOver.valuation_sub_lt_one_iff_of_localArtin_eq {π : K} (hπ : IsUniformiser A π)
    {s : decompGroup Γ A}
    {u : (IsDedekindDomain.HeightOneSpectrum.adicCompletion K w)ˣ} (hu : v u.val = 1)
    (hs : localArtin Γ A w u = s) {y : Ω} (hy : y ^ (w.q - 1) = algebraMap K Ω π) {x : K} :
    v (u.val - algebraMap K (IsDedekindDomain.HeightOneSpectrum.adicCompletion K w) x) < 1 ↔
      A.valuation (s.val • y / y - algebraMap K Ω x) < 1 := by
  have π_val : v (algebraMap K (LocField w) π) = exp (-1) := by
    rw [v_algebraMap_eq_valuation, h.isUniformiser_iff.mp hπ]
  obtain ⟨p, hp_prime, alg, j, ⟨emb⟩⟩ := h.exists_isCompletionEmb Γ
  obtain rfl : (intQpBar p).comap j = A := emb.comap_eq
  let ι : LocField w →+* PadicAlgCl p := algebraMap (LocField w) (PadicAlgCl p)
  -- The valuations of `K_w` and of `ℚ̄_p` restricted to `K_w` have the same valuation ring.
  have equiv : ((intQpBar p).valuation.comap ι).IsEquiv (Valued.v : Valuation (LocField w) _) :=
    (isEquiv_iff_valuationSubring ..).mpr emb.valRingBelow_eq
  have π_ne : algebraMap K (LocField w) π ≠ 0 := ne_zero_of_map (π_val.trans_ne exp_ne_zero)
  have hy_j : j y ^ (residueCard (LocField w) (intQpBar p) - 1) =
      ι (algebraMap K (LocField w) π) := by
    rw [emb.residueCard_eq, ← map_pow, hy, emb.map_algebraMap]
  -- The tame formula in `ℚ̄_p`: `s • j y / j y ≡ u` modulo the maximal ideal of `intQpBar p`.
  have tame : (intQpBar p).valuation (s • j y / j y - ι u) < 1 :=
    valuation_smul_div_sub_lt_one (L := emb.toIsLocalGalois) (h.isLocalArtin_localArtin emb).left
      (π := mk0 _ π_ne)
      (emb.isUniformiser_iff.mpr π_val) (equiv.eq_one_iff_eq_one.mpr hu) hs hy_j
  -- So `u ≡ x` if and only if `s • j y / j y ≡ x`, which `j` carries back to `Ω`.
  calc _ ↔ (intQpBar p).valuation (ι (u - algebraMap K _ x)) < 1 := equiv.lt_one_iff_lt_one.symm
    _ ↔ (intQpBar p).valuation (s • j y / j y - ι u + ι (u - algebraMap K _ x)) < 1 :=
      (((intQpBar p).valuation.ltAddSubgroup 1).add_mem_cancel_left tame).symm
    _ ↔ ((intQpBar p).comap j).valuation (s.val • y / y - algebraMap K Ω x) < 1 := by
      simp [ι, ← emb.equivariant, emb.map_algebraMap, Subgroup.smul_def, comap_apply_lt_one_iff]

end

end

/-- An element `γ` of the inertia group of `A` is a tame generator: for every `n` that is a unit at
`A` (prime to the residue characteristic) it multiplies an `n`-th root `y` of a uniformiser `π` of
`K` by a primitive `n`-th root of unity. -/
def IsTameGenerator [Algebra K Ω] {A : ClosurePlace} (γ : inertiaGroup Gal(Ω/K) A) : Prop :=
  ∀ n : ℕ, A.valuation n = 1 → ∃ (π : Kˣ) (y : Ω),
    IsUniformiser A π.val ∧ y ^ n = algebraMap K Ω π ∧ IsPrimitiveRoot (γ • y / y) n

end ClassField
namespace NumberFields.IsPlaceOver
open ClassField
open Filter WithZero Units Module LinearMap Subgroup Cohomology DFunLike QZChar
  IsProGalois Valued
open scoped Classical
variable {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K] {w : FinPlace K}

open Valuation

variable {K : Type} [Field K] [NumberField K] {w : FinPlace K}
variable [Algebra K Ω] {A : ClosurePlace}
variable (h : IsPlaceOver A w) [IsGalois K Ω]

include h

/-- The tame-generator condition at a given exponent, tested on every root of a uniformiser. -/
def tameGeneratorGoodSet (π : Kˣ) (n : ℕ) : Set Gal(Ω/K) :=
  {g | ∀ y : Ω, y ^ n = algebraMap K Ω π → IsPrimitiveRoot (g • y / y) n}

omit h [NumberField K] in
/-- The conditions on the images of the roots are closed because their point stabilisers are open. -/
lemma isClosed_tameGeneratorGoodSet (π : Kˣ) (n : ℕ) :
    IsClosed (tameGeneratorGoodSet π n) := by
  have h_set : tameGeneratorGoodSet π n =
      ⋂ y : {y : Ω // y ^ n = algebraMap K Ω π},
        {g : Gal(Ω/K) | IsPrimitiveRoot (g • y.val / y.val) n} := by
    ext g
    exact ⟨fun h ↦ Set.mem_iInter.mpr fun y ↦ h y.val y.property,
      fun h y hy ↦ Set.mem_iInter.mp h ⟨y, hy⟩⟩
  rw [h_set]
  exact isClosed_iInter fun y ↦
    isClosed_setOf_smul y.val fun z ↦ IsPrimitiveRoot (z / y.val) n

/-- A tame generator exists: if `A` lies over `w`, some `γ` in the inertia group of `A` has the
following property for every `n` that is a unit at `A` (prime to the residue characteristic): there
are a uniformiser `π` of `K` and `y` with `y ^ n = π` such that `γ • y / y` is a primitive `n`-th
root of unity.

This is the existence of tame generators of inertia (Serre, Local Fields, IV §2), for one generator
at a place of a number field; the uniformiser may depend on `n` and the primitive root of unity is
not prescribed. -/
lemma exists_tameGenerator :
    ∃ γ : inertiaGroup Gal(Ω/K) A, ∀ n : ℕ, A.valuation n = 1 → ∃ π : Kˣ, ∃ y : Ω,
      IsUniformiser A π.val ∧ y ^ n = algebraMap K Ω π ∧ IsPrimitiveRoot (γ • y / y) n := by
  -- Work with the closed condition on all roots. To meet finitely many conditions, take just
  -- one root of degree the product of the exponents.
  obtain ⟨π, hπ_val, hπ_unif⟩ := h.exists_uniformiser Gal(Ω/K)
  let I : Type := {n : ℕ // A.valuation n = 1}
  have h_pos (n : I) : 0 < n.val := Nat.pos_of_ne_zero fun hn ↦ by simpa [hn] using n.property
  let good (n : I) := tameGeneratorGoodSet π n.val
  have h_finite (T : Finset I) : (↑(inertiaGroup Gal(Ω/K) A) ∩ ⋂ n ∈ T, good n).Nonempty := by
    let N : I := ⟨∏ n ∈ T, n.val, by
      rw [Nat.cast_prod, map_prod, T.prod_eq_one fun n _ ↦ n.property]⟩
    have hN_ne : NeZero N.val := ⟨(h_pos N).ne'⟩
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω π) (h_pos N)
    obtain ⟨ζ, hζ⟩ : ∃ ζ : Ω, IsPrimitiveRoot ζ N := HasEnoughRootsOfUnity.prim
    obtain ⟨s, hs, hs_root⟩ : ∃ s ∈ inertiaGroup (decompGroup Gal(Ω/K) A) A, s • z = ζ * z :=
      (h.isLocalGalois_decompGroup _).exists_inertia_smul_eq_of_pow_eq hπ_unif (h_pos N) hz
        (by rw [mul_pow, hζ.pow_eq_one, one_mul])
    refine ⟨s, hs, Set.mem_iInter₂.mpr fun n hn y hy ↦ ?_⟩
    let k := N.val / n.val
    have hk : N.val = k * n.val := (Nat.div_mul_cancel (T.dvd_prod_of_mem _ hn)).symm
    have h_move : s • y = s • z ^ k / z ^ k * y :=
      smul_root_eq_ratio_mul hs n.property (by rw [← pow_mul, ← hk, hz]) hy
    have h_ratio : s • y / y = ζ ^ k := by
      simp [h_move, hs_root, mul_pow, (ne_zero_of_tame_root n.property hy).1,
        (ne_zero_of_tame_root N.property hz).1]
    show IsPrimitiveRoot (s • y / y) n
    rw [h_ratio]
    exact hζ.pow (h_pos N) hk
  obtain ⟨g, hg, hgood⟩ := isClosed_inertiaGroup.isCompact.inter_iInter_nonempty good
    (fun n ↦ isClosed_tameGeneratorGoodSet π n.val) h_finite
  refine ⟨⟨g, hg⟩, fun n hn ↦ ?_⟩
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω π) (h_pos ⟨n, hn⟩)
  exact ⟨π, y, h.isUniformiser_iff.mpr hπ_val, hy, Set.mem_iInter.mp hgood ⟨n, hn⟩ y hy⟩

/-- A chosen generator of tame inertia at the place `A` above `w`, as an element of the inertia
group. Its defining property is `NumberFields.IsPlaceOver.exists_isPrimitiveRoot_tameGenerator_smul_div`. -/
noncomputable def tameGenerator : inertiaGroup Gal(Ω/K) A := h.exists_tameGenerator.choose

/-- For every `n` that is a unit at `A`, the tame generator multiplies some `n`-th root `y` of a
uniformiser `π` of `K` at `A` by a primitive `n`-th root of unity. -/
lemma exists_isPrimitiveRoot_tameGenerator_smul_div {n : ℕ} (hn : A.valuation n = 1) :
    ∃ (π : Kˣ) (y : Ω), IsUniformiser A π.val ∧ y ^ n = algebraMap K Ω π ∧
      IsPrimitiveRoot (h.tameGenerator • y / y) n :=
  h.exists_tameGenerator.choose_spec n hn

/-- The chosen element `NumberFields.IsPlaceOver.tameGenerator` is a tame generator of inertia at `A`. -/
lemma isTameGenerator_tameGenerator : IsTameGenerator h.tameGenerator :=
  fun _ hn ↦ h.exists_isPrimitiveRoot_tameGenerator_smul_div hn

/-- The structure of tame inertia at a place of a number field. Let `γ` be a tame generator at `A`,
and let `f` kill the elements of inertia near `1` and have `f g ^ n = 1` on inertia, with `n` prime
to `w`. For `s` in inertia, `f s` is a power of `f γ`, and conjugation by a `q`-Frobenius raises
`f s` to the power `q`. -/
lemma exists_eq_pow_and_apply_conj_eq_pow {γ : inertiaGroup Gal(Ω/K) A} (hγ : IsTameGenerator γ)
    {P : Type*} [Monoid P] (f : Gal(Ω/K) →* P)
    (hf : ∀ᶠ g : Gal(Ω/K) in nhds 1, g ∈ inertiaGroup Gal(Ω/K) A → f g = 1)
    {n : ℕ} (hn : A.valuation n = 1) (hP : ∀ g ∈ inertiaGroup Gal(Ω/K) A, f g ^ n = 1)
    (s : inertiaGroup Gal(Ω/K) A) :
    -- (a) `f s` is a power of `f γ`
    (∃ i : ℕ, f s = f γ ^ i) ∧
    -- (b) conjugation by a `q`-Frobenius raises `f s` to the power `q`
    ∀ (q : ℕ) (φ : Gal(Ω/K)), IsFrob A q φ → f (φ * s * φ⁻¹) = f s ^ q := by
  -- Apply the local theorem `IsLocalGalois.tame_inertia` to the decomposition group `D` and its
  -- fixed field, with the root `y ^ n = π` on which the tame generator is primitive.
  obtain ⟨π, y, hπ, hy, h_prim⟩ := hγ n hn
  let D := decompGroup Gal(Ω/K) A
  let f' : inertiaGroup D A →* P := (f.domRestrict D).domRestrict _
  let incl (g : inertiaGroup Gal(Ω/K) A) : inertiaGroup D A := ⟨⟨g, g.property.left⟩, g.property⟩
  have h_open : IsOpen (SetLike.coe f'.ker) := isOpen_of_mem_nhds _ <|
    mem_of_superset (continuous_subtype_val.subtype_val.tendsto 1 hf) fun g hg ↦ hg g.property
  obtain ⟨h_galois, -, h_unif⟩ := h.isLocalGalois_and_residueCard_eq_and_isUniformiser Gal(Ω/K)
  have h_local : ∀ s : inertiaGroup D A,
      (IsPrimitiveRoot (s • y / y) n → ∀ g : inertiaGroup D A, ∃ i : ℕ, f' g = f' s ^ i) ∧
      ∀ (q : ℕ) (φ : D), IsFrob A q φ →
        ∃ h_mem : φ * s * φ⁻¹ ∈ inertiaGroup D A, f' ⟨φ * s * φ⁻¹, h_mem⟩ = f' s ^ q :=
    (h_galois.tame_inertia (h_unif hπ) hn hy f' h_open fun g ↦ hP _ g.property).right
  obtain ⟨h_gen, -⟩ := h_local (incl γ)
  obtain ⟨-, h_frob⟩ := h_local (incl s)
  refine ⟨h_gen h_prim (incl s), fun q φ hφ ↦ ?_⟩
  obtain ⟨h_mem, h_conj⟩ := h_frob q ⟨φ, hφ.left⟩ hφ
  exact h_conj

/-- The structure of tame inertia for the chosen tame generator. Let `f` kill the elements of
inertia near `1` and have `f g ^ n = 1` on inertia, with `n` prime to `w`. For `s` in inertia,
`f s` is a power of the image of the tame generator, and conjugation by a `q`-Frobenius raises
`f s` to the power `q`. -/
lemma tame_inertia {P : Type*} [Monoid P] (f : Gal(Ω/K) →* P)
    (hf : ∀ᶠ g : Gal(Ω/K) in nhds 1, g ∈ inertiaGroup Gal(Ω/K) A → f g = 1)
    {n : ℕ} (hn : A.valuation n = 1) (hP : ∀ g ∈ inertiaGroup Gal(Ω/K) A, f g ^ n = 1)
    (s : inertiaGroup Gal(Ω/K) A) :
    -- (a) `f s` is a power of `f` at the tame generator
    (∃ i : ℕ, f s = f h.tameGenerator ^ i) ∧
    -- (b) conjugation by a `q`-Frobenius raises `f s` to the power `q`
    ∀ (q : ℕ) (φ : Gal(Ω/K)), IsFrob A q φ → f (φ * s * φ⁻¹) = f s ^ q :=
  h.exists_eq_pow_and_apply_conj_eq_pow h.isTameGenerator_tameGenerator f hf hn hP s

/-- For `A` over `w`: `u` in `K_wˣ` is a unit of the valuation ring whose local Artin symbol is the
tame generator and whose residue generates the units of the residue field. -/
structure IsTameUnit (u : (LocField w)ˣ) : Prop where
  /-- `u` lies in the unit group of the valuation ring. -/
  mem_unitGroup : u ∈ (LocInt w).unitGroup
  /-- The symbol of `u` is the class of the tame generator. -/
  localArtin_eq : localArtin Gal(Ω/K) A w u =
    (⟨h.tameGenerator, h.tameGenerator.property.left⟩ : decompGroup Gal(Ω/K) A)
  /-- Every unit of the residue field is a power of the residue of `u`. -/
  mem_zpowers_residue (z : (ResField w)ˣ) :
    z ∈ zpowers ((LocInt w).unitGroupToResidueFieldUnits ⟨u, mem_unitGroup⟩)
  /-- `u` has valuation `1`. -/
  valuation_eq_one : Valued.v u.val = 1

/-- An input unit with the prescribed Artin symbol has a primitive residue. -/
lemma isTameUnit_of_localArtin_eq {u : (LocField w)ˣ} (hu : v u.val = 1)
    (hu_art : localArtin Gal(Ω/K) A w u =
      (⟨h.tameGenerator, h.tameGenerator.property.left⟩ : decompGroup Gal(Ω/K) A))
    {π : Kˣ} {y : Ω} (hπ : IsUniformiser A π.val)
    (hy : y ^ (w.q - 1) = algebraMap K Ω π)
    (h_prim : IsPrimitiveRoot (h.tameGenerator • y / y) (w.q - 1)) : h.IsTameUnit u := by
  have hq : A.valuation (w.q - 1 : ℕ) = 1 := by
    simp [map_sub_eq_of_lt_right, h.valuation_q_lt_one]
  let γ : decompGroup Gal(Ω/K) A := ⟨h.tameGenerator, h.tameGenerator.property.left⟩
  have hu_symbol : localArtin Gal(Ω/K) A w u = γ := hu_art
  have h_primitive : IsPrimitiveRoot (γ • y / y) (w.q - 1) := h_prim
  have hu_mem : u ∈ (LocInt w).unitGroup := (mem_unitGroup_iff ..).mpr hu
  let r : (ResField w)ˣ := (LocInt w).unitGroupToResidueFieldUnits ⟨u, hu_mem⟩
  let d : ℕ := orderOf r
  have u_cong : v ((u ^ d).val - algebraMap K (LocField w) 1) < 1 :=
    residue_eq_iff_valuation_sub_lt_one.mp (val_inj.mpr (pow_orderOf_eq_one r))
  have root_cong : A.valuation ((γ • y / y) ^ d - 1) < 1 := by
    rw [← inertia_pow_smul_div (s := γ) h.tameGenerator.property hq hy d,
      ← map_one (algebraMap K Ω)]
    exact (h.valuation_sub_lt_one_iff_of_localArtin_eq hπ (s := γ ^ d) (u := u ^ d)
      (by simp [hu]) (by simp [hu_symbol]) hy).mp u_cong
  -- Roots of unity of order dividing `q - 1` are distinct modulo the maximal ideal.
  have root_eq : (γ • y / y) ^ d = 1 := eq_of_val_sub_lt_one hq
    (by rw [pow_right_comm, h_primitive.pow_eq_one, one_pow]) (one_pow _) root_cong
  have card_le : Nat.card (ResField w)ˣ ≤ Nat.card (zpowers r) := by
    rw [Nat.card_zpowers, Nat.card_units, card_ResField]
    exact Nat.le_of_dvd (orderOf_pos r) (h_primitive.dvd_of_pow_eq_one d root_eq)
  exact ⟨hu_mem, hu_art, (eq_top_iff' _).mp (eq_top_of_le_card _ card_le), hu⟩

/-- Let the valuation subring `A` of `Ω` lie over the finite place `w` of the number field `K`, with
`Ω / K` Galois. Then some unit `u` of `K_w` lies in the valuation ring, has local Artin symbol equal
to the tame generator at `A`, and has a residue that generates the multiplicative group of the
residue field (`NumberFields.IsPlaceOver.IsTameUnit`).

A consequence of local reciprocity (units correspond to inertia). Weaker than the tame symbol
formula (Serre, Local Fields, XIV), which determines the residue of such a unit; here it is only
shown to be a generator. -/
lemma exists_isTameUnit : ∃ u : (LocField w)ˣ, h.IsTameUnit u := by
  -- Take a unit `u` with symbol `γ = h.tameGenerator` and a root `y ^ (q - 1) = π`. By
  -- `valuation_sub_lt_one_iff_of_localArtin_eq`, `u ^ d ≡ 1` forces `(γ y / y) ^ d = 1`, so the
  -- residue of `u` has order at least `q - 1`.
  have hq : A.valuation (w.q - 1 : ℕ) = 1 := by
    simp [map_sub_eq_of_lt_right, h.valuation_q_lt_one]
  let γ : decompGroup Gal(Ω/K) A := ⟨h.tameGenerator, h.tameGenerator.property.left⟩
  obtain ⟨u, hu : v u.val = 1, hu_art : localArtin Gal(Ω/K) A w u = γ⟩ :=
    h.exists_localArtin_eq_of_mem_inertiaGroup h.tameGenerator.property
  obtain ⟨π, y, hπ, hy, h_prim : IsPrimitiveRoot (γ • y / y) (w.q - 1)⟩ :=
    h.exists_isPrimitiveRoot_tameGenerator_smul_div hq
  exact ⟨u, h.isTameUnit_of_localArtin_eq hu hu_art hπ hy h_prim⟩

end NumberFields.IsPlaceOver

end
