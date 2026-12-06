module

public import NumberTheory.CyclotomicTower.Setting.Parameters.FieldTower

/-!
# The parameters q₀ and d, the field E = K(ζ), its infinite places and its roots of unity

Fix a multiple `q₀` of `1680` and a prime `d ≡ q₀/2 - 1 mod q₀`. Let `K = ℚ(√-d)`, and let
`E = K(ζ)` with `ζ` of order `q₁ = q₀ * towerDeg s`. The file counts the places, describes how they
act on `ζ`, shows that every root of unity of `E` is a power of `ζ`, and writes norms from `E` to
`K` as products over the embeddings `Φ v`. In the comments `c = ⌊log₃ s⌋ + 5`, so that
`towerDeg s = 3^c 2^s`, `φ` is Euler's totient function, and `P.Φ s` is the type of infinite places
of `E`.

## Main definitions and results

* `CyclotomicTower.Parameters`: a multiple `q₀` of `1680` and a prime `d ≡ q₀/2 - 1 mod q₀`. Then `d ≡ 7 mod 8`
  and `(p / d) = 1` for each prime `p ∣ q₁` (`CyclotomicTower.Parameters.chiK_eq_one_of_dvd`).
* `CyclotomicTower.Parameters.irreducible_cyclotomic`: the cyclotomic polynomial of order `q₁` is irreducible
  over `K`, so `Gal(E/K) = (ℤ/q₁)ˣ`. `E` embeds in `ℚ(ζ_{q₁ d})`, hence is abelian over `ℚ`.
* `CyclotomicTower.Parameters.galOfPlace`, `CyclotomicTower.Parameters.placeMulEquiv`: the infinite places of `E` form a
  group, identified with `Gal(E/K)` and `(ℤ/q₁)ˣ`. Composing a fixed embedding of `E` in `ℂ` over
  `K` with these automorphisms gives one embedding for each infinite place, the CM type of `E`.
* `CyclotomicTower.Parameters.numInfPlaces_E`, `CyclotomicTower.Parameters.card_placeClass_eq_one_eq_towerDeg`: there are
  `towerDeg s * φ(q₀)` places, `towerDeg s` of them of class `1` modulo `q₀`; this rests on
  `cyclotomic q₁ = (cyclotomic q₀)(X ^ towerDeg s)` (`CyclotomicTower.Parameters.expand_towerDeg_cyclotomic`).
* `CyclotomicTower.Parameters.zetaExponent_spec`: every root of unity of `E` is a power of `ζ`.
* `CyclotomicTower.Parameters.prod_phi_eq_norm`: the product of the images of `y` under the `K`-embeddings `Φ v`
  of `E` in `ℂ` is the norm of `y` from `E` to `K`.

The basic facts on the field `E` are proved in `Lib` or in
`NumberTheory.CyclotomicTower.NumberTheory.Field.PrimeDecomposition`:
* the ring of integers: `CyclotomicTower.Parameters.adjoin_betaKInE_zetaInt_eq_top`, in the latter file;
* the different of `E` over its real subfield and the places fixed by conjugation:
  `NumberFields.differentIdeal_eq_top_of_add_star_eq_one`, `NumberFields.two_notMem_of_star_eq` and
  `NumberFields.exists_sq_eq_q_of_star_eq` in `Lib`.

Notions from other files:
* `NumberFields.chiK d` is the Legendre symbol `(· / d)`, the character of `ℚ(√-d)` for `d ≡ 3 mod 4`.
* `NumberFields.CMType E` is a choice, for each infinite place of the CM field `E`, of an embedding in `ℂ`
  that induces it; `Φ v` is the embedding chosen at `v`.
-/

open ClassField CyclotomicTower Existence MatrixAlgebra NumberFields

@[expose] public section


noncomputable section

section Parameters

open NumberField Polynomial IsCyclotomicExtension jacobiSym InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative

namespace CyclotomicTower.Parameters

variable (P : Parameters) (s : ℕ)

/-! ### The infinite places of `E` as a group -/

/-- Two `K`-embeddings of `E` in `ℂ` that induce the same infinite place are equal. -/
lemma algHom_eq_of_mk_eq {φ ψ : P.E s →ₐ[P.K] ℂ}
    (h_mk : InfinitePlace.mk φ.toRingHom = InfinitePlace.mk ψ.toRingHom) : φ = ψ := by
  obtain h_eq | h_conj := mk_eq_iff.1 h_mk
  · exact AlgHom.toRingHom_injective h_eq
  · -- Restricted to `K`, this says that the embedding of the imaginary field `K` is real.
    have h_real : ComplexEmbedding.IsReal (algebraMap P.K ℂ) := RingHom.ext fun x ↦ by
      simpa using RingHom.congr_fun h_conj (algebraMap P.K (P.E s) x)
    exact absurd h_real (IsTotallyComplex.complexEmbedding_not_isReal _)

/-- The infinite places of E form a commutative group. The law is transported from Gal(E/K) along
the bijection that sends g to the place of a fixed embedding of E over K composed with g. -/
instance : CommGroup (P.Φ s) :=
  (Equiv.ofBijective (fun g : Gal(P.E s/P.K) ↦ InfinitePlace.mk (lift.comp g.toAlgHom).toRingHom)
    (by
      refine ⟨fun g g' h ↦ AlgEquiv.ext fun x ↦ ?_, fun w ↦ ?_⟩
      · exact lift.injective (AlgHom.congr_fun (P.algHom_eq_of_mk_eq s h) x)
      · -- All infinite places of `E` lie above the one infinite place of `K`, so they are
        -- conjugate, and `g` sends the place of an embedding `φ` to that of `φ ∘ g⁻¹`.
        obtain ⟨g, hg⟩ : ∃ g : Gal(P.E s/P.K),
            g • InfinitePlace.mk (lift : P.E s →ₐ[P.K] ℂ).toRingHom = w :=
          exists_smul_eq_of_comap_eq (k := P.K) (by subsingleton)
        exact ⟨g⁻¹, hg⟩)).symm.commGroup

/-- The isomorphism v ↦ σ_v from the group of infinite places of E to Gal(E/K). The place that
corresponds to a in (ℤ/q₁)^× goes to the automorphism ζ ↦ ζ^a. -/
def galOfPlace : P.Φ s ≃* Gal(P.E s/P.K) := Equiv.mulEquiv _

/-- The group isomorphism from the group of infinite places of E to (ℤ/q₁)^×. It is the composite of
`CyclotomicTower.Parameters.galOfPlace` with the isomorphism Gal(E/K) ≅ (ℤ/q₁)^× given by the action on ζ. -/
def placeMulEquiv : P.Φ s ≃* (ZMod (P.q₁ s))ˣ :=
  (P.galOfPlace s).trans (autEquivPow (P.E s) (P.irreducible_cyclotomic s))

/-- The infinite place of E named by the class of the integer ν modulo q₁ if ν is prime to q₁, and
the identity place otherwise. -/
def placeOfInt (ν : ℤ) : P.Φ s :=
  if h : IsUnit (Int.cast ν) then (P.placeMulEquiv s).symm h.unit else 1

/-- For a divisor m of q₁, the homomorphism from the group of infinite places of E, identified with
(ℤ/q₁)^×, to (ℤ/m)^× given by reduction modulo m. -/
def placeClass {s m : ℕ} (d : m ∣ P.q₁ s) : P.Φ s →* (ZMod m)ˣ :=
  (ZMod.unitsMap d).comp (P.placeMulEquiv s).toMonoidHom

/-- A chosen primitive q₁-th root of unity ζ in E. -/
def ζ : P.E s := zeta (P.q₁ s) P.K (P.E s)

/-- The CM type of E: the embedding at the place v is a fixed embedding of E over K composed with
the automorphism `CyclotomicTower.Parameters.galOfPlace` s v. -/
instance : CMType (P.E s) where
  Φ v := (lift.comp (P.galOfPlace s v).toAlgHom).toRingHom
  mk_Φ := (P.galOfPlace s).left_inv

/-- For each infinite place `v` of `E`, the embedding `Φ v` of `E` into `ℂ` chosen at `v` restricts
on `K` to the inclusion of `K` in `ℂ`: `Φ v (algebraMap K E x) = x`. -/
@[simp]
lemma phi_algebraMap (v : InfinitePlace (P.E s)) (x : P.K) :
    Φ v (algebraMap P.K (P.E s) x) = x := by simp [Φ]

end CyclotomicTower.Parameters

end Parameters

/-!
## The order of Φ, classes of places and the action on roots of unity

`CyclotomicTower.Parameters.placeClass` is the class of a place modulo a divisor of `q₁`, and
`CyclotomicTower.Parameters.placeOfInt` is the place named by an integer prime to `q₁` (the identity for other
integers).

* `CyclotomicTower.Parameters.galOfPlace_zeta`, `CyclotomicTower.Parameters.galOfPlace_placeOfInt_zeta`: a place acts on `ζ`
  by raising it to the power that names it.
-/

section InfinitePlaces

open IsCyclotomicExtension Finset Polynomial Complex Fintype ZMod NeZero

namespace CyclotomicTower.Parameters

variable {P : Parameters} {s : ℕ}

/-- If the prime `p` divides `N`, then substituting `X ^ (p ^ k)` in the cyclotomic polynomial of
order `N` gives that of order `N p ^ k`, over any commutative ring `R`. -/
lemma expand_pow_cyclotomic {p N : ℕ} (hp : p.Prime) (hpN : p ∣ N) (k : ℕ) (R : Type*)
    [CommRing R] : expand R (p ^ k) (cyclotomic N R) = cyclotomic (N * p ^ k) R := by
  induction k with
  | zero => simp
  | succ k ih =>
    -- One more factor `p`: substituting `X ^ p` in `cyclotomic M` gives `cyclotomic (M p)` for
    -- `p ∣ M = N p ^ k`.
    rw [pow_succ', expand_mul, ih, cyclotomic_expand_eq_cyclotomic hp (hpN.mul_right _)]
    ring_nf

lemma expand_towerDeg_cyclotomic :
    expand ℂ (towerDeg s) (cyclotomic P.q₀ ℂ) = cyclotomic (P.q₁ s) ℂ := by
  -- `towerDeg s` is a power of 3 times a power of 2, and both primes divide `q₀`.
  rw [q₁, towerDeg, expand_mul, expand_pow_cyclotomic Nat.prime_two P.two_dvd_q₀,
    expand_pow_cyclotomic Nat.prime_three (P.three_dvd_q₀.mul_right _), mul_right_comm, mul_assoc]

/-- The number of infinite places `Core.numInfPlaces` of E = K(ζ), ζ of order q₁ = 3^c 2^s q₀, is
3^c 2^s φ(q₀), where 3^c 2^s = `CyclotomicTower.towerDeg` s and φ is Euler's totient function. -/
lemma numInfPlaces_E (s : ℕ) : Core.numInfPlaces (P.E s) = towerDeg s * P.q₀.totient := by
  -- The places correspond to `(ZMod q₁)ˣ`; compare degrees in `expand_towerDeg_cyclotomic`.
  have h_deg : (P.q₁ s).totient = P.q₀.totient * towerDeg s := by
    simp [← natDegree_cyclotomic _ ℂ, ← expand_towerDeg_cyclotomic, natDegree_expand]
  simp [card_congr (P.placeMulEquiv s).toEquiv, h_deg, mul_comm]

/-- Given that `P.q₀` divides `P.q₁ s` (`h_dvd`), exactly `towerDeg s = P.q₁ s / P.q₀` elements `v`
of `P.Φ s`, the infinite places of `P.E s`, have class `1` modulo `P.q₀`
(`CyclotomicTower.Parameters.placeClass`). -/
lemma card_placeClass_eq_one_eq_towerDeg (h_dvd : P.q₀ ∣ P.q₁ s) :
    #{v : P.Φ s | P.placeClass h_dvd v = 1} = towerDeg s := by
  -- The homomorphism `P.placeClass h_dvd` is onto `(ZMod q₀)ˣ`, so its kernel has index `φ(q₀)` in
  -- the group of the `towerDeg s * φ(q₀)` infinite places.
  have h_index : (P.placeClass h_dvd).ker.index = P.q₀.totient := by
    simp [placeClass, Subgroup.index_ker, unitsMap_surjective]
  simpa [h_index, numInfPlaces_E, ne, Fintype.card_subtype] using
    (P.placeClass h_dvd).ker.card_mul_index

lemma isPrimitiveRoot_zeta : IsPrimitiveRoot (P.ζ s) (P.q₁ s) := zeta_spec ..

/-! ### The action on the root of unity, and places named by integers -/

/-- The embedding `Φ (v * v')` at the place `v * v'` is `Φ v` composed with the automorphism
`P.galOfPlace s v'` of `P.E s` attached to `v'`: `Φ (v * v') x = Φ v (P.galOfPlace s v' x)`. -/
lemma phi_mul (v v' : P.Φ s) (x : P.E s) : Φ (v * v') x = Φ v (P.galOfPlace s v' x) := by simp [Φ]

/-- The involution `star` of the CM field `E` inverts `ζ`. -/
@[simp]
lemma star_zeta : star (P.ζ s) = (P.ζ s)⁻¹ := by
  -- Under an embedding in `ℂ` a root of unity has norm `1`, so its inverse is its conjugate.
  have h_norm : ‖Φ 1 (P.ζ s)‖ = 1 :=
    (isPrimitiveRoot_zeta.map_of_injective (Φ 1).injective).norm'_eq_one out
  exact (Φ 1).injective (by simp [inv_eq_conj h_norm])

/-- The automorphism attached to the place `v` raises `ζ` to the residue modulo `q₁` that names
`v`, that is, the image of `v` in `(ℤ/q₁)ˣ` under `CyclotomicTower.Parameters.placeMulEquiv`. -/
lemma galOfPlace_zeta (v : P.Φ s) :
    P.galOfPlace s v (P.ζ s) = P.ζ s ^ (P.placeMulEquiv s v : ZMod (P.q₁ s)).val := by
  simp [placeMulEquiv, ζ]

lemma two_pow_dvd_q₁ : 2 ^ (s + 1) ∣ P.q₁ s :=
  (dvd_of_eq (pow_succ' 2 s)).trans (mul_dvd_mul P.two_dvd_q₀ (dvd_mul_left _ _))

/-- The `i`-th power of the place named by `ν` is the place named by `ν ^ i`. This holds also for
`ν` not prime to `q₁`, when both sides are the identity place. -/
lemma placeOfInt_pow {ν : ℤ} (i : ℕ) : P.placeOfInt s ν ^ i = P.placeOfInt s (ν ^ i) := by
  by_cases h_unit : IsUnit (ν : ZMod (P.q₁ s))
  · have h_eq : (h_unit.pow i).unit = h_unit.unit ^ i := Units.ext (by simp)
    simp [placeOfInt, h_unit, h_unit.pow i, h_eq]
  · cases i <;> simp [placeOfInt, h_unit]

/-- For `ν` prime to `q₀`, the place named by `ν` (`CyclotomicTower.Parameters.placeOfInt`) corresponds to the
residue of `ν` under the isomorphism of the group of places with `(ℤ/q₁)ˣ`. -/
lemma placeMulEquiv_placeOfInt {ν : ℤ} (h_cop : IsCoprime ν P.q₀) :
    (P.placeMulEquiv s (P.placeOfInt s ν) : ZMod (P.q₁ s)) = ν := by
  -- `ν` is prime to `2` and `3`, which divide `q₀`, hence to `q₁ = q₀ 3 ^ c 2 ^ s`.
  have h_two : IsCoprime 2 ν := h_cop.symm.mono (mod_cast P.two_dvd_q₀) dvd_rfl
  have h_three : IsCoprime 3 ν := h_cop.symm.mono (mod_cast P.three_dvd_q₀) dvd_rfl
  have h_unit : IsUnit (ν : ZMod (P.q₁ s)) := by
    simp [towerDeg, coe_int_isUnit_iff_isCoprime, IsCoprime.mul_left_iff, IsCoprime.pow_left,
      h_cop.symm, h_two, h_three]
  simp [placeOfInt, h_unit]

/-- For `ν` prime to `q₀`, the place named by `ν` (`CyclotomicTower.Parameters.placeOfInt`) has class `ν` modulo
each divisor `m` of `q₁`, `placeClass` being the reduction to `(ℤ/m)ˣ` of `(ℤ/q₁)ˣ`. -/
lemma placeClass_placeOfInt {ν : ℤ} (h_cop : IsCoprime ν P.q₀) {m : ℕ} {h_dvd : m ∣ P.q₁ s} :
    (P.placeClass h_dvd (P.placeOfInt s ν) : ZMod m) = ν := by
  simp [placeClass, unitsMap_val, placeMulEquiv_placeOfInt h_cop, h_dvd]

/-- For an integer ν prime to q₀, the element of Gal(E/K) attached to the infinite place named by ν
(`CyclotomicTower.Parameters.placeOfInt`) sends the chosen primitive q₁-th root of unity ζ to ζ^ν. -/
lemma galOfPlace_placeOfInt_zeta {ν : ℤ} (h_cop : IsCoprime ν P.q₀) :
    P.galOfPlace s (P.placeOfInt s ν) (P.ζ s) = P.ζ s ^ ν := by
  -- The exponent in `galOfPlace_zeta` is `ν % q₁`, and `ζ ^ q₁ = 1`.
  calc P.galOfPlace s (P.placeOfInt s ν) (P.ζ s) = P.ζ s ^ (ν % (P.q₁ s : ℤ)) := by
        rw [galOfPlace_zeta, placeMulEquiv_placeOfInt h_cop, ← zpow_natCast, val_intCast]
    _ = P.ζ s ^ ν := by
        rw [Int.emod_def, zpow_sub₀ (isPrimitiveRoot_zeta.ne_zero (NeZero.ne _)), zpow_mul,
          isPrimitiveRoot_zeta.zpow_eq_one, one_zpow, div_one]

/-- For parameters `P`, no power of the prime `d` is congruent to `-1` modulo `q₀`. As `d` is odd
and `q₀` divides `2 (d + 1)` but not `d + 1`, we have `d ^ 2 = 1` in `ZMod q₀`, and the powers `1`
and `d` of `d` both differ from `-1`. -/
lemma d_pow_ne_neg_one (n : ℕ) : (P.d : ZMod P.q₀) ^ n ≠ -1 := by
  -- In `ZMod q₀` we have `2 (d + 1) = 0` and `d + 1 ≠ 0`, with `d = 2 w + 1` odd. So `d ^ 2 = 1`,
  -- and the powers of `d` are `1` and `d`, both different from `-1`.
  obtain ⟨w, hw⟩ : Odd P.d := P.d_prime.odd_of_ne_two (P.sixty_four_lt_d.trans' (by norm_num)).ne'
  have hd : (P.d : ZMod P.q₀) = 2 * w + 1 := by simp [hw]
  have h_zero : 2 * (P.d + 1 : ZMod P.q₀) = 0 :=
    mod_cast (natCast_eq_zero_iff _ _).2 P.q₀_dvd_and_not_dvd.1
  have h_ne : (P.d + 1 : ZMod P.q₀) ≠ 0 :=
    mod_cast (natCast_eq_zero_iff _ _).not.2 P.q₀_dvd_and_not_dvd.2
  have h_sq : (P.d : ZMod P.q₀) ^ 2 = 1 := by linear_combination (P.d + 1) * hd + w * h_zero
  induction n using Nat.twoStepInduction with
  | zero =>
    -- If `1 = -1` then `2 = 0`, so `d + 1 = 2 (w + 1) = 0`.
    exact fun h_one ↦ h_ne (by linear_combination hd + (w + 1) * h_one)
  | one => exact fun h_one ↦ h_ne (by linear_combination h_one)
  | more n ih _ => simpa [pow_add, h_sq] using ih

/-- Let `ν` be an integer and suppose `q₀ ∣ q₁`. The place `P.placeOfInt s ν` of `E` is the one that
corresponds to `ν mod q₁` under the isomorphism of the group of places with `(ℤ/q₁)ˣ` if `ν` is a
unit modulo `q₁`, and the identity place otherwise; `P.placeClass h_dvd` reduces the element of
`(ℤ/q₁)ˣ` of a place modulo `q₀`. This class is `-1` if and only if `ν ≡ -1` modulo `q₀`. -/
@[simp]
lemma placeClass_placeOfInt_eq_neg_one_iff {ν : ℤ} (h_dvd : P.q₀ ∣ P.q₁ s) :
    P.placeClass h_dvd (P.placeOfInt s ν) = -1 ↔ (ν : ZMod P.q₀) = -1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- If `ν` is no unit mod `q₁` then `P.placeOfInt s ν = 1`, whose class is `1 ≠ -1`.
    have h_val : (if IsUnit (ν : ZMod (P.q₁ s)) then (ν : ZMod P.q₀) else 1) = -1 := by
      simpa [placeOfInt, apply_dite, placeClass, Units.ext_iff, unitsMap_val] using h
    split_ifs at h_val
    · exact h_val
    · exact absurd h_val (by simpa using P.d_pow_ne_neg_one 0)
  · have h_cop : IsCoprime ν P.q₀ := ((coe_int_isUnit_iff_isCoprime ..).1 (by simp [h])).symm
    simp [Units.ext_iff, placeClass_placeOfInt h_cop, h]

end CyclotomicTower.Parameters

end InfinitePlaces

/-! ## Roots of unity of E and norms to K -/

namespace CyclotomicTower.Parameters

variable {P : Parameters} {s : ℕ}

open scoped Classical in
/-- For a root of unity `y` in `P.E s`, the unique exponent `k < P.q₁ s` with
`P.ζ s ^ k = y`. The generator has order `P.q₁ s`, so at most one exponent in that range
matches. The finite maximum is zero when the set of matching exponents is empty. -/
noncomputable def zetaExponent (P : Parameters) (s : ℕ) (y : P.E s) : ℕ :=
  ((Finset.range (P.q₁ s)).filter fun k ↦ P.ζ s ^ k = y).sup id

/-- For parameters `P : Parameters` and a level `s` (both implicit), every root of unity `y`
(element of finite order) of the field `P.E s` is a power `ζ P s ^ k` with `k < P.q₁ s`. -/
lemma zetaExponent_spec {y : P.E s} (hy : IsOfFinOrder y) :
    P.zetaExponent s y < P.q₁ s ∧ P.ζ s ^ P.zetaExponent s y = y := by
  classical
  suffices hyq : y ^ P.q₁ s = 1 by
    obtain ⟨k, hk, he⟩ := isPrimitiveRoot_zeta.eq_pow_of_pow_eq_one hyq
    let S := (Finset.range (P.q₁ s)).filter fun i ↦ P.ζ s ^ i = y
    have hS : S.Nonempty := ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, he⟩⟩
    have hm : P.zetaExponent s y ∈ S := by
      simpa only [Set.image_id, Finset.mem_coe, zetaExponent, S] using
        (Finset.sup_mem_of_nonempty (f := id) hS)
    exact ⟨Finset.mem_range.1 (Finset.mem_filter.1 hm).1, (Finset.mem_filter.1 hm).2⟩
  by_contra h_ne
  have : NeZero (orderOf y) := ⟨hy.orderOf_pos.ne'⟩
  -- The roots of unity of `ℚ(ζ_{q₁ d})` form a group of order `q₁ d`, this number being even.
  have h_dvd : orderOf y ∣ P.q₁ s * P.d := by
    simpa [IsCyclotomicExtension.Rat.torsionOrder_eq (n := P.q₁ s * P.d), parity_simps,
      even_iff_two_dvd.2 P.two_dvd_q₀] using NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot
        ((IsPrimitiveRoot.orderOf y).map_of_injective toCycloField.injective)
  -- As `d` is prime and `y ^ q₁ ≠ 1`, the order of `y ^ q₁` is exactly `d`.
  have h_prim : IsPrimitiveRoot (y ^ P.q₁ s) P.d :=
    .iff_orderOf.2 (orderOf_eq_prime (by rwa [← pow_mul, ← orderOf_dvd_iff_pow_eq_one]) h_ne)
  -- `φ(d) φ(q₁) ≤ [E : ℚ] = 2 φ(q₁)`, while `64 < d`.
  have h_finrank : Module.finrank ℚ (P.E s) = 2 * (P.q₁ s).totient := by
    simp [finrank_eq_two_mul_card_infinitePlace, Fintype.card_congr (P.placeMulEquiv s).toEquiv]
  have h_mul : P.d.totient * (P.q₁ s).totient ≤ 2 * (P.q₁ s).totient :=
    (totient_mul_totient_le_finrank _ _ (P.coprime_q₁_d s) isPrimitiveRoot_zeta h_prim).trans
      h_finrank.le
  rw [Nat.totient_prime P.d_prime] at h_mul
  have h_le : P.d - 1 ≤ 2 := Nat.le_of_mul_le_mul_right h_mul (Nat.totient_pos.2 (NeZero.pos _))
  exact absurd P.sixty_four_lt_d (by omega)

/-- The norm of `ζ` from `E` to `K` is `1`, as `q₁ ≠ 2`. -/
lemma norm_zeta_eq_one : Algebra.norm P.K (ζ P s) = 1 := by
  have h_le : 1680 ≤ P.q₁ s := Nat.le_of_dvd (NeZero.pos _) (P.dvd_q₀.mul_right _)
  exact isPrimitiveRoot_zeta.norm_eq_one (by omega) (P.irreducible_cyclotomic s)

/-- Let `Φ v` be the embedding of `E` in `ℂ` chosen at the infinite place `v`: it induces `v` and
fixes `K = ℚ(√-d)`, and each `K`-embedding of `E` is `Φ v` for exactly one place `v`. The product
over all `v` of the images `Φ v y` is the norm of `y` from `E` to `K`, seen in `ℂ`. -/
lemma prod_phi_eq_norm {y : P.E s} :
    ∏ v : NumberField.InfinitePlace (P.E s), Φ v y = Algebra.norm P.K y := by
  -- The norm is the product of the Galois conjugates `galOfPlace v y`; apply the embedding `Φ 1`,
  -- which fixes `K` and carries `galOfPlace v y` to `Φ v y`.
  have h_conj (v : P.Φ s) : Φ v y = Φ 1 (P.galOfPlace s v y) := by simpa using phi_mul 1 v y
  have h_norm : algebraMap P.K (P.E s) (Algebra.norm P.K y) = ∏ v, P.galOfPlace s v y := by
    rw [Algebra.norm_eq_prod_automorphisms]
    exact ((P.galOfPlace s).toEquiv.prod_comp (· y)).symm
  simp [← phi_algebraMap P s 1 (Algebra.norm P.K y), h_norm, h_conj]

end CyclotomicTower.Parameters

end
