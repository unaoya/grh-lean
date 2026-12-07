module

public import GaloisRepresentations.Selmer.ClassField.GreenbergWiles.RelationsModL
public import KeyTheorems.GoodTwists.PrimeTriangles.MaximalRealGalois

/-!
# Kummer maps

Throughout, `p` is a prime and `E` is a CM field in the algebraic closure `Ω` of `ℚ` that contains a
primitive `5040`-th root of unity (`Selmer.CMFieldWithRoot5040`). We pass from `E` to its maximal real
subfield `F`. We write `G = Gal(Ω/E)` and `G_F = Gal(Ω/F)`, `c` for the chosen complex conjugation
and `G_ν` for the elements of `G` that fix the `p ^ ν`-th roots of unity. A Kummer map is the
restriction to `G` of a relation over `F` for the module `ℤ/p^ν` on which `G_F` acts by a power of
`cyc⁺`, the extension to `G_F` of the cyclotomic character of `G` that is `1` at `c`.

* `GoodTwists.Selmer.IsNuSplitPlace`: a prime of degree one off `p` with a Frobenius element in `G_ν`.
* `GoodTwists.Selmer.IsKummerMap`, `GoodTwists.Selmer.IsKummerMap.hasKummerType`: Kummer maps are odd
  homomorphisms on `G_ν`, and conjugation by `g` multiplies those of exponent `e` by
  `cyc(g) ^ (e + 1)`.
* `GoodTwists.Selmer.IsKummerMap.sum_eq_zero`: the reciprocity law for Kummer maps and even classes;
  `GoodTwists.Selmer.IsKummerMap.nsmul_apply_tameGenerator_eq_zero` is the case where one term is left.
* `GoodTwists.Selmer.exists_card_lt_finrank_kummerReductions`: there are many Kummer maps modulo `p`.

Notions from other files:
* `NumberFields.FrobeniusDatum`: a prime `w` of `E` of prime norm, a place `valuationSubring` of `Ω` above it
  and a geometric Frobenius element `frob` at that place.
* `Selmer.RelationSetting`: a discrete Galois module with local conditions;
  `Selmer.RelationSetting.relations` is the module of relations off a finite set `T` of primes, in
  place of dual cocycles; `GoodTwists.Selmer.IsKummerMap` spells the notion out in the case used here.
* `GoodTwists.Selmer.evenClasses`: for a coefficient ring `O` and a set `S` of primes of `E`, the even
  classes in `(O/p^ν)(-e)` that are unramified off `p`, `S` and `S̄` and vanish on
  `shaLocalSet p E 1`, the elements of `ker cyc` in decomposition groups above `p`.
* `NumberFields.cyclotomicCharMod`: the cyclotomic character modulo `N`; `NumberFields.cyclotomicChar` is the `p`-adic
  one, written `cyc`.

## Relation to the literature

Source: new. Kummer maps, their reciprocity law with even classes, and their number modulo p, shown
for this proof.
-/

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields Selmer ThetaFunction UnitaryGroups

@[expose] public section


open Rows

open GoodTwists

noncomputable section

namespace GoodTwists
namespace Selmer
open CyclotomicTower.Selmer MatrixAlgebra.Selmer NumberFields.Selmer Selmer

open NumberField Cohomology IsCMField Function Fintype PadicInt Subgroup Finset DiscreteModule QZ

variable {p : ℕ} [ThePrime p] {E : Type} [Field E] [CMFieldWithRoot5040 E]

section Kummer

variable {ν : ℕ} (e : ℕ) {I : Type}

/-- The index used by `familyPlace` when the prime lies below the family. -/
noncomputable def familyPlaceIndex {x : I → FrobeniusDatum E} {u : FinPlace (maximalRealSubfield E)}
    (hu : ∃ i : I, primeBelowPlus (x i).place = u) : I :=
  hu.choose

open Classical in
/-- A place of `Ω` above each prime `u` of `F`; if `u` lies below a member of the family `x`, it is
the place of such a member. -/
def familyPlace (x : I → FrobeniusDatum E) (u : FinPlace (maximalRealSubfield E)) : ClosurePlace :=
  if h : ∃ i : I, primeBelowPlus (x i).place = u then (x (familyPlaceIndex h)).valuationSubring else placeOver u

/-- If the prime `u` of `F` lies below a member of the family `x`, then `familyPlace x u` is the
place of such a member. -/
lemma familyPlaceIndex_spec {x : I → FrobeniusDatum E} {u : FinPlace (maximalRealSubfield E)}
    (hu : ∃ i : I, primeBelowPlus (x i).place = u) :
    primeBelowPlus (x (familyPlaceIndex hu)).place = u ∧
      familyPlace x u = (x (familyPlaceIndex hu)).valuationSubring :=
  ⟨hu.choose_spec, dite_eq_left hu⟩

/-- The place `familyPlace x u` of `Ω` lies above the prime `u` of `F`. -/
lemma isPlaceOver_familyPlace {x : I → FrobeniusDatum E} (u : FinPlace (maximalRealSubfield E)) :
    IsPlaceOver (familyPlace x u) u := by
  by_cases hu : ∃ i : I, primeBelowPlus (x i).place = u
  · obtain ⟨h_prime, h_place⟩ := familyPlaceIndex_spec hu
    rw [h_place]
    have h_at := (x (familyPlaceIndex hu)).isPlaceOver.isPlaceOver_below (K := maximalRealSubfield E)
    exact (congrArg (fun v ↦ IsPlaceOver (x (familyPlaceIndex hu)).valuationSubring v) h_prime).mp h_at
  · simpa [familyPlace, hu] using u.isPlaceOver_placeOver

/-- At the specified place, the inverse of geometric Frobenius is arithmetic Frobenius
over the maximal real subfield. -/
lemma isFrob_of_primeBelowPlus_eq (x : FrobeniusDatum E)
    {u : FinPlace (maximalRealSubfield E)} (hu : primeBelowPlus x.place = u) :
    IsFrob x.valuationSubring u.q (toGalPlus E x.frob⁻¹) := by
  rw [← hu]
  simpa [q_primeBelowPlus, isFrob_toGalPlus_iff, -map_inv] using x.isFrob_inv

/-- If the prime `u` of `F` lies below a member of the family `x`, then for some `i` the inverse of
the geometric Frobenius element of `x i` is an arithmetic Frobenius element of `G_F` (for the norm
`u.q` of `u`) at `familyPlace x u`, the chosen place of `Ω` above `u`. -/
lemma isFrob_familyPlaceIndex {x : I → FrobeniusDatum E} {u : FinPlace (maximalRealSubfield E)}
    (hu : ∃ i : I, primeBelowPlus (x i).place = u) :
    IsFrob (familyPlace x u) u.q (toGalPlus E (x (familyPlaceIndex hu)).frob⁻¹) := by
  obtain ⟨h_prime, h_place⟩ := familyPlaceIndex_spec hu
  rw [h_place]
  exact isFrob_of_primeBelowPlus_eq _ h_prime

variable (p) in
/-- The set `S₀` of the primes of `F` above `p` or below a member of the finite family `x`.
The former name `familyPrimes` referred to the primes below the given family. -/
def placesAbovePOrBelowFamily [Finite I] (x : I → FrobeniusDatum E) :
    Finset (FinPlace (maximalRealSubfield E)) :=
  (Set.toFinite (placesDividing (maximalRealSubfield E) p ∪
    Set.range fun i : I ↦ primeBelowPlus (x i).place)).toFinset

lemma mem_placesAbovePOrBelowFamily [Finite I] {x : I → FrobeniusDatum E}
    {u : FinPlace (maximalRealSubfield E)} :
    u ∈ placesAbovePOrBelowFamily p x ↔
      (p : 𝓞 (maximalRealSubfield E)) ∈ u.asIdeal ∨ ∃ i : I, primeBelowPlus (x i).place = u :=
  Set.Finite.mem_toFinset _

/-- The decomposition group at a specified `ν`-split datum above a prime off `p`
acts trivially under the cyclotomic character modulo `p ^ ν`. -/
lemma cyclotomicPlusMod_eq_one_of_mem_decompGroup_at {d : FrobeniusDatum E}
    (hd : IsNuSplitPlace ν d) {u : FinPlace (maximalRealSubfield E)}
    (hu : primeBelowPlus d.place = u) (hℓ : (p : 𝓞 (maximalRealSubfield E)) ∉ u.asIdeal)
    {g : Gal(Ω/maximalRealSubfield E)} (hg : g ∈ decompGroup Gal(Ω/maximalRealSubfield E) d.valuationSubring) :
    cyclotomicPlusMod p E ν g = 1 := by
  have h_place : IsPlaceOver d.valuationSubring u := by
    rw [← hu]
    exact d.isPlaceOver.isPlaceOver_below (K := maximalRealSubfield E)
  obtain ⟨-, h_cyc : cyclotomicCharMod Ω (p ^ ν) d.frob = 1⟩ := hd
  have h_frob : toGalPlus E d.frob⁻¹ ∈ (cyclotomicPlusMod p E ν).ker := by
    rw [MonoidHom.mem_ker, cyclotomicPlusMod_apply, ofGalPlus_toGalPlus, map_inv, h_cyc, inv_one]
  have h_inertia :
      inertiaGroup Gal(Ω/maximalRealSubfield E) d.valuationSubring ≤ (cyclotomicPlusMod p E ν).ker :=
    fun a ha ↦ cyclotomicPlusMod_eq_one ν
      (cyclotomicPlus_eq_one_of_mem_inertiaAbove ⟨u, hℓ, _, h_place, ha⟩)
  exact h_place.decompGroup_le (isFrob_of_primeBelowPlus_eq d hu) (isOpen_ker_cyclotomicPlusMod ν) h_inertia h_frob hg

/-- Let `F` be the maximal real subfield of `E`, `x` a finite family of `ν`-split places and `u` a
prime of `F` off `p` below a member of `x`. Then the decomposition group of `familyPlace x u`, the
chosen place above `u`, lies in the kernel of `cyc⁺` modulo `p ^ ν`, because inertia and a Frobenius
element do. -/
lemma cyclotomicPlusMod_eq_one_of_mem_decompGroup {x : I → FrobeniusDatum E}
    (hx : ∀ i : I, IsNuSplitPlace ν (x i)) {u : FinPlace (maximalRealSubfield E)}
    (hu : ∃ i : I, primeBelowPlus (x i).place = u)
    (hℓ : (p : 𝓞 (maximalRealSubfield E)) ∉ u.asIdeal) {g : Gal(Ω/maximalRealSubfield E)}
    (hg : g ∈ decompGroup Gal(Ω/maximalRealSubfield E) (familyPlace x u)) :
    cyclotomicPlusMod p E ν g = 1 := by
  obtain ⟨h_prime, h_place⟩ := familyPlaceIndex_spec hu
  exact cyclotomicPlusMod_eq_one_of_mem_decompGroup_at (hx (familyPlaceIndex hu)) h_prime hℓ
    (h_place ▸ hg)

/-- The setting over `F` for the exponent `e` and a finite family `x` of `ν`-split places: the
module `ℤ/p^ν` with the action `(cyc⁺) ^ (-e)`, the subgroup `G_ν`, and the set `S₀` of the primes
of `F` above `p` or below `x`. The local condition at a prime `u` consists of the functions on the
decomposition group of `familyPlace x u` that vanish on its part in `ker cyc⁺` if `u` lies above
`p`, and that vanish everywhere otherwise. -/
def kummerSetting [Finite I] {x : I → FrobeniusDatum E} (hx : ∀ i : I, IsNuSplitPlace ν (x i)) :
    RelationSetting (tateTwistPlus p E ν e) (p ^ ν) where
  nsmul_eq_zero a := by simp [CharP.cast_eq_zero]
  subgroup := cyclotomicKerPlus p E ν
  apply_eq_of_mem g hg a := LinearMap.congr_fun
    (tateTwistPlus_ρ_eq_one e (cyclotomicKerPlus_le_ker ν hg)) a
  cyclotomicCharMod_eq_one _ hg := (mem_inf.1 hg).right
  notMem_of_isComplexConj hc hc_mem := notMem_range_toGalPlus hc (mem_inf.1 hc_mem).left
  ρ_eq_one_of_isComplexConj hc :=
    tateTwistPlus_ρ_eq_one e (cyclotomicPlusMod_eq_one ν
      (cyclotomicPlus_eq_one_of_isComplexConj hc))
  localPrimes := placesAbovePOrBelowFamily p x
  unramified := by
    rintro g ⟨u, hu, hg⟩
    exact tateTwistPlus_ρ_eq_one e (cyclotomicPlusMod_eq_one ν
      (cyclotomicPlus_eq_one_of_mem_inertiaAbove
      ⟨u, fun hℓ ↦ hu (mem_placesAbovePOrBelowFamily.2 (.inl hℓ)), hg⟩))
  place := familyPlace x
  isPlaceOver := isPlaceOver_familyPlace
  allowed u := .pi {g | (p : 𝓞 (maximalRealSubfield E)) ∈ u.asIdeal → cyclotomicPlus p E g = 1} ⊥
  coboundary_le u hu := by
    rintro _ ⟨a, rfl⟩ g hg
    have g_triv : cyclotomicPlusMod p E ν g = 1 := by
      by_cases hℓ : (p : 𝓞 (maximalRealSubfield E)) ∈ u.asIdeal
      exacts [cyclotomicPlusMod_eq_one ν (hg hℓ), cyclotomicPlusMod_eq_one_of_mem_decompGroup hx
        ((mem_placesAbovePOrBelowFamily.1 hu).resolve_left hℓ) hℓ g.property]
    change (tateTwistPlus p E ν e).ρ g a - a = 0
    simp [tateTwistPlus_ρ_eq_one e g_triv]

/-- A Kummer map of exponent `e` off `T` for the family `x` of `ν`-split places: the restriction to
`G` of a relation off `T` in `kummerSetting e hx`, where `n ∈ ℤ/p^ν` stands for the character
`a ↦ a n / p ^ ν` of `ℤ/p^ν`. It vanishes outside `G_ν`.

Let `M` be `ℤ/p^ν` with the action `(cyc⁺) ^ (-e)`. A relation off `T`
(`Selmer.RelationSetting.IsRelation`) is a locally constant homomorphism `y : G_ν → Hom(M, ℚ/ℤ)`,
extended by zero to `G_F`, with `y (g u g⁻¹) = cyc(g) · y u ∘ g⁻¹`, zero on inertia at the primes
outside `T`, and such that `∑ p, y(φ_p)(z(γ_p)) = 0`. This sum runs over any finite family of
distinct primes `p ∉ T` of `F` with Frobenius elements `φ_p ∈ G_ν` and tame generators `γ_p`, and
`z` is any cocycle in `M` that satisfies the local conditions at `S₀`, vanishes at complex
conjugations and is unramified off `S₀` and the `p`. These are properties of the restriction to
`G_ν` of a dual cocycle, with ramification allowed at the possibly larger set `T`. -/
def IsKummerMap [Finite I] {x : I → FrobeniusDatum E} (hx : ∀ i : I, IsNuSplitPlace ν (x i))
    (T : Finset (FinPlace (maximalRealSubfield E))) (ψ : Gal(Ω/E) → ZMod (p ^ ν)) : Prop :=
  ∃ y ∈ (kummerSetting e hx).relations T,
    ∀ (g : Gal(Ω/E)) (a : ZMod (p ^ ν)), y (toGalPlus E g) a = ofZMod (p ^ ν) (a * ψ g)

end Kummer

/-- A function `ψ : G → ℤ/p^ν` has the Kummer type of exponent `e` if it is locally constant and, on
the kernel `G_ν` of the cyclotomic character modulo `p ^ ν`, it is a homomorphism that complex
conjugation negates and that conjugation by `g ∈ G` multiplies by `cyc(g) ^ (e + 1)`. -/
structure HasKummerType (ν e : ℕ) (ψ : Gal(Ω/E) → ZMod (p ^ ν)) : Prop where
  /-- `ψ` is continuous for the discrete topology. -/
  isLocallyConstant : IsLocallyConstant ψ
  /-- `ψ` is a homomorphism on `G_ν`. -/
  map_mul {a b : Gal(Ω/E)} : cyclotomicCharMod Ω (p ^ ν) a = 1 → cyclotomicCharMod Ω (p ^ ν) b = 1 →
    ψ (a * b) = ψ a + ψ b
  /-- `ψᶜ = -ψ` on `G_ν`. -/
  map_conjGal {a : Gal(Ω/E)} : cyclotomicCharMod Ω (p ^ ν) a = 1 → ψ (conjGal a) = -ψ a
  /-- `ψ (g a g⁻¹) = cyc(g) ^ (e + 1) ψ a` for `a ∈ G_ν`. -/
  map_conj (g : Gal(Ω/E)) {a : Gal(Ω/E)} : cyclotomicCharMod Ω (p ^ ν) a = 1 →
    ψ (g * a * g⁻¹) = cyclotomicCharMod Ω (p ^ ν) g ^ (e + 1) * ψ a

namespace HasKummerType

/-- On the cyclotomic kernel a Kummer-type function is a homomorphism to the additive residues. -/
def restrictAddHom {ν e : ℕ} {ψ : Gal(Ω/E) → ZMod (p ^ ν)} (hψ : HasKummerType ν e ψ) :
    Additive (cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (p ^ ν)).ker →+ ZMod (p ^ ν) :=
  AddMonoidHom.mk' (fun g ↦ ψ (Additive.toMul g).val) fun g h ↦
    hψ.map_mul (Additive.toMul g).property (Additive.toMul h).property

/-- A function of Kummer type takes inverses to negatives on the elements that fix the
`p ^ ν`-th roots of unity. -/
lemma map_inv {ν e : ℕ} {ψ : Gal(Ω/E) → ZMod (p ^ ν)} (hψ : HasKummerType ν e ψ) {a : Gal(Ω/E)}
    (ha : cyclotomicCharMod Ω (p ^ ν) a = 1) : ψ a⁻¹ = -ψ a :=
  hψ.restrictAddHom.map_neg (Additive.ofMul ⟨a, ha⟩)

/-- A function of Kummer type takes powers to multiples on the elements that fix the `p ^ ν`-th
roots of unity. -/
lemma map_pow {ν e : ℕ} {ψ : Gal(Ω/E) → ZMod (p ^ ν)} (hψ : HasKummerType ν e ψ) {a : Gal(Ω/E)}
    (ha : cyclotomicCharMod Ω (p ^ ν) a = 1) (n : ℕ) : ψ (a ^ n) = n * ψ a := by
  let u : (cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (p ^ ν)).ker := ⟨a, ha⟩
  have h_step : Additive.ofMul (u ^ n) = n • Additive.ofMul u := rfl
  have h_power :
      hψ.restrictAddHom (Additive.ofMul (u ^ n)) = n • hψ.restrictAddHom (Additive.ofMul u) :=
    (congrArg hψ.restrictAddHom (h_step)).trans
      (hψ.restrictAddHom.map_nsmul n (Additive.ofMul u))
  exact h_power.trans (nsmul_eq_mul _ _)

end HasKummerType

/-- Let `ψ` be a Kummer map of exponent `e` off `T`: the value at `g ∈ G` of a relation `y` is the
character `a ↦ a ψ(g) / p ^ ν` of `ℤ/p^ν`. Then `ψ` is locally constant, and on `G_ν` it is a
homomorphism that complex conjugation negates and that conjugation by `g ∈ G` multiplies by
`cyc(g) ^ (e + 1)`. -/
theorem IsKummerMap.hasKummerType {ν e : ℕ} {I : Type} [Finite I] {x : I → FrobeniusDatum E}
    {hx : ∀ i : I, IsNuSplitPlace ν (x i)} {T : Finset (FinPlace (maximalRealSubfield E))}
    {ψ : Gal(Ω/E) → ZMod (p ^ ν)} (hψ : IsKummerMap e hx T ψ) : HasKummerType ν e ψ := by
  obtain ⟨y, (hy : (kummerSetting e hx).IsRelation T y), hyψ⟩ := hψ
  have h_val (g : Gal(Ω/E)) : ofZMod (p ^ ν) (ψ g) = y (toGalPlus E g) 1 := by rw [hyψ, one_mul]
  -- Conjugation by `g ∈ G_F` multiplies `ψ` by `cyc(g) cyc⁺(g) ^ e`.
  have h_conj (g : Gal(Ω/maximalRealSubfield E)) {a : Gal(Ω/E)}
      (ha : cyclotomicCharMod Ω (p ^ ν) a = 1) : y (g * toGalPlus E a * g⁻¹) 1 =
        ofZMod (p ^ ν) (cyclotomicCharMod Ω (p ^ ν) g * cyclotomicPlusMod p E ν g ^ e * ψ a) := by
    rw [hy.map_conj g _ (toGalPlus_mem_cyclotomicKerPlus_iff.2 ha), hyψ, tateTwistPlus_ρ]
    exact (map_nsmul (ofZMod (p ^ ν)) _ _).symm.trans (congrArg _ (by simp [mul_assoc]))
  refine ⟨?_, fun {a b} ha hb ↦ ?_, fun {a} ha ↦ ?_, fun g a ha ↦ ?_⟩
  · refine .desc ψ (ofZMod (p ^ ν)) ?_ ofZMod_injective
    rw [comp_def, funext h_val]
    exact (hy.isLocallyConstant.comp_continuous isOpenEmbedding_toGalPlus.continuous).comp (· 1)
  · apply ofZMod_injective
    rw [map_add, h_val, h_val, h_val, map_mul,
      hy.map_mul _ (toGalPlus_mem_cyclotomicKerPlus_iff.2 ha) _
        (toGalPlus_mem_cyclotomicKerPlus_iff.2 hb)]
    exact AddMonoidHom.add_apply _ _ _
  · -- At `c` the factor is `-1`.
    have h_cyc : cyclotomicPlusMod p E ν (conjPlus E) = 1 :=
      cyclotomicPlusMod_eq_one ν (cyclotomicPlus_eq_one_of_isComplexConj isComplexConj_conjPlus)
    have h_conj_c : y (toGalPlus E (conjGal a)) 1 = ofZMod (p ^ ν) (-ψ a) := by
      simpa [toGalPlus_conjGal, inv_eq_of_mul_eq_one_right conjPlus_mul_self, h_cyc,
        isComplexConj_conjPlus.cyclotomicCharMod_eq_neg_one] using h_conj (conjPlus E) ha
    exact ofZMod_injective ((h_val _).trans h_conj_c)
  · -- On `G` the factor is `cyc(g) ^ (e + 1)`.
    apply ofZMod_injective
    rw [h_val, map_mul, map_mul, map_inv, h_conj _ ha, cyclotomicPlusMod_apply, ofGalPlus_toGalPlus,
      show cyclotomicCharMod Ω (p ^ ν) (toGalPlus E g) = cyclotomicCharMod Ω (p ^ ν) g from rfl,
        pow_succ']

/-- Let `z` be a cocycle of `G` for `cyc ^ (-e)` modulo `p ^ ν` that is invariant under complex
conjugation. Its extension `z⁺` to `G_F`, given by `z⁺ (g c) = z g`, is a cocycle for
`(cyc⁺) ^ (-e)`. -/
lemma comp_ofGalPlus_mem_Z1 {ν e : ℕ} {z : Gal(Ω/E) → ZMod (p ^ ν)}
    (hz : z ∈ Z1 (charRep (ZMod (p ^ ν)) (cyclotomicCharMod Ω (p ^ ν) ^ e)⁻¹))
    (h_even : ∀ g : Gal(Ω/E), z (conjGal g) = z g) :
    z ∘ ofGalPlus ∈ Z1 (tateTwistPlus p E ν e).ρ := by
  refine ⟨hz.1.comp continuous_ofGalPlus, fun g h ↦ ?_⟩
  obtain h_mul | h_mul := ofGalPlus_mul_eq_or g h <;>
    simp [h_mul, hz.2, h_even, charRep, cyclotomicPlusMod_apply]

/-- Let `Ω` be the algebraic closure of `ℚ`, `F` the maximal real subfield of the CM field `E`, `x`
a finite family of `ν`-split places, `S₀` the set of primes of `F` above `p` or below `x`, and `P` a
set of primes of `F` disjoint from `S₀`. Let `z : Gal(Ω/E) → ℤ/p^ν` be a cocycle for `cyc ^ (-e)`
that is invariant under complex conjugation `c`, unramified off `p` and the primes above `P`, zero
on the part in `ker cyc` of the decomposition groups above `p`, and zero at the Frobenius elements
of `x`. Extend `z` to `z⁺ = z ∘ ofGalPlus` on `G_F = Gal(Ω/F)` by `z⁺ (g c) = z g`, and `cyc` to
`cyc⁺` by `cyc⁺ c = 1`. Then `2 z⁺` lies in `(kummerSetting e hx).cocycles P`: it is a cocycle of
`G_F` in `ℤ/p^ν` for `(cyc⁺) ^ (-e)`, is unramified off `S₀ ∪ P`, vanishes at complex conjugations,
and for `u ∈ S₀` vanishes on the decomposition group of the chosen place `familyPlace x u` (only on
its part in `ker cyc⁺` if `u` lies above `p`). -/
lemma two_nsmul_comp_ofGalPlus_mem_cocycles {ν e : ℕ} {I : Type} [Finite I]
    {x : I → FrobeniusDatum E} {hx : ∀ i : I, IsNuSplitPlace ν (x i)} {z : Gal(Ω/E) → ZMod (p ^ ν)}
    (hz : z ∈ Z1 (charRep (ZMod (p ^ ν)) (cyclotomicCharMod Ω (p ^ ν) ^ e)⁻¹))
    (h_even : ∀ g : Gal(Ω/E), z (conjGal g) = z g) {P : Set (FinPlace (maximalRealSubfield E))}
    (hP : ∀ u ∈ placesAbovePOrBelowFamily p x, u ∉ P)
    (h_unr : ∀ g ∈ inertiaAbove (primeBelowPlus ⁻¹'
      (placesDividing (maximalRealSubfield E) p ∪ P)ᶜ), z g = 0)
    (h_loc : ∀ g ∈ shaLocalSet p E 1, z g = 0) (h_frob : ∀ i : I, z (x i).frob = 0) :
    2 • (z ∘ ofGalPlus) ∈ (kummerSetting e hx).cocycles P := by
  -- `X` is `z⁺` as a cocycle.
  let X : Z1 (tateTwistPlus p E ν e).ρ := ⟨z ∘ ofGalPlus, comp_ofGalPlus_mem_Z1 hz h_even⟩
  obtain ⟨-, h_coc⟩ := X.2
  have h_ine (g : Gal(Ω/maximalRealSubfield E))
      (hg : g ∈ inertiaAbove (placesDividing _ p ∪ P)ᶜ) : (2 • X).1 g = 0 := by
    simp [X, h_unr _ (ofGalPlus_mem_inertiaAbove hg)]
  -- For `g ∈ ker cyc⁺` we have `2 z⁺ g = z⁺ (g ^ 2)`.
  have h_sq (g : Gal(Ω/maximalRealSubfield E)) (hg : cyclotomicPlus p E g = 1) :
      (2 • X).1 g = X.1 (g * g) := by
    rw [h_coc g g, tateTwistPlus_ρ_eq_one e (cyclotomicPlusMod_eq_one ν hg)]
    exact two_nsmul _
  have h_complex (c : Gal(Ω/maximalRealSubfield E)) (hc : IsComplexConj c) : (2 • X).1 c = 0 := by
    rw [h_sq c (cyclotomicPlus_eq_one_of_isComplexConj hc), hc.mul_self]
    simpa using h_coc 1 1
  -- Above `p`: `g ^ 2` lies in `G`, in the decomposition group and in the kernel of `cyc`.
  have h_above {u : FinPlace (maximalRealSubfield E)}
      (hℓ : (p : 𝓞 (maximalRealSubfield E)) ∈ u.asIdeal) {g : Gal(Ω/maximalRealSubfield E)}
      (hg : g ∈ decompGroup Gal(Ω/maximalRealSubfield E) (familyPlace x u))
      (hg_cyc : cyclotomicPlus p E g = 1) : (2 • X).1 g = 0 := by
    obtain ⟨s, hs⟩ := mul_self_mem_of_index_two index_range_toGalPlus g
    have hs_dec : toGalPlus E s ∈ decompGroup Gal(Ω/maximalRealSubfield E) (familyPlace x u) := by
      simpa only [hs] using mul_mem hg hg
    have hs_cyc : cyclotomicChar Ω p s = 1 := by
      rw [← ofGalPlus_toGalPlus s, ← cyclotomicPlus_apply, hs, map_mul, hg_cyc, one_mul]
    have hs_zero : z s = 0 :=
      h_loc s ⟨_, (isPlaceOver_familyPlace u).valuation_natCast_lt_one_iff.2 hℓ, hs_dec, hs_cyc⟩
    rw [h_sq g hg_cyc, ← hs]
    simpa [X] using hs_zero
  -- Below `x`: inertia and a Frobenius element topologically generate the decomposition group.
  have h_below {u : FinPlace (maximalRealSubfield E)} (hu : u ∈ placesAbovePOrBelowFamily p x)
      (hℓ : (p : 𝓞 (maximalRealSubfield E)) ∉ u.asIdeal) {g : Gal(Ω/maximalRealSubfield E)}
      (hg : g ∈ decompGroup Gal(Ω/maximalRealSubfield E) (familyPlace x u)) :
      (2 • X).1 g = 0 := by
    have h_place : IsPlaceOver (familyPlace x u) u := isPlaceOver_familyPlace u
    have h_below := (mem_placesAbovePOrBelowFamily.1 hu).resolve_left hℓ
    let i := familyPlaceIndex h_below
    have hi := isFrob_familyPlaceIndex h_below
    refine Z1.eq_zero_on_decompGroup (2 • X) h_place hi
      (fun a ha ↦ h_ine a ⟨u, not_or.2 ⟨hℓ, hP u hu⟩, _, h_place, ha⟩) ?_ g hg
    -- `map_inv` would move the inverse outside `toGalPlus`, hiding `ofGalPlus_toGalPlus`.
    have h_inv : z (x (familyPlaceIndex h_below)).frob⁻¹ = 0 :=
      (cocycleKer _ hz.2).inv_mem (h_frob i)
    simp [X, -map_inv, h_inv]
  refine ⟨⟨(2 • X).2, ?_⟩, ?_, h_complex⟩
  · -- Off `S₀ ∪ P` the prime lies in particular off `p` and `P`.
    rintro g ⟨u, hu, hg⟩
    exact h_ine g ⟨u, fun h ↦ hu (h.imp_left fun hℓ ↦ mem_placesAbovePOrBelowFamily.2 (.inl hℓ)), hg⟩
  rintro u hu ⟨g, hg⟩ hg_cyc
  by_cases hℓ : (p : 𝓞 (maximalRealSubfield E)) ∈ u.asIdeal
  exacts [h_above hℓ hg (hg_cyc hℓ), h_below hu hℓ hg]

omit [ThePrime p] in
/-- Let `F` be the maximal real subfield of `E`. If a prime `t` of `E` lies above `p`, or is the
place of one of the `w j` or a complex conjugate of one, then the prime of `F` below `t`
(`primeBelowPlus t`) lies above `p` or is below the place of one of the `w j`. -/
lemma primeBelowPlus_mem_of_mem_conjClosure {J : Type} {w : J → FrobeniusDatum E} {t : FinPlace E}
    (ht : t ∈ placesDividing E p ∪ Set.conjClosure (Set.range fun j : J ↦ (w j).place)) :
    primeBelowPlus t ∈ placesDividing (maximalRealSubfield E) p ∪
      Set.range fun j : J ↦ primeBelowPlus (w j).place := by
  obtain hℓ | ⟨j, hj⟩ | ⟨j, hj⟩ : (p : 𝓞 E) ∈ t.asIdeal ∨ (∃ j : J, (w j).place = t) ∨
      ∃ j : J, (w j).place = star t := by
    simpa [placesDividing] using ht
  · exact .inl (by simpa [placesDividing] using hℓ)
  · exact .inr ⟨j, by simp [hj]⟩
  · exact .inr ⟨j, by simp [hj, primeBelowPlus_star]⟩

/-- Let `x` and `w` be finite families of `ν`-split places and `T` a finite set of primes of `F`
containing those above `p` or below `x`, such that the `w j` lie above distinct primes of `F`
outside `T`. Let `γ j` be tame generators at the `w j` normalised over `F`. Let `ψ` be a Kummer map
off `T`: it comes from an equivariant homomorphism from `G_ν` to the Cartier dual of a twist of
`ℤ/p^ν` over `F`, unramified outside `T`, that satisfies reciprocity against the `ℤ/p^ν`-valued
cocycles of `Gal(Ω/F)` in `(kummerSetting e hx).cocycles`. Let `z` be an even class of exponent `e`
for `w` that vanishes at the Frobenius elements of `x`. Then `∑ j, ψ(φ_j) · 2 z(γ_j) = 0`, where
`φ_j` is the Frobenius element of `w j`. -/
theorem IsKummerMap.sum_eq_zero {ν e : ℕ} {I : Type} [Finite I] {x : I → FrobeniusDatum E}
    {hx : ∀ i : I, IsNuSplitPlace ν (x i)} {T : Finset (FinPlace (maximalRealSubfield E))}
    {ψ : Gal(Ω/E) → ZMod (p ^ ν)} (hψ : IsKummerMap e hx T ψ) (hT : placesAbovePOrBelowFamily p x ⊆ T)
    {J : Type} [Fintype J] {w : J → FrobeniusDatum E} (hw : ∀ j : J, IsNuSplitPlace ν (w j))
    (w_inj : Injective fun j : J ↦ primeBelowPlus (w j).place)
    (w_notMem : ∀ j : J, primeBelowPlus (w j).place ∉ T) {γ : J → Gal(Ω/E)}
    (hγ : ∀ j : J, IsTameGeneratorFor (K := maximalRealSubfield E) (p ^ ν) (w j).valuationSubring
      (toGalPlus E (γ j)))
    {O : CoeffRing p} {z : Gal(Ω/E) → Unit → QuotSpan (p ^ ν : ↑O)}
    (hz : z ∈ evenClasses O (Set.range fun j : J ↦ (w j).place) ν e)
    (h_frob : ∀ i : I, z (x i).frob = 0) :
    ∑ j : J, (ψ (w j).frob).val • 2 • z (γ j) = 0 := by
  -- The additive maps `f` to `ℤ/p^ν` separate points, so we may replace `z` by `f ∘ z`.
  refine eq_zero_of_forall_mem_Z1_of_mem_evenClasses hz fun f hf ↦ ?_
  obtain ⟨⟨-, h_unr, -⟩, h_even, h_loc⟩ := hz.imp_left mem_selmerModule_iff.1
  have h_mem : 2 • ((fun g ↦ f (z g)) ∘ ofGalPlus) ∈
      (kummerSetting e hx).cocycles (Set.range fun j ↦ primeBelowPlus (w j).place) := by
    refine two_nsmul_comp_ofGalPlus_mem_cocycles hf (by simp [h_even]) ?_
      (fun g ⟨t, ht, h_inertia⟩ ↦ ?_) (fun g hg ↦ by simp [h_loc g hg]) (by simp [h_frob])
    · rintro u hu ⟨j, rfl⟩
      exact w_notMem j (hT hu)
    · simp [h_unr g ⟨t, fun h ↦ ht (primeBelowPlus_mem_of_mem_conjClosure h), h_inertia⟩]
  -- The primes below the `w j` are split, with the arithmetic Frobenius elements `φ_j⁻¹`.
  let splitPrimes (j : J) : SplitPrime (p ^ ν) (kummerSetting e hx).subgroup :=
    { prime := primeBelowPlus (w j).place
      place := (w j).valuationSubring
      isPlaceOver := (w j).isPlaceOver.isPlaceOver_below
      frob := toGalPlus E (w j).frob⁻¹
      isFrob := by simpa [q_primeBelowPlus, isFrob_toGalPlus_iff, -map_inv] using (w j).isFrob_inv
      frob_mem := toGalPlus_mem_cyclotomicKerPlus_iff.2 (by simpa using (hw j).2)
      tameGenerator := toGalPlus E (γ j)
      isTameGeneratorFor := hγ j }
  have h_inv (j : J) : ψ (w j).frob⁻¹ = -ψ (w j).frob := hψ.hasKummerType.map_inv (hw j).2
  obtain ⟨y, (hy : (kummerSetting e hx).IsRelation T y), hyψ⟩ := hψ
  have h_term (j : J) : y (splitPrimes j).frob ((2 • (fun g ↦ f (z g)) ∘ ofGalPlus) (splitPrimes j).tameGenerator) =
      ofZMod (p ^ ν) (2 • f (z (γ j)) * ψ (w j).frob⁻¹) := by
    change y (toGalPlus E (w j).frob⁻¹) (2 • f (z (ofGalPlus (toGalPlus E (γ j))))) = _
    rw [ofGalPlus_toGalPlus, hyψ]
  have h_sum : ∑ j, 2 • f (z (γ j)) * ψ (w j).frob⁻¹ = 0 := by
    apply ofZMod_injective
    rw [map_sum, map_zero]
    exact (sum_congr rfl fun j _ ↦ (h_term j).symm).trans
      (hy.sum_eq_zero splitPrimes w_inj w_notMem _ h_mem)
  suffices h_image : ∑ j, (ψ (w j).frob).val • 2 • f (z (γ j)) = 0 by
    simpa only [map_sum, map_nsmul] using h_image
  simpa [h_inv, mul_comm] using h_sum

/-- An inertia generator over the maximal real subfield lifts by `ofGalPlus`. -/
lemma isTameGeneratorFor_ofGalPlus (m : ℕ) [NeZero m] (w : FrobeniusDatum E)
    {δ : Gal(Ω/maximalRealSubfield E)}
    (hδ : IsTameGeneratorFor (K := maximalRealSubfield E) m w.valuationSubring δ) :
    IsTameGeneratorFor (K := maximalRealSubfield E) m w.valuationSubring
      (toGalPlus E (ofGalPlus δ)) := by
  have h_place := w.isPlaceOver.isPlaceOver_below (K := maximalRealSubfield E)
  rwa [toGalPlus_ofGalPlus_of_mem (inertiaGroup_le_range_toGalPlus _ h_place hδ.1)]

/-- Let `w` consist of a prime of `E` of prime norm not above `p`, a place of `Ω` above it and a
Frobenius element, and let `γ ∈ G` be a tame generator at that place, normalised over `F`. Let `O`
be the ring of integers of a finite Galois extension of `ℚ_p` and `z` an even class for `S`: a
locally constant cocycle of `G` in `(O/p^ν)(-e)`, invariant under complex conjugation, unramified
off `p`, `S` and `S̄`, and zero on the elements of `ker cyc` in decomposition groups above `p`; its
values are vectors of length one (indexed by `Unit`) over `QuotSpan (p ^ ν) = O/p^ν`. Then the value
of `z` at an element `τ` of the inertia group at that place is a multiple of `z γ`. -/
lemma exists_apply_eq_nsmul_of_mem_evenClasses {ν e : ℕ} {w : FrobeniusDatum E}
    (hℓ : (p : 𝓞 E) ∉ w.place.asIdeal) {γ τ : Gal(Ω/E)}
    (hγ : IsTameGeneratorFor (K := maximalRealSubfield E) (p ^ ν) w.valuationSubring
      (toGalPlus E γ))
    (hτ : τ ∈ inertiaGroup Gal(Ω/E) w.valuationSubring) {O : CoeffRing p} {S : Set (FinPlace E)}
    {z : Gal(Ω/E) → Unit → QuotSpan (p ^ ν : ↑O)} (hz : z ∈ evenClasses O S ν e) :
    ∃ n : ℕ, z τ = n • z γ := by
  have h_place : IsPlaceOver w.valuationSubring (primeBelowPlus w.place) :=
    w.isPlaceOver.isPlaceOver_below
  have h_notMem : ↑(p ^ ν) ∉ (primeBelowPlus w.place).asIdeal :=
    fun h ↦ hℓ (w.place.isPrime.mem_of_pow_mem ν (by simpa using h))
  let : Module (ZMod (p ^ ν)) (Unit → QuotSpan (p ^ ν : ↑O)) :=
    AddCommGroup.zmodModule fun _ ↦ funext fun _ ↦ nsmul_quot_eq_zero rfl.dvd _
  obtain ⟨h_coc, -, -, h_locallyConstant⟩ := mem_selmerModule_iff.1 hz.1
  have h_add : ∀ g ∈ inertiaGroup Gal(Ω/maximalRealSubfield E) w.valuationSubring,
      ∀ k ∈ inertiaGroup Gal(Ω/maximalRealSubfield E) w.valuationSubring,
      z (ofGalPlus (g * k)) = z (ofGalPlus g) + z (ofGalPlus k) := by
    intro g hg k hk
    obtain ⟨a, rfl⟩ := inertiaGroup_le_range_toGalPlus _ h_place hg
    obtain ⟨b, rfl⟩ := inertiaGroup_le_range_toGalPlus _ h_place hk
    simp [← map_mul, h_coc, tateTwist, cyclotomicInv,
      cyclotomicChar_eq_one_of_mem_inertiaAbove ⟨w.place, hℓ, _, w.isPlaceOver, hg⟩]
  simpa using hγ.exists_apply_eq_nsmul h_place h_notMem (τ := toGalPlus E τ) hτ
    (fun g ↦ z (ofGalPlus g)) (h_locallyConstant.comp_continuous continuous_ofGalPlus) h_add

/-- The reciprocity law `GoodTwists.Selmer.IsKummerMap.sum_eq_zero` with one term left. Let `x` and `w` be
finite families of `ν`-split places. Let `T` contain the primes of `F` above `p` or below `x`, and
let the `w i` lie above distinct primes of `F` outside `T`. Let `ψ` be a Kummer map off `T` that
vanishes at the Frobenius elements of `w` except at `w j`. Let `O` be the ring of integers of a
finite Galois extension of `ℚ_p` and `z` an even class: a cocycle in `(O/p^ν)(-e)` that is invariant
under complex conjugation, unramified off `p`, the `w i` and their conjugates, and zero on the
elements of `ker cyc` in decomposition groups above `p`. Suppose that `z` vanishes at the Frobenius
elements of `x`. Then every `n` divisible by `2 ψ(φ_j)` in `ℤ/p^ν`, with `φ_j` the Frobenius element
at `w j`, kills the value of `z` at the chosen generator `(w j).isPlaceOver.tameGenerator` of tame
inertia at `w j`. -/
theorem IsKummerMap.nsmul_apply_tameGenerator_eq_zero {ν e : ℕ} {I : Type} [Finite I]
    {x : I → FrobeniusDatum E} {hx : ∀ i : I, IsNuSplitPlace ν (x i)}
    {T : Finset (FinPlace (maximalRealSubfield E))}
    {ψ : Gal(Ω/E) → ZMod (p ^ ν)} (hψ : IsKummerMap e hx T ψ) (hT : placesAbovePOrBelowFamily p x ⊆ T)
    {J : Type} [Finite J] {w : J → FrobeniusDatum E} (hw : ∀ i : J, IsNuSplitPlace ν (w i))
    (w_inj : Injective fun i : J ↦ primeBelowPlus (w i).place)
    (w_notMem : ∀ i : J, primeBelowPlus (w i).place ∉ T)
    {j : J} (h_zero : ∀ i : J, i ≠ j → ψ (w i).frob = 0)
    {O : CoeffRing p} {z : Gal(Ω/E) → Unit → QuotSpan (p ^ ν : ↑O)}
    (hz : z ∈ evenClasses O (Set.range fun i : J ↦ (w i).place) ν e)
    (h_frob : ∀ i : I, z (x i).frob = 0)
    {n : ℕ} (hn : 2 * ψ (w j).frob ∣ n) : n • z (w j).isPlaceOver.tameGenerator = 0 := by
  let : Fintype J := Fintype.ofFinite J
  choose δ hδ using fun i : J ↦ exists_isTameGeneratorFor Gal(Ω/maximalRealSubfield E) (p ^ ν)
    (w i).isPlaceOver.isPlaceOver_below
  let γ (i : J) := ofGalPlus (δ i)
  have hγ (i : J) := isTameGeneratorFor_ofGalPlus (p ^ ν) (w i) (hδ i)
  have h_term : (ψ (w j).frob).val • 2 • z (γ j) = 0 := by
    rw [← hψ.sum_eq_zero hT hw w_inj w_notMem hγ hz h_frob, Fintype.sum_eq_single j]
    exact fun i hi ↦ by simp [h_zero i hi]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, z (w j).isPlaceOver.tameGenerator = m • z (γ j) :=
    exists_apply_eq_nsmul_of_mem_evenClasses (hw j).1 (hγ j) (w j).isPlaceOver.tameGenerator.2 hz
  -- The values of `z` form a module over `ℤ/p^ν`, in which `n = 2 ψ(φ_j) a`.
  let : Module (ZMod (p ^ ν)) (Unit → QuotSpan (p ^ ν : ↑O)) :=
    AddCommGroup.zmodModule fun _ ↦ funext fun _ ↦ nsmul_quot_eq_zero rfl.dvd _
  obtain ⟨a, ha⟩ : ∃ a : ZMod (p ^ ν), (n : ZMod (p ^ ν)) = 2 * ψ (w j).frob * a := hn
  have h_kill : (2 * ψ (w j).frob) • z (γ j) = 0 := by
    rwa [← Nat.cast_smul_eq_nsmul (ZMod (p ^ ν)), ZMod.natCast_zmod_val,
      ← Nat.cast_smul_eq_nsmul (ZMod (p ^ ν)), smul_smul, Nat.cast_ofNat, mul_comm] at h_term
  rw [hm, smul_comm, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ ν)) n, ha, mul_comm, mul_smul, h_kill,
    smul_zero, smul_zero]

/-- The reduction `G_ν → 𝔽_p` of a map to `ℤ/p^ν`. -/
def reductionModL {ν : ℕ} (ψ : Gal(Ω/E) → ZMod (p ^ ν))
    (g : (cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (p ^ ν)).ker) : ZMod p :=
  (ψ g).cast

/-- The space spanned by the reductions `G_ν → 𝔽_p` of the Kummer maps of exponent `e` for the
family `x`, off `T`. -/
def kummerReductions {ν : ℕ} (e : ℕ) {I : Type} [Finite I] {x : I → FrobeniusDatum E}
    (hx : ∀ i : I, IsNuSplitPlace ν (x i)) (T : Finset (FinPlace (maximalRealSubfield E))) :
    Submodule (ZMod p) ((cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (p ^ ν)).ker → ZMod p) :=
  Submodule.span (ZMod p) (reductionModL '' {ψ | IsKummerMap e hx T ψ})

/-- Elements of `ℤ/p^ν` with the same image in `ℤ/p` differ by a multiple of `p`. -/
lemma natCast_dvd_sub_of_cast_eq {ν : ℕ} {a b : ZMod (p ^ ν)}
    (h : (a.cast : ZMod p) = b.cast) : (p : ZMod (p ^ ν)) ∣ a - b := by
  rw [← ZMod.natCast_val, ← ZMod.natCast_val, ZMod.natCast_eq_natCast_iff] at h
  simpa using map_dvd (Int.castRingHom (ZMod (p ^ ν))) h.symm.dvd

/-- The residue `b` defines the character `a ↦ ab / m` of `ℤ/m`. -/
def cyclicCharacter (m : ℕ) :
    ZMod m →ₗ[ZMod m] CharacterModule (ZMod m) :=
  LinearMap.toSpanSingleton (ZMod m) _ (ofZMod m)

lemma cyclicCharacter_apply (m : ℕ) (b a : ZMod m) :
    cyclicCharacter m b a = ofZMod m (a * b) := by
  rw [mul_comm a b]
  rfl

/-- Every character of `ℤ/m` has a unique coefficient, determined by its value at `1`. -/
noncomputable def cyclicCharacterEquiv (m : ℕ) [NeZero m] :
    ZMod m ≃ₗ[ZMod m] CharacterModule (ZMod m) :=
  LinearEquiv.ofBijective (cyclicCharacter m) ⟨fun a b hab ↦ by
    have h_eq := congrArg (fun c : CharacterModule (ZMod m) ↦ c 1) hab
    rw [cyclicCharacter_apply, cyclicCharacter_apply, one_mul, one_mul] at h_eq
    exact ofZMod_injective h_eq,
    fun χ ↦ by
      have h_tors : m • χ 1 = 0 := by simp [← map_nsmul, CharP.cast_eq_zero]
      obtain ⟨b, hb⟩ := exists_ofZMod h_tors
      refine ⟨b, CharacterModule.ext _ fun a ↦ ?_⟩
      obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective a
      rw [cyclicCharacter_apply, ← nsmul_eq_mul, map_nsmul, hb, ← nsmul_one, map_nsmul]
      rfl⟩

/-- The Kummer coefficient is the inverse image of the character `y (toGalPlus E g)`
under the identification of characters of `ℤ/p^ν` with their coefficients. -/
noncomputable def relationKummerMap {ν : ℕ} (e : ℕ) {I : Type} [Finite I]
    {x : I → FrobeniusDatum E} (hx : ∀ i : I, IsNuSplitPlace ν (x i))
    (T : Finset (FinPlace (maximalRealSubfield E))) (y : (kummerSetting e hx).relations T)
    (g : Gal(Ω/E)) : ZMod (p ^ ν) :=
  (cyclicCharacterEquiv (p ^ ν)).symm (y.val (toGalPlus E g))

/-- The reciprocity relation reads as `y (toGalPlus E g) a = ofZMod (p ^ ν) (a * ψ g)`. -/
lemma relationKummerMap_spec {ν : ℕ} (e : ℕ) {I : Type} [Finite I]
    {x : I → FrobeniusDatum E} (hx : ∀ i : I, IsNuSplitPlace ν (x i))
    (T : Finset (FinPlace (maximalRealSubfield E))) (y : (kummerSetting e hx).relations T)
    (g : Gal(Ω/E)) (a : ZMod (p ^ ν)) :
    y.val (toGalPlus E g) a = ofZMod (p ^ ν) (a * relationKummerMap e hx T y g) := by
  have h_eq : cyclicCharacter (p ^ ν) (relationKummerMap e hx T y g) = y.val (toGalPlus E g) :=
    (cyclicCharacterEquiv (p ^ ν)).apply_symm_apply (y.val (toGalPlus E g))
  rw [← cyclicCharacter_apply, h_eq]

/-- The Kummer maps are the image of the scalar coefficient map on relations. -/
lemma isKummerMap_iff_mem_range_relationKummerMap {ν : ℕ} (e : ℕ) {I : Type} [Finite I]
    {x : I → FrobeniusDatum E} (hx : ∀ i : I, IsNuSplitPlace ν (x i))
    (T : Finset (FinPlace (maximalRealSubfield E))) (ψ : Gal(Ω/E) → ZMod (p ^ ν)) :
    IsKummerMap e hx T ψ ↔ ψ ∈ Set.range (relationKummerMap e hx T) := by
  constructor
  · rintro ⟨y, hy, hψ⟩
    refine ⟨⟨y, hy⟩, funext fun g ↦ ofZMod_injective ?_⟩
    rw [← one_mul (relationKummerMap e hx T ⟨y, hy⟩ g), ← one_mul (ψ g)]
    exact (relationKummerMap_spec e hx T ⟨y, hy⟩ g 1).symm.trans (hψ g 1)
  · rintro ⟨y, rfl⟩
    exact ⟨y.val, y.property, relationKummerMap_spec e hx T y⟩

/-- Let `p` be a prime, `E` a CM field that contains a primitive `5040`-th root of unity, `G_ν` the
subgroup of `Gal(Ω/E)` that fixes the `p ^ ν`-th roots of unity, `x` a finite family of `ν`-split
places and `T` a finite set of primes of the maximal real subfield `F`. The Kummer maps
`ψ : Gal(Ω/E) → ℤ/p^ν` of exponent `e` off `T` come from the equivariant homomorphisms from `G_ν` to
the Cartier dual of a twist of `ℤ/p^ν` over `F` that are unramified outside `T` and satisfy a
reciprocity law. Then `kummerReductions e hx T`, the span over `𝔽_p` of the functions
`ψ mod p : G_ν → 𝔽_p`, is finite. -/
lemma finite_kummerReductions {ν : ℕ} (e : ℕ) {I : Type} [Finite I]
    {x : I → FrobeniusDatum E} (hx : ∀ i : I, IsNuSplitPlace ν (x i))
    (T : Finset (FinPlace (maximalRealSubfield E))) : Finite (kummerReductions e hx T) := by
  have h_fin : {ψ | IsKummerMap e hx T ψ}.Finite :=
    (Set.finite_range (relationKummerMap e hx T)).subset
      (fun _ hψ ↦ (isKummerMap_iff_mem_range_relationKummerMap e hx T _).1 hψ)
  have : Module.Finite (ZMod p) (kummerReductions e hx T) := .span_of_finite _ (h_fin.image _)
  exact Module.finite_of_finite (ZMod p)

/-- In the quotient by `p` times the character module, read the character coefficient modulo `p`. -/
noncomputable def reducedCyclicCharacter {ν : ℕ} (hν : 0 < ν) :
    QuotSMulTop (p : ZMod (p ^ ν)) (CharacterModule (ZMod (p ^ ν))) →+ ZMod p :=
  let red := (ZMod.castHom (dvd_pow_self p hν.ne') (ZMod p)).toAddMonoidHom.comp
    (cyclicCharacterEquiv (p ^ ν)).symm.toLinearMap.toAddMonoidHom
  QuotientAddGroup.lift _ red (by
    intro χ hχ
    obtain ⟨c, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hχ
    apply AddMonoidHom.mem_ker.2
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p)]
    rw [CharP.cast_eq_zero (ZMod p) p, zero_smul])

/-- Let `G_ν` be the subgroup of `G = Gal(Ω/E)` that fixes the `p ^ ν`-th roots of unity, `x` a
finite family of `ν`-split places and `T` a finite set of primes of the maximal real subfield `F`.
Let `M*` be the group of characters `ℤ/p^ν → ℚ/ℤ`. A relation off `T` is an equivariant homomorphism
`y : G_ν → M*`, extended by zero to `Gal(Ω/F)`, unramified outside `T` and subject to a reciprocity
law; its Kummer map `ψ : G → ℤ/p^ν` is given by `y g a = a ψ(g) / p ^ ν`. There are no more
reductions `Gal(Ω/F) → M* / p M*` of relations than elements in the `𝔽_p`-span of the reductions
`G_ν → 𝔽_p` of Kummer maps, because the reduction of `y` is determined by that of `ψ`. -/
lemma card_reductions_le {ν : ℕ} (e : ℕ) {I : Type} [Finite I]
    {x : I → FrobeniusDatum E} (hx : ∀ i : I, IsNuSplitPlace ν (x i))
    (T : Finset (FinPlace (maximalRealSubfield E))) :
    Nat.card ((kummerSetting e hx).reductions p T) ≤ Nat.card (kummerReductions e hx T) := by
  have : Finite (kummerReductions e hx T) := finite_kummerReductions e hx T
  let ψ := relationKummerMap e hx T
  have hψ := relationKummerMap_spec e hx T
  obtain rfl | hν := Nat.eq_zero_or_pos ν
  · have : Subsingleton (ZMod (p ^ 0)) := inferInstanceAs (Subsingleton (ZMod 1))
    have : Subsingleton (CharacterModule (ZMod (p ^ 0))) :=
      (cyclicCharacterEquiv (p ^ 0)).symm.injective.subsingleton
    have h_one : Nat.card ((kummerSetting e hx).reductions p T) = 1 :=
      Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩
    rw [h_one]
    exact Nat.card_pos
  let φ (f : (kummerSetting e hx).reductions p T)
      (g : (cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (p ^ ν)).ker) : ZMod p :=
    reducedCyclicCharacter (p := p) hν (f.val (toGalPlus E g))
  -- Membership in the image supplies a representative only for proofs about the descended map.
  have h_lift (f : (kummerSetting e hx).reductions p T) :
      ∃ y : (kummerSetting e hx).relations T, ∀ σ, Submodule.Quotient.mk (y.1 σ) = f.1 σ := by
    obtain ⟨y, hy, h_red⟩ := Submodule.mem_map.1 f.2
    exact ⟨⟨y, hy⟩, congr_fun h_red⟩
  have h_apply (f : (kummerSetting e hx).reductions p T) (y : (kummerSetting e hx).relations T)
      (hy : ∀ σ, Submodule.Quotient.mk (y.1 σ) = f.1 σ) :
      φ f = reductionModL (ψ y) := by
    funext g
    exact congrArg (reducedCyclicCharacter (p := p) hν) (hy (toGalPlus E g)).symm
  let reduction (f : (kummerSetting e hx).reductions p T) : kummerReductions e hx T := ⟨φ f, by
    obtain ⟨y, hy⟩ := h_lift f
    rw [h_apply f y hy]
    exact Submodule.subset_span (Set.mem_image_of_mem _
      ⟨y.val, y.property, hψ y⟩)⟩
  refine Nat.card_le_card_of_injective reduction fun f f' h ↦ Subtype.ext (funext fun σ ↦ ?_)
  obtain ⟨y, hy⟩ := h_lift f
  obtain ⟨y', hy'⟩ := h_lift f'
  have h_reductions : reductionModL (ψ y) = reductionModL (ψ y') :=
    (h_apply f y hy).symm.trans
      ((congrArg Subtype.val h).trans (h_apply f' y' hy'))
  rw [← hy σ, ← hy' σ, Submodule.Quotient.eq]
  by_cases hσ : σ ∈ (kummerSetting e hx).subgroup
  · -- On `G_ν` the two Kummer maps differ by `p t`.
    obtain ⟨g, rfl⟩ := hσ.1
    have h_cast : ((ψ y g).cast : ZMod p) = (ψ y' g).cast :=
      congr_fun h_reductions ⟨g, toGalPlus_mem_cyclotomicKerPlus_iff.1 hσ⟩
    obtain ⟨t, ht⟩ := natCast_dvd_sub_of_cast_eq h_cast
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).2
      ⟨(ofZMod (p ^ ν)).comp (.mulRight t), Submodule.mem_top, CharacterModule.ext _ fun a ↦ ?_⟩
    have h_diff : relationKummerMap e hx T y g - relationKummerMap e hx T y' g = p * t := ht
    have h_eval : ofZMod (p ^ ν) (p * a * t) =
        y.1 (toGalPlus E g) a - y'.1 (toGalPlus E g) a := by
      rw [hψ y, hψ y', mul_comm (p : ZMod (p ^ ν)) a, mul_assoc, ← h_diff, mul_sub, map_sub]
      rfl
    exact h_eval
  · simp [y.2.eq_zero_of_notMem σ hσ, y'.2.eq_zero_of_notMem σ hσ]

/-- Let `p` be a prime, `ν > 0`, `E` a CM field in the algebraic closure `Ω` of `ℚ` that contains a
primitive `5040`-th root of unity, `F` its maximal real subfield and `G_ν` the subgroup of
`G = Gal(Ω/E)` that fixes the `p ^ ν`-th roots of unity. Let the `x i` be finitely many `ν`-split
places above distinct primes of `F`, and let `E` have at least four infinite places. A Kummer map
`ψ : G → ℤ/p^ν` of exponent `e` off `T` comes from an equivariant homomorphism from `G_ν` to the
Cartier dual of a twist of `ℤ/p^ν` over `F`, unramified outside `T` and subject to a reciprocity
law; conjugation by `g ∈ G` multiplies it by `cyc(g) ^ (e + 1)`. Then there is a finite set `T` of
primes of `F`, containing those above `p` or below the `x i`, such that the functions
`ψ mod p : G_ν → 𝔽_p` span a space of dimension greater than the number of the `x i`. -/
theorem exists_card_lt_finrank_kummerReductions {ν : ℕ} (hν : 0 < ν) (e : ℕ)
    (h_places : 4 ≤ card (InfinitePlace E)) {I : Type} [Fintype I] {x : I → FrobeniusDatum E}
    (hx : ∀ i : I, IsNuSplitPlace ν (x i))
    (x_inj : Injective fun i : I ↦ primeBelowPlus (x i).place) :
    ∃ T : Finset (FinPlace (maximalRealSubfield E)), placesAbovePOrBelowFamily p x ⊆ T ∧
      card I < Module.finrank (ZMod p) (kummerReductions e hx T) := by
  classical
  let D := kummerSetting e hx
  have hℓ_dvd : p ∣ p ^ ν := dvd_pow_self p hν.ne'
  -- The kernel of `cyc⁺` lies in `G_ν ∪ G_ν c`.
  have h_ker (g : Gal(Ω/maximalRealSubfield E)) (hg : cyclotomicPlus p E g = 1) :
      g ∈ D.subgroup ∨ g * conjPlus E ∈ D.subgroup := by
    have h_mem : toGalPlus E (ofGalPlus g) ∈ D.subgroup :=
      toGalPlus_mem_cyclotomicKerPlus_iff.2
        ((cyclotomicPlusMod_apply ν g).symm.trans (cyclotomicPlusMod_eq_one ν hg))
    rw [toGalPlus_ofGalPlus] at h_mem
    split at h_mem <;> simp [h_mem]
  have h_torsion : Nat.card {a : tateTwistPlus p E ν e // p • a = 0} = p :=
    (IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod (p ^ ν)) p).trans
      (by simp [Nat.gcd_eq_right hℓ_dvd])
  obtain ⟨T, hT, h_count⟩ : ∃ T : Finset (FinPlace (maximalRealSubfield E)),
      placesAbovePOrBelowFamily p x ⊆ T ∧
        p ^ (#{u ∈ D.localPrimes | ↑p ∉ u.1} + 1) ≤ Nat.card (D.reductions p T) :=
    -- The last argument is the definition of the local conditions above `p` in `kummerSetting`.
    D.exists_pow_le_card_reductions hℓ_dvd (by rwa [card_infinitePlace_eq_card_infinitePlace E])
      continuous_cyclotomicPlus (fun g ↦ four_dvd_cyclotomicChar_sub_one _) h_ker h_torsion fun _ ↦
        rfl
  refine ⟨T, hT, ?_⟩
  have h_primes : card I ≤ #{u ∈ D.localPrimes | ↑p ∉ u.1} :=
    card_le_card_of_injOn (fun i ↦ primeBelowPlus (x i).place)
      (by simp [D, kummerSetting, mem_placesAbovePOrBelowFamily, (hx _).1]) x_inj.injOn
  have h_pow : p ^ (card I + 1) ≤ p ^ Module.finrank (ZMod p) (kummerReductions e hx T) := calc
    _ ≤ p ^ (#{u ∈ D.localPrimes | ↑p ∉ u.1} + 1) := Nat.pow_le_pow_right NeZero.one_le (by gcongr)
    _ ≤ Nat.card (D.reductions p T) := h_count
    _ ≤ Nat.card (kummerReductions e hx T) := card_reductions_le e hx T
    _ = _ := have := finite_kummerReductions e hx T
      by simp [Module.natCard_eq_pow_finrank (K := ZMod p)]
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1 h_pow

end Selmer
end GoodTwists

end
