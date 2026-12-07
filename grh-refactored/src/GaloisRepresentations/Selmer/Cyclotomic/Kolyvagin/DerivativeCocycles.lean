module

public import GaloisRepresentations.Selmer.ClassField.GreenbergWiles.SelmerLevels
public import GaloisRepresentations.Selmer.Cyclotomic.Stickelberger
public import GaloisRepresentations.Selmer.Cyclotomic.Kolyvagin.PrincipalUnitCongruences
public import GaloisRepresentations.Selmer.Cyclotomic.Kolyvagin.DerivativeSums

/-!
# Kolyvagin's derivative cocycles from Gauss sums, for one set of primes

The main result, `Selmer.OddPart.exists_isKolyvaginSystem`, constructs Kolyvagin's cocycles `κ S` with
values in `O/lⁿ` from the Jacobi-type quotients `J` of `Selmer.OddPart.exists_isJacobiFamily`. One
takes `lⁿ`-th roots `y` of `J`, forms the roots of unity `γ y / (g γ g⁻¹) y`, applies the derivative
operators at the primes of `S` and sums against `aᵉ ψ(a)`. The local properties are read modulo a
place, where roots of unity of order prime to it stay distinct.

* `Selmer.OddPart.IsKolyvaginSystem`: the properties of the cocycles `κ S`.
* `Selmer.OddPart.exists_isKolyvaginSystem`: a Kolyvagin system exists.
* `Selmer.OddPart.derivativeSum`: the derivative operators followed by the character sum.

Conventions: `Ω = ℚ̄` is an algebraic closure of `ℚ`, and its places are valuation subrings
(`ClosurePlace`); `DiscreteUnits Ω` is `Ω^×` written additively, so `n • u` is `uⁿ`, and
`galUnitsRep g` is the action of `g` on it; `NumberFields.QZ.ofZMod M a` is `a/M` in `ℚ/ℤ`;
`QuotSpan (l ^ n : O)` is `O/lⁿ`; `floorDiff c x` is `⌊c ⟨x⟩⌋ - ⌊c ⟨-x⟩⌋`, where `⟨x⟩` is the
representative of `x` in `[0, 1)`.

Notions from other files:
* `Selmer.OddPart.principalUnits B`: the units of `Ω` congruent to `1` modulo the maximal ideal of `B`,
  as an additive subgroup of `DiscreteUnits Ω`.
* `NumberFields.IsFrob B q σ`: `σ` stabilises `B`, and `σ x ≡ x ^ q` modulo the maximal ideal of `B` for
  every `x` in `B`; for `q = 1` this says that `σ` lies in the inertia group of `B`.
* `NumberFields.rootPowHom Ω m`: the map `ℤ/m → Ω^×`, `t ↦ ζᵗ`, for a fixed primitive `m`-th root of unity
  `ζ`; it is injective, and its image is the set of `m`-th roots of unity.
* `Selmer.cyclotomicPowDirichlet l e ψ`: the character `cycᵉ ψ` of `Gal(ℚ̄/ℚ)` with values in `Oˣ`,
  where `cyc` is the `l`-adic cyclotomic character.

## Relation to the literature

Known result: Kolyvagin's derivative classes of the Euler system of Gauss sums. Here the classes
carry a Tate twist and a Dirichlet character and are cocycles over the rationals that vanish at one
fixed element. Their ramification, the relation between Frobenius and inertia, and the link between
the bottom class and the Stickelberger element are also covered. Source: K. Rubin, Kolyvagin's
system of Gauss sums, Arithmetic Algebraic Geometry (Texel 1989), Progr. Math. 89, 1991, 309-324;
with a Tate twist: G. Banaszak, W. Gajda, Euler systems for higher K-theory of number fields, J.
Number Theory 58 (1996).
-/

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields Selmer ThetaFunction UnitaryGroups

namespace NumberFields.IsFrob
end NumberFields.IsFrob

@[expose] public section

namespace Selmer.OddPart
open NumberFields.OddPart

open QZ Finset MulAut Function ZMod NeZero DiscreteUnits Cohomology Representation Multiplicative
  Selmer

section Cocycles

variable {O : Type} [CommRing O] {B : ClosurePlace} {M N l n e : ℕ} [NeZero N] [Fact l.Prime]
  [Algebra ℤ_[l] O] {ψ : DirichletCharacter O N} [Algebra (ZMod (l ^ n)) (QuotSpan (l ^ n : O))]
  {L : ∀ q : Nat.Primes, (ZMod q)ˣ →* Multiplicative (ZMod (l ^ n))}
  {p : Nat.Primes} {c : ℕ} {γ : Gal(Ω/ℚ)} {y : QZ → DiscreteUnits Ω} [NeZero M]

/-- A Kolyvagin system for the character `χ`, the element `γ`, the prime `p` and the set of primes
`P`: cocycles `κ S`, one for each `S ⊆ P`, that are unramified over `ℚ(ζ_N)` away from `l`, `p` and
`S`, vanish at `γ`, and are linked by the relation between Frobenius and inertia at the primes of
`P`. -/
structure IsKolyvaginSystem {V : Type} [AddCommGroup V] [Module O V] (χ : Gal(Ω/ℚ) →* Oˣ)
    (γ : Gal(Ω/ℚ)) (N l : ℕ) [NeZero N] (p : Nat.Primes) (P : Finset Nat.Primes)
    (κ : Finset Nat.Primes → Gal(Ω/ℚ) → V) : Prop where
  /-- `κ S` is a locally constant `χ`-cocycle that vanishes on inertia over `ℚ(ζ_N)` at the places
  above neither `l`, `p` nor a prime of `S`. -/
  mem_vanishingCocycles : ∀ S ⊆ P, κ S ∈ vanishingCocycles χ V (inertiaOff N l (insert p S))
  /-- `κ S` vanishes at `γ`. -/
  apply_eq_zero : ∀ S ⊆ P, κ S γ = 0
  /-- For `q ∈ P ∖ S` and a Frobenius `φ` at a place `A` above `q`, `κ S φ` is a value of
  `κ (S ∪ {q})` on inertia at `A`. -/
  exists_mem_inertiaGroup_eq : ∀ S ⊆ P, ∀ q ∈ P, q ∉ S →
    ∀ (A : ClosurePlace) (φ : Gal(Ω/ℚ)), IsFrob A q φ → A.valuation (q : Ω) < 1 →
    ∃ τ ∈ inertiaGroup Gal(Ω/ℚ) A, κ (insert q S) τ = κ S φ

/-!
## The cocycles at one level

In this section `y : ℚ/ℤ → Ω^×` is a family whose `lⁿ`-th powers `lⁿ • y` form a Jacobi family
(`Selmer.OddPart.IsJacobiFamily`) at a level `M` (for `x` killed by `M`: `σ J(x) = J(a x)` if `σ` acts
on `μ_M` by `a`; `J x` is a unit at places prime to `p` and has order `floorDiff c x` at `B`), and
`commutatorLog (l ^ n) γ (y x) g` is the exponent `t` with `γ y(x) / (g γ g⁻¹) y(x) = ζᵗ`, for the
fixed primitive `lⁿ`-th root of unity `ζ`.
-/

omit [Fact l.Prime] in
/-- Let `lⁿ • y` be a Jacobi family at level `M`. If `σ` raises the `M`-th roots of unity to the
power `a`, then `σ (y x) / y (a x)` is an `lⁿ`-th root of unity, for every `x` killed by `M`. -/
private lemma nsmul_galUnitsRep_sub_eq_zero_of_isJacobiFamily
    (hJ : IsJacobiFamily p B c M (l ^ n • y)) {x : QZ} (hx : M • x = 0) (σ : Gal(Ω/ℚ)) (a : ℕ)
    (ha : (cyclotomicCharMod Ω M σ).val = a) :
    l ^ n • (galUnitsRep σ (y x) - y (a • x)) = 0 := by
  rw [smul_sub, ← map_nsmul, sub_eq_zero]
  exact hJ.galUnitsRep_apply hx σ a ha

/-- Let `lⁿ • y` be a Jacobi family at level `M` and let `x` be killed by `M`. Then `commutatorLog`
names the root of unity `γ y(x) / (g γ g⁻¹) y(x)`: its image under `rootPowHom Ω (l ^ n)` is this
quotient. -/
private lemma rootPowHom_commutatorLog_of_isJacobiFamily
    (hJ : IsJacobiFamily p B c M (l ^ n • y)) {x : QZ} (hx : M • x = 0) (g : Gal(Ω/ℚ)) :
    (rootPowHom Ω (l ^ n)).val (commutatorLog (l ^ n) γ (y x) g) =
      galUnitsRep γ (y x) - galUnitsRep (g * γ * g⁻¹) (y x) := by
  -- The commutator `γ⁻¹ g γ g⁻¹` fixes the `M`-th roots of unity.
  have h_comm : (cyclotomicCharMod Ω M (γ⁻¹ * conj g γ)).val = (1 : ℕ) := by simp [mul_comm]
  have h_fixed : l ^ n • (galUnitsRep (γ⁻¹ * conj g γ) (y x) - y x) = 0 := by
    simpa using nsmul_galUnitsRep_sub_eq_zero_of_isJacobiFamily hJ hx (γ⁻¹ * conj g γ) 1 h_comm
  exact rootPowHom_commutatorLog h_fixed

/-- The distribution relation for the exponents. Let `lⁿ • y` be a Jacobi family at level `M` and
let `r ∣ M` be a prime with `r ≡ 1 mod c`. Then, for every `x` killed by `M`, the exponents
`commutatorLog (l ^ n) γ (y ·) g` at the translates `x + b / r` sum to the exponent at `r x`. -/
private lemma sum_commutatorLog_add_ofZMod_eq_of_isJacobiFamily
    (hJ : IsJacobiFamily p B c M (l ^ n • y)) {r : Nat.Primes} (hrM : (r : ℕ) ∣ M)
    (hr_one : (r : ℕ) ≡ 1 [MOD c]) (g : Gal(Ω/ℚ)) {x : QZ} (hx : M • x = 0) :
    ∑ b : ZMod r, commutatorLog (l ^ n) γ (y (x + ofZMod r b)) g =
      commutatorLog (l ^ n) γ (y ((r : ℕ) • x)) g := by
  -- The quotient `D = ∏_b y(x + b/r) / y(r x)` has finite order, so `γ` and `g γ g⁻¹` act alike on
  -- it; under `rootPowHom` the two sides differ by `γ D / (g γ g⁻¹) D`.
  have μ_inj : Injective (rootPowHom Ω (l ^ n)).val := (rootPowHom Ω (l ^ n)).property.left
  let D : DiscreteUnits Ω := ∑ b : ZMod r, y (x + ofZMod r b) - y ((r : ℕ) • x)
  have h_order : IsOfFinAddOrder (l ^ n • D) := by
    simpa [D, smul_sub, smul_sum] using
      hJ.isOfFinAddOrder_sum_sub hx r hrM hr_one.coprime_of_modEq_one.symm
  obtain ⟨k, k_pos, hk⟩ := (h_order.of_nsmul (NeZero.ne _)).exists_nsmul_eq_zero
  have hk_neZero : NeZero k := .of_pos k_pos
  have h_conj : galUnitsRep γ D = galUnitsRep (g * γ * g⁻¹) D :=
    galUnitsRep_conj_of_nsmul_eq_zero γ g hk
  have h_level (b : ZMod r) : M • (x + ofZMod r b) = 0 := by
    simp [← map_nsmul, (natCast_eq_zero_iff M r).mpr hrM, hx]
  have h_level_r : M • ((r : ℕ) • x) = 0 := by simp [smul_comm M, hx]
  apply μ_inj
  simp only [map_sum, rootPowHom_commutatorLog_of_isJacobiFamily hJ (h_level _),
    rootPowHom_commutatorLog_of_isJacobiFamily hJ h_level_r]
  simpa only [D, map_sub, map_sum, sum_sub_distrib, sub_sub_sub_comm, sub_eq_sub_iff_sub_eq_sub]
    using h_conj

/-- Let `lⁿ • y` be a Jacobi family at level `M`, with `N lⁿ ∣ M`, and let every prime of `I` divide
`M` and be `≡ 1 mod c N lⁿ`. For `S ⊆ I`, the derivative sum `derivativeSum e ψ L S d` of the
exponents `x ↦ commutatorLog (l ^ n) γ (y x) g` does not depend on the shifts `d` (the sum at
`q ∈ S` carries the weights `L q u - d q`). -/
private lemma derivativeSum_commutatorLog_eq_of_isJacobiFamily
    (hJ : IsJacobiFamily p B c M (l ^ n • y)) (hM : N * l ^ n ∣ M) {I : Finset Nat.Primes}
    (hI_dvd : ∀ q ∈ I, (q : ℕ) ∣ M) (hI_one : ∀ q ∈ I, (q : ℕ) ≡ 1 [MOD c * (N * l ^ n)])
    (g : Gal(Ω/ℚ)) {S : Finset Nat.Primes} (hS : S ⊆ I) (d f : Nat.Primes → ZMod (l ^ n)) :
    derivativeSum e ψ L S d (fun x : QZ ↦ commutatorLog (l ^ n) γ (y x) g) =
      derivativeSum e ψ L S f (fun x : QZ ↦ commutatorLog (l ^ n) γ (y x) g) := by
  -- By the distribution relation at `r ∈ I`, summing over the translates by `b / r` only changes
  -- the shifts (`derivativeSum_eq_of_prime`); `shift_indep_of_distribution` does the rest.
  refine shift_indep_of_distribution (Λ := derivativeSum e ψ L) (L := fun q u ↦ (L q u).toAdd)
    (I := I) (fun hqT _ _ ↦ derivativeSum_insert hqT) ?_ ?_ hS
  · intro T d' f' hT h_shift G G' hG
    exact derivativeSum_congr hM (fun q hq ↦ hI_dvd q (hT hq)) h_shift fun {x} _ ↦ hG x
  · intro r hr T hTI hrT d'
    exact ⟨_, derivativeSum_eq_of_prime hM (fun q hq ↦ hI_dvd q (hTI hq)) (hI_one r hr).of_mul_left
      hrT (sum_commutatorLog_add_ofZMod_eq_of_isJacobiFamily hJ (hI_dvd r hr)
        (hI_one r hr).of_mul_right g)⟩

/-- Let `lⁿ • y` be a Jacobi family at level `M` with `lⁿ ∣ M`, and let `g` lie in the inertia group
(`IsFrob A 1 g`) of a place `A` prime to `l`, fix the `M`-th roots of unity and have `g r / r = ζᵇ`.
If `y x ^ lⁿ` is a unit at `A` times `r ^ (lⁿ floorDiff c x)` for every `x` killed by `M`, then
`commutatorLog (l ^ n) γ (y x) g = (a floorDiff c x - floorDiff c (a x)) b` for such `x`, where `γ`
raises the `M`-th roots of unity to the power `a`. -/
private lemma nsmul_floorDiff_mul_sub_commutatorLog_eq_of_isFrob
    (hJ : IsJacobiFamily p B c M (l ^ n • y)) (hM : l ^ n ∣ M) {a : ℕ}
    (ha : (cyclotomicCharMod Ω M γ).val = a) {g : Gal(Ω/ℚ)} {A : ClosurePlace}
    (hg_cyc : cyclotomicCharMod Ω M g = 1) (hg_inertia : IsFrob A 1 g)
    (hl : A.valuation (l ^ n : ℕ) = 1) {b : ZMod (l ^ n)} {r : DiscreteUnits Ω}
    (hr : galUnitsRep g r - r = (rootPowHom Ω (l ^ n)).val b)
    (h_unit : ∀ {x : QZ}, M • x = 0 → A.valuation (l ^ n • (y x - floorDiff c x • r)).toMul.val = 1)
    {x : QZ} (hx : M • x = 0) :
    a • (floorDiff c x * b) - commutatorLog (l ^ n) γ (y x) g = floorDiff c (a • x) * b := by
  have h_gy : l ^ n • (galUnitsRep g (y x) - y x) = 0 := by
    simpa using nsmul_galUnitsRep_sub_eq_zero_of_isJacobiFamily hJ hx g 1 (by simp [hg_cyc])
  have h_γy : l ^ n • (galUnitsRep γ (y x) - y (a • x)) = 0 :=
    nsmul_galUnitsRep_sub_eq_zero_of_isJacobiFamily hJ hx γ a ha
  have hax : M • a • x = 0 := by simp [smul_comm M, hx]
  exact exponent_eq_of_inertia hg_inertia hl (cyclotomicCharMod_eq_of_dvd hM ha) hr h_gy h_γy
    (h_unit hx) (h_unit hax) (rootPowHom_commutatorLog_of_isJacobiFamily hJ hx g)

/-- The relation for the character sum. Let `B` lie above `p ≡ 1 mod N lⁿ`, and let `lⁿ • y` be a
Jacobi family at level `N lⁿ` for `p`, `B` and `c`. If the derivative sum over no primes of the
exponents `x ↦ commutatorLog (l ^ n) γ (y x) τ` vanishes for every `τ` in the inertia group of `B`,
then `(Υ γ - 1) ∑ floorDiff c (a / N lⁿ) aᵉ ψ(a) = 0` in `O/lⁿ`, where `Υ = cyc^(e+1) ψ` and `a`
runs over the units mod `N lⁿ`. -/
private lemma cyclotomicPowDirichlet_sub_one_smul_sum_eq_zero_of_isJacobiFamily
    (hJ : IsJacobiFamily p B c (N * l ^ n) (l ^ n • y)) (hpB : B.valuation p < 1)
    (hp_one : (p : ℕ) ≡ 1 [MOD N * l ^ n])
    (h_vanish : ∀ τ ∈ inertiaGroup Gal(Ω/ℚ) B,
      derivativeSum e ψ L ∅ 0 (fun x : QZ ↦ commutatorLog (l ^ n) γ (y x) τ) = 0) :
    (cyclotomicPowDirichlet l (e + 1) ψ γ - 1 : O) •
        ((∑ a : (ZMod (N * l ^ n))ˣ, floorDiff c (ofZMod (N * l ^ n) a) *
            ((a : ZMod (N * l ^ n)).val ^ e * ψ (a : ZMod (N * l ^ n)).val) : O) :
          QuotSpan (l ^ n : O)) =
      (0 : QuotSpan (l ^ n : O)) := by
  -- Take `τ` in the inertia group at `B` moving an `lⁿ`-th root `r` of a uniformiser by `ζ`. As
  -- `y x ^ lⁿ` is a unit times `r ^ (lⁿ floorDiff c x)`, the exponent of `y x` at `τ` is
  -- `a floorDiff c x - floorDiff c (a x)`, where `a` is the cyclotomic character of `γ`.
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (cyclotomicCharMod Ω (N * l ^ n) γ).val = a := ⟨_, zmod_eq_natCast_val⟩
  obtain ⟨v, hv, -⟩ := exists_isPlaceOver_prime hpB
  obtain ⟨τ, hτ, π, r, unif, hr, τ_r⟩ := exists_isTameGeneratorFor Gal(Ω/ℚ) (l ^ n) hv
  have h_unit {x : QZ} (hx : (N * l ^ n) • x = 0) :
      B.valuation (l ^ n • (y x - floorDiff c x • r)).toMul.val = 1 := by
    have h_ord : l ^ n • ordRat ℚ B (y x) = floorDiff c x := by simpa using hJ.ordRat_eq hx
    apply hv.ordRat_eq_zero_iff.mp
    simp [smul_sub, smul_comm, h_ord, hv.ordRat_ofBase, hv.isUniformiser_iff.mp unif, hr]
  have hτ_cyc : τ ∈ cycloGalGroup (N * l ^ n) := decompGroup_le_cycloGalGroup hpB hp_one hτ.left
  have hl : B.valuation (l ^ n : ℕ) = 1 :=
    (hp_one.of_dvd (dvd_mul_left _ _)).coprime_of_modEq_one.valuation_eq_one hpB
  have hτ_r : galUnitsRep τ r - r = (rootPowHom Ω (l ^ n)).val 1 := by simpa using τ_r
  have h_exponent {x : QZ} (hx : (N * l ^ n) • x = 0) :
      a • (floorDiff c x : ZMod (l ^ n)) - commutatorLog (l ^ n) γ (y x) τ =
        floorDiff c (a • x) := by
    simpa only [mul_one] using nsmul_floorDiff_mul_sub_commutatorLog_eq_of_isFrob hJ
      (dvd_mul_left _ _) ha hτ_cyc hτ hl hτ_r h_unit hx
  exact sub_one_smul_sum_eq_zero dvd_rfl ha h_exponent (h_vanish τ hτ)

/-- The cocycle rule. Let `lⁿ • y` be a Jacobi family at level `M`, with `N lⁿ ∣ M`, and let every
prime of `I` divide `M` and be `≡ 1 mod c N lⁿ`. Write `Λ h` for `derivativeSum e ψ L I 0` of the
exponents `x ↦ commutatorLog (l ^ n) γ (y x) h`. Then `Λ (g g') = Λ g + Υ(g) Λ g'` for
`Υ = cyc^(e+1) ψ`. -/
private lemma derivativeSum_commutatorLog_mul_eq_of_isJacobiFamily
    (hJ : IsJacobiFamily p B c M (l ^ n • y)) (hM : N * l ^ n ∣ M) {I : Finset Nat.Primes}
    (hI_dvd : ∀ q ∈ I, (q : ℕ) ∣ M) (hI_one : ∀ q ∈ I, (q : ℕ) ≡ 1 [MOD c * (N * l ^ n)])
    (g g' : Gal(Ω/ℚ)) :
    derivativeSum e ψ L I 0 (fun x : QZ ↦ commutatorLog (l ^ n) γ (y x) (g * g')) =
      derivativeSum e ψ L I 0 (fun x : QZ ↦ commutatorLog (l ^ n) γ (y x) g) +
        (cyclotomicPowDirichlet l (e + 1) ψ g).val •
          derivativeSum e ψ L I 0 (fun x : QZ ↦ commutatorLog (l ^ n) γ (y x) g') := by
  -- With `a` the cyclotomic character of `g` mod `M` and `F h x` the exponent of `y x` at `h`:
  -- `F (g g') (a x) = F g (a x) + a F g' x` (`nsmul_exponent_eq_sub`). Equivariance of the
  -- derivative sum carries this to `Λ`; it changes only the shifts, which do not matter.
  let F (h : Gal(Ω/ℚ)) (x : QZ) : ZMod (l ^ n) := commutatorLog (l ^ n) γ (y x) h
  show derivativeSum e ψ L I 0 (F (g * g')) = derivativeSum e ψ L I 0 (F g) +
    (cyclotomicPowDirichlet l (e + 1) ψ g).val • derivativeSum e ψ L I 0 (F g')
  have killed {v : QuotSpan (l ^ n : O)} : l ^ n • v = 0 := nsmul_quot_eq_zero dvd_rfl v
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (cyclotomicCharMod Ω M g).val = a := ⟨_, zmod_eq_natCast_val⟩
  have ha_N : (cyclotomicCharMod Ω (N * l ^ n) g).val = a := cyclotomicCharMod_eq_of_dvd hM ha
  have h_exponent {x : QZ} (hx : M • x = 0) : (a • F g') x = (F (g * g') - F g) (a • x) := by
    have hax : M • a • x = 0 := by simp [smul_comm M, hx]
    exact nsmul_exponent_eq_sub (cyclotomicCharMod_eq_of_dvd (dvd_of_mul_left_dvd hM) ha)
      (nsmul_galUnitsRep_sub_eq_zero_of_isJacobiFamily hJ hx g a ha)
      (rootPowHom_commutatorLog_of_isJacobiFamily hJ hx g')
      (rootPowHom_commutatorLog_of_isJacobiFamily hJ hax (g * g'))
      (rootPowHom_commutatorLog_of_isJacobiFamily hJ hax g)
  obtain ⟨f, h_equiv⟩ : ∃ f : Nat.Primes → ZMod (l ^ n),
      (cyclotomicPowDirichlet l e ψ g : O) • derivativeSum e ψ L I 0 (a • F g') =
        derivativeSum e ψ L I f (F (g * g') - F g) :=
    exists_cyclotomicPowDirichlet_smul_derivativeSum hM hI_dvd ha h_exponent
  have h_shift (h : Gal(Ω/ℚ)) : derivativeSum e ψ L I f (F h) = derivativeSum e ψ L I 0 (F h) :=
    derivativeSum_commutatorLog_eq_of_isJacobiFamily hJ hM hI_dvd hI_one h le_rfl f 0
  -- On `O/lⁿ`, `Υ(g)` acts as `aᵉ⁺¹ ψ(a)` and `cyc^e ψ (g)` as `aᵉ ψ(a)`.
  have h_scalar : (cyclotomicPowDirichlet l (e + 1) ψ g).val • derivativeSum e ψ L I 0 (F g') =
      (cyclotomicPowDirichlet l e ψ g : O) • derivativeSum e ψ L I 0 (a • F g') := by
    rw [cyclotomicPowDirichlet_smul ha_N killed, cyclotomicPowDirichlet_smul ha_N killed, map_nsmul]
    module
  rw [h_scalar, h_equiv, map_sub, h_shift, h_shift]
  abel

/-- The cocycles vanish at `γ`. Let `lⁿ • y` be a Jacobi family at level `M`, with `N lⁿ ∣ M` and
every prime of `I` dividing `M`. As `γ γ γ⁻¹ = γ`, every exponent `commutatorLog (l ^ n) γ (y x) γ`
is zero, and so is their derivative sum. -/
private lemma derivativeSum_commutatorLog_self_eq_zero_of_isJacobiFamily
    (hJ : IsJacobiFamily p B c M (l ^ n • y)) (hM : N * l ^ n ∣ M) {I : Finset Nat.Primes}
    (hI_dvd : ∀ q ∈ I, (q : ℕ) ∣ M) :
    derivativeSum e ψ L I 0 (fun x : QZ ↦ commutatorLog (l ^ n) γ (y x) γ) = 0 := by
  have μ_inj : Injective (rootPowHom Ω (l ^ n)).val := (rootPowHom Ω (l ^ n)).property.left
  have h_exponent_zero {x : QZ} (hx : M • x = 0) : commutatorLog (l ^ n) γ (y x) γ = 0 := by
    apply μ_inj
    rw [rootPowHom_commutatorLog_of_isJacobiFamily hJ hx γ, mul_inv_cancel_right, sub_self,
      map_zero]
  rw [derivativeSum_congr hM hI_dvd (fun _ _ ↦ rfl) (G' := 0) h_exponent_zero, map_zero]

/-- The cocycles at the level `M = N lⁿ ∏_{r ∈ I} r`, when `lⁿ • y` is a Jacobi family at level `M`
and the primes of `I` are `≡ 1 mod c N lⁿ`: `g ↦ derivativeSum e ψ L I 0 F_g`, where `F_g x` is the
exponent `commutatorLog (l ^ n) γ (y x) g`, is a locally constant cocycle for `Υ = cyc^(e+1) ψ` that
vanishes on inertia over `ℚ(ζ_N)` at the places above neither `l`, `p` nor a prime of `I`. -/
private lemma derivativeSum_commutatorLog_mem_vanishingCocycles_of_isJacobiFamily
    (hJ : IsJacobiFamily p B c M (l ^ n • y)) {I : Finset Nat.Primes}
    (hM_eq : N * l ^ n * ∏ q ∈ I, (q : ℕ) = M) (hM : N * l ^ n ∣ M)
    (hI_dvd : ∀ q ∈ I, (q : ℕ) ∣ M) (hI_one : ∀ q ∈ I, (q : ℕ) ≡ 1 [MOD c * (N * l ^ n)]) :
    (fun g : Gal(Ω/ℚ) ↦ derivativeSum e ψ L I 0 fun x : QZ ↦ commutatorLog (l ^ n) γ (y x) g) ∈
      vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ n : O))
        (inertiaOff N l (insert p I)) := by
  -- The derivative sum reads only the values on `M`-torsion.
  have h_congr {G G' : QZ → ZMod (l ^ n)} (hG : ∀ {x : QZ}, M • x = 0 → G x = G' x) :
      derivativeSum e ψ L I 0 G = derivativeSum e ψ L I 0 G' :=
    derivativeSum_congr hM hI_dvd (fun _ _ ↦ rfl) hG
  refine ⟨?_, fun g g' ↦
    derivativeSum_commutatorLog_mul_eq_of_isJacobiFamily hJ hM hI_dvd hI_one g g', ?_⟩
  · -- Locally constant: only the finitely many exponents at the points `b / M` are read.
    have h_orbit (b : ZMod M) :
        IsLocallyConstant fun g : Gal(Ω/ℚ) ↦ commutatorLog (l ^ n) γ (y (ofZMod M b)) g :=
      isLocallyConstant_commutatorLog
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g ↦ ?_
    filter_upwards [Filter.eventually_all.mpr fun b ↦ (h_orbit b).eventually_eq g] with g' hg'
    refine h_congr fun hx ↦ ?_
    obtain ⟨b, rfl⟩ := exists_ofZMod hx
    exact hg' b
  · -- Away from `l`, `p` and `I` the `y x` are units, and inertia fixing `μ_N` fixes `μ_M`; so
    -- every exponent is zero (`nsmul_floorDiff_mul_sub_commutatorLog_eq_of_isFrob` with `b = 0` and
    -- `r = 0`, the unit `1` of `Ω^×` written additively).
    rintro g ⟨A, ⟨hgN, hlA, hg⟩, hA⟩
    obtain ⟨hpA, hIA⟩ : A.valuation p = 1 ∧ ∀ q ∈ I, A.valuation (q : Ω) = 1 := by
      simpa [LE.le.ge_iff_eq] using hA
    have h_cofactor : A.valuation ((l ^ n * ∏ q ∈ I, (q : ℕ) : ℕ) : Ω) = 1 := by
      simp +contextual [hlA, hIA]
    have hgM : g ∈ cycloGalGroup M :=
      mem_cycloGalGroup_of_mem_inertiaGroup hg h_cofactor (by rw [← hM_eq, mul_assoc]) hgN
    obtain ⟨a, ha⟩ : ∃ a : ℕ, (cyclotomicCharMod Ω M γ).val = a := ⟨_, zmod_eq_natCast_val⟩
    have h_unit {x : QZ} (hx : M • x = 0) :
        A.valuation (l ^ n • (y x - floorDiff c x • (0 : DiscreteUnits Ω))).toMul.val = 1 := by
      simpa using hJ.valuation_eq_one hx A hpA
    have h_exponent_zero {x : QZ} (hx : M • x = 0) : commutatorLog (l ^ n) γ (y x) g = 0 := by
      simpa using nsmul_floorDiff_mul_sub_commutatorLog_eq_of_isFrob hJ (dvd_of_mul_left_dvd hM) ha
        hgM hg (by simp [hlA]) (b := 0) (by simp) h_unit hx
    exact (h_congr (G' := 0) h_exponent_zero).trans (map_zero _)

/-- Frobenius and inertia for the exponents at one `x` killed by `M`: for a Frobenius `φ` at a place
`A` above `q` and `τ` in the inertia group of `A` whose cyclotomic character mod `q M` fixes the
`M`-torsion and sends `v u / q` to `u / q` (where `L q v = 1`), the exponents of `y (x + u/q)`
at `τ`, weighted by `L q u`, sum to the exponent of `y (q x)` at `φ`. Here `lⁿ ∣ M`, `q` is prime
to `M`, `q ≡ 1 mod c`, `p ≡ 1 mod q`, and `lⁿ • y` is a Jacobi family at levels `M` and `q M`. -/
private lemma sum_mul_commutatorLog_eq_of_isJacobiFamily {q : Nat.Primes}
    (hJ : IsJacobiFamily p B c M (l ^ n • y))
    (hJ_q : IsJacobiFamily p B c ((q : ℕ) * M) (l ^ n • y)) (hM : l ^ n ∣ M)
    (hq_cop : (q : ℕ).Coprime M) (hq_one : (q : ℕ) ≡ 1 [MOD c]) (hpq : (p : ℕ) ≡ 1 [MOD q])
    {v : (ZMod q)ˣ} (hv : L q v = ofAdd 1) {A : ClosurePlace} (hqA : A.valuation (q : Ω) < 1)
    {τ φ : Gal(Ω/ℚ)} (hτ : τ ∈ inertiaGroup Gal(Ω/ℚ) A)
    (hτ_cyc : ∀ x : QZ, M • x = 0 → ∀ u : ZMod q,
      (cyclotomicCharMod Ω ((q : ℕ) * M) τ : ZMod ((q : ℕ) * M)).val • (x + ofZMod q (v * u)) =
        x + ofZMod q u)
    (hφ : IsFrob A q φ) {x : QZ} (hx : M • x = 0) :
    ∑ u : (ZMod q)ˣ, (L q u).toAdd * commutatorLog (l ^ n) γ (y (x + ofZMod q u)) τ =
      commutatorLog (l ^ n) γ (y ((q : ℕ) • x)) φ := by
  -- Put `Y b = y (x + b/q)` and lift `L q` to `lg` with values in `ℤ`. The congruence
  -- `derivative_sub_frob_mem_principalUnits` says that the image of the difference of the two sides
  -- under `rootPowHom` is a principal unit at `A`; so the two sides are equal.
  choose lg hlg using fun u : (ZMod q)ˣ ↦
    (intCast_surjective (L q u).toAdd : ∃ z : ℤ, (z : ZMod (l ^ n)) = (L q u).toAdd)
  let Y (b : ZMod q) : DiscreteUnits Ω := y (x + ofZMod q b)
  have h_level (b : ZMod q) : ((q : ℕ) * M) • (x + ofZMod q b) = 0 := by
    simp [← map_nsmul, mul_smul, hx, natCast_self]
  have hx_q : M • ((q : ℕ) • x) = 0 := by simp [smul_comm M, hx]
  have h_unit (A' : ClosurePlace) (hqA' : A'.valuation (q : Ω) < 1) (b : ZMod q) :
      A'.valuation (l ^ n • Y b).toMul.val = 1 :=
    hJ_q.valuation_eq_one (h_level b) A'
      (hpq.coprime_of_modEq_one.symm.valuation_eq_one hqA')
  have h_cong (A' : ClosurePlace) (hqA' : A'.valuation (q : Ω) < 1) (b : ZMod q) :
      l ^ n • (Y b - Y 0) ∈ principalUnits A' := by
    simpa [Y, smul_sub] using hJ.sub_mem_principalUnits hx q A' (ofZMod q b)
      (by simp [← map_nsmul, natCast_self]) hpq.symm.dvd' hqA'
  have h_lg_step (u : (ZMod q)ˣ) : ((l ^ n : ℕ) : ℤ) ∣ lg (v * u) - lg u - 1 := by
    rw [← intCast_zmod_eq_zero_iff_dvd]
    simp [hlg, hv]
  -- Up to `lⁿ`-th roots of unity, `φ` sends `Y 0 = y x` to `y (q x)`, and `τ` sends `Y (v u)` to
  -- `Y u`.
  have hφ_Y : l ^ n • (galUnitsRep φ (Y 0) - y ((q : ℕ) • x)) = 0 := by
    simpa [Y] using nsmul_galUnitsRep_sub_eq_zero_of_isJacobiFamily hJ hx φ q
      (hφ.cyclotomicCharMod_eq (hq_cop.valuation_eq_one hqA))
  have hτ_Y (u : ZMod q) : l ^ n • (galUnitsRep τ (Y (v * u)) - Y u) = 0 := by
    simpa only [hτ_cyc x hx u] using
      nsmul_galUnitsRep_sub_eq_zero_of_isJacobiFamily hJ_q (h_level (v * u)) τ _ zmod_eq_natCast_val
  have h_dist : IsOfFinAddOrder (l ^ n • (∑ b : ZMod q, Y b - y ((q : ℕ) • x))) := by
    simpa [Y, smul_sub, smul_sum] using
      hJ_q.isOfFinAddOrder_sum_sub (h_level 0) q (dvd_mul_right _ _)
        hq_one.coprime_of_modEq_one.symm
  have h_image : (rootPowHom Ω (l ^ n)).val
      (∑ u : (ZMod q)ˣ, (L q u).toAdd * commutatorLog (l ^ n) γ (y (x + ofZMod q u)) τ -
        commutatorLog (l ^ n) γ (y ((q : ℕ) • x)) φ) =
      ∑ u : (ZMod q)ˣ, lg u • (galUnitsRep γ (Y u) - galUnitsRep (τ * γ * τ⁻¹) (Y u)) -
        (galUnitsRep γ (y ((q : ℕ) • x)) - galUnitsRep (φ * γ * φ⁻¹) (y ((q : ℕ) • x))) := by
    simp [← hlg, ← zsmul_eq_mul, rootPowHom_commutatorLog_of_isJacobiFamily hJ_q (h_level _),
      rootPowHom_commutatorLog_of_isJacobiFamily hJ hx_q, Y]
  apply eq_of_mem_principalUnits ((hq_cop.of_dvd_right hM).valuation_eq_one hqA)
  rw [h_image]
  exact derivative_sub_frob_mem_principalUnits γ hqA hτ hφ h_unit h_cong h_lg_step hφ_Y hτ_Y h_dist

/-- Frobenius and inertia for the derivative sums, at the level `M = N lⁿ ∏_{r ∈ I} r`: for a prime
`q ∉ I`, a place `A` above `q` and a Frobenius `φ` at `A`, some `τ` in the inertia group of `A` has
`Λ (I ∪ {q}) τ = Λ I φ`, with `Λ S h = derivativeSum e ψ L S 0 (commutatorLog (l ^ n) γ (y ·) h)`.
Here `p ≡ 1` mod `M` and mod `q`, `lⁿ • y` is a Jacobi family at every level `M' ∣ p - 1`, `q` and
the primes of `I` are `≡ 1 mod c N lⁿ`, and `L q v = 1` for some `v`. -/
private lemma exists_mem_inertiaGroup_derivativeSum_insert_eq_of_isJacobiFamily
    (hJ : ∀ (M' : ℕ) [NeZero M'], (p : ℕ) ≡ 1 [MOD M'] → IsJacobiFamily p B c M' (l ^ n • y))
    {I : Finset Nat.Primes} (hM_eq : N * l ^ n * ∏ r ∈ I, (r : ℕ) = M) (hM : N * l ^ n ∣ M)
    (hI_dvd : ∀ r ∈ I, (r : ℕ) ∣ M) (hpM : (p : ℕ) ≡ 1 [MOD M])
    (hI_one : ∀ r ∈ I, (r : ℕ) ≡ 1 [MOD c * (N * l ^ n)])
    {q : Nat.Primes} (hq_one : (q : ℕ) ≡ 1 [MOD c * (N * l ^ n)]) (hqI : q ∉ I)
    (hpq : (p : ℕ) ≡ 1 [MOD q]) (hL : ∃ v : (ZMod q)ˣ, L q v = ofAdd 1) {A : ClosurePlace}
    {φ : Gal(Ω/ℚ)} (hφ : IsFrob A q φ) (hqA : A.valuation (q : Ω) < 1) :
    ∃ τ ∈ inertiaGroup Gal(Ω/ℚ) A,
      derivativeSum e ψ L (insert q I) 0 (fun x : QZ ↦ commutatorLog (l ^ n) γ (y x) τ) =
        derivativeSum e ψ L I 0 (fun x : QZ ↦ commutatorLog (l ^ n) γ (y x) φ) := by
  -- Take `v` with `L q v = 1` and `τ` in the inertia group at `A` with `cyc_q τ = v⁻¹`. By
  -- `derivativeSum_eq_of_prime` it suffices to compare the exponents at each `x` killed by `M`.
  obtain ⟨v, hv⟩ := hL
  have hq_cop : (q : ℕ).Coprime M := by
    rw [← hM_eq]
    refine hq_one.of_mul_left.coprime_of_modEq_one.mul_right (Nat.Coprime.prod_right fun r hr ↦
      (Nat.coprime_primes q.prop r.prop).mpr fun h_eq ↦ hqI ?_)
    rwa [Subtype.ext h_eq]
  have hpqM : (p : ℕ) ≡ 1 [MOD q * M] := (Nat.modEq_and_modEq_iff_modEq_mul hq_cop).mp ⟨hpq, hpM⟩
  obtain ⟨τ, hτ, hτ_cyc⟩ := exists_inertia_smul_add_ofZMod hqA (hq_cop.valuation_eq_one hqA) v
  have h_relation {x : QZ} (hx : M • x = 0) :
      ∑ u : (ZMod q)ˣ, (L q u).toAdd * commutatorLog (l ^ n) γ (y (x + ofZMod q u)) τ =
        commutatorLog (l ^ n) γ (y ((q : ℕ) • x)) φ :=
    sum_mul_commutatorLog_eq_of_isJacobiFamily (hJ M hpM) (hJ (q * M) hpqM)
      (dvd_of_mul_left_dvd hM) hq_cop hq_one.of_mul_right hpq hv hqA hτ hτ_cyc hφ hx
  refine ⟨τ, hτ, ?_⟩
  calc derivativeSum e ψ L (insert q I) 0 (fun x ↦ commutatorLog (l ^ n) γ (y x) τ)
      = derivativeSum e ψ L I 0 fun x ↦
          ∑ u : (ZMod q)ˣ, (L q u).toAdd * commutatorLog (l ^ n) γ (y (x + ofZMod q u)) τ := by
        simp only [derivativeSum_insert hqI, Pi.zero_apply, sub_zero]
    _ = derivativeSum e ψ L I _ (fun x ↦ commutatorLog (l ^ n) γ (y x) φ) :=
        derivativeSum_eq_of_prime hM hI_dvd hq_one.of_mul_left hqI h_relation
    _ = derivativeSum e ψ L I 0 (fun x ↦ commutatorLog (l ^ n) γ (y x) φ) :=
        derivativeSum_commutatorLog_eq_of_isJacobiFamily (hJ M hpM) hM hI_dvd hI_one φ le_rfl _ 0

end Cocycles

/-- Kolyvagin's cocycles. Let `l` be a prime, `O` a `ℤ_l`-algebra, `ψ` a Dirichlet character mod
`N ≠ 0` with values in `O`, and `Υ = cyc^(e+1) ψ` (`Selmer.cyclotomicPowDirichlet`) the character of
`Gal(ℚ̄/ℚ)` with `cyc` the `l`-adic cyclotomic character. Let `γ ∈ Gal(ℚ̄/ℚ)`, let `P` be a finite
set of primes `≡ 1 mod c N lⁿ`, and let `B` be a place of `ℚ̄` above a prime `p ≡ 1 mod N lⁿ ∏ P`.
Then there are maps `κ S` from `Gal(ℚ̄/ℚ)` to `O/lⁿ` (`QuotSpan (l ^ n : O)`), one for each finite
set `S` of primes, with two properties.
* They form a Kolyvagin system (`Selmer.OddPart.IsKolyvaginSystem`). For `S ⊆ P`, `κ S` is a locally
  constant `Υ`-cocycle, is unramified over `ℚ(ζ_N)` away from `l`, `p` and `S`, and vanishes at
  `γ`. For `q ∈ P ∖ S`, the value of `κ S` at a Frobenius at a place `A` above `q` is a value of
  `κ (S ∪ {q})` on the inertia group of `A`.
* If `κ ∅` vanishes on the inertia group of `B`, then `Υ γ - 1` kills the twisted Stickelberger
  sum `∑ₐ m(a / N lⁿ) aᵉ ψ(a)` in `O/lⁿ`. Here `a` runs over the units mod `N lⁿ`, read as integers
  in `[0, N lⁿ)`; `ofZMod M a` is `a / M` in `ℚ/ℤ`; and `m(x) = ⌊c ⟨x⟩⌋ - ⌊c ⟨-x⟩⌋`
  (`Selmer.OddPart.floorDiff c x`), where `⟨x⟩` is the representative of `x` in `[0, 1)`. -/
lemma exists_isKolyvaginSystem {O : Type} [CommRing O] {B : ClosurePlace} {N l n : ℕ} [NeZero N]
    [Fact l.Prime] [Algebra ℤ_[l] O] {ψ : DirichletCharacter O N} (e c : ℕ) (γ : Gal(Ω/ℚ))
    {P : Finset Nat.Primes} (hP_one : ∀ q ∈ P, (q : ℕ) ≡ 1 [MOD c * (N * l ^ n)])
    {p : Nat.Primes} (hp_one : (p : ℕ) ≡ 1 [MOD N * l ^ n * ∏ q ∈ P, (q : ℕ)])
    (hpB : B.valuation (p : Ω) < 1) :
    ∃ κ : Finset Nat.Primes → Gal(Ω/ℚ) → QuotSpan (l ^ n : O),
      IsKolyvaginSystem (cyclotomicPowDirichlet l (e + 1) ψ) γ N l p P κ ∧
      ((∀ τ ∈ inertiaGroup Gal(Ω/ℚ) B, κ ∅ τ = 0) →
        (cyclotomicPowDirichlet l (e + 1) ψ γ - 1 : O) •
            ((∑ a : (ZMod (N * l ^ n))ˣ, floorDiff c (ofZMod (N * l ^ n) a) *
                ((a : ZMod (N * l ^ n)).val ^ e * ψ (a : ZMod (N * l ^ n)).val) : O) :
              QuotSpan (l ^ n : O)) =
          (0 : QuotSpan (l ^ n : O))) := by
  -- Let `y x` be an `lⁿ`-th root of the Jacobi-type quotient `J x` (`exists_isJacobiFamily`). Then
  -- `κ S g` is the derivative sum over `S` of the exponents of the `lⁿ`-th roots of unity
  -- `γ y(x) / (g γ g⁻¹) y(x)`; its properties are proved at the level `N lⁿ ∏ S` above.
  have killed (x : QuotSpan (l ^ n : O)) : l ^ n • x = 0 := nsmul_quot_eq_zero dvd_rfl x
  let _ : Module (ZMod (l ^ n)) (QuotSpan (l ^ n : O)) := AddCommGroup.zmodModule killed
  let _ : Algebra (ZMod (l ^ n)) (QuotSpan (l ^ n : O)) :=
    algebraOfModule (l ^ n) (QuotSpan (l ^ n : O))
  obtain ⟨J, hJ⟩ : ∃ J : QZ → DiscreteUnits Ω,
      ∀ (M : ℕ) [NeZero M], (p : ℕ) ≡ 1 [MOD M] → IsJacobiFamily p B c M J :=
    exists_isJacobiFamily hpB c
  obtain ⟨y, hy⟩ : ∃ y : QZ → DiscreteUnits Ω, ∀ x : QZ, l ^ n • y x = J x :=
    Classical.skolem.mp fun x ↦ (J x).exists_nsmul (ne _)
  obtain rfl : J = l ^ n • y := funext fun x ↦ (hy x).symm
  -- Discrete logarithms `L q` onto `ℤ/lⁿ`, for `q ∈ P`.
  have exists_log : ∀ q ∈ P, ∃ L : (ZMod q)ˣ →* Multiplicative (ZMod (l ^ n)),
      ∃ v : (ZMod q)ˣ, L v = ofAdd 1 :=
    fun q hq ↦ exists_monoidHom_units_zmod_eq_ofAdd_one (hP_one q hq).of_mul_left.of_mul_left
  choose! L hL using exists_log
  let κ (S : Finset Nat.Primes) (g : Gal(Ω/ℚ)) : QuotSpan (l ^ n : O) :=
    derivativeSum e ψ L S 0 fun x ↦ commutatorLog (l ^ n) γ (y x) g
  -- The level `M S = N lⁿ ∏ S` divides `p - 1` for `S ⊆ P`.
  let M (S : Finset Nat.Primes) : ℕ := N * l ^ n * ∏ q ∈ S, (q : ℕ)
  have M_neZero (S : Finset Nat.Primes) : NeZero (M S) := ⟨by simp [M, ne, prod_eq_zero_iff]⟩
  have base_dvd (S : Finset Nat.Primes) : N * l ^ n ∣ M S := dvd_mul_right _ _
  have prime_dvd (S : Finset Nat.Primes) (q : Nat.Primes) (hq : q ∈ S) : (q : ℕ) ∣ M S :=
    (dvd_prod_of_mem _ hq).mul_left _
  have hp_level {S : Finset Nat.Primes} (hS : S ⊆ P) : (p : ℕ) ≡ 1 [MOD M S] :=
    hp_one.of_dvd (mul_dvd_mul_left (N * l ^ n) (prod_dvd_prod_of_subset S P _ hS))
  have hJ_level {S : Finset Nat.Primes} (hS : S ⊆ P) : IsJacobiFamily p B c (M S) (l ^ n • y) :=
    hJ (M S) (hp_level hS)
  have system : IsKolyvaginSystem (cyclotomicPowDirichlet l (e + 1) ψ) γ N l p P κ :=
    { mem_vanishingCocycles := fun S hS ↦
        derivativeSum_commutatorLog_mem_vanishingCocycles_of_isJacobiFamily (hJ_level hS) rfl
          (base_dvd S) (prime_dvd S) fun q hq ↦ hP_one q (hS hq)
      apply_eq_zero := fun S hS ↦
        derivativeSum_commutatorLog_self_eq_zero_of_isJacobiFamily (hJ_level hS) (base_dvd S)
          (prime_dvd S)
      exists_mem_inertiaGroup_eq := fun S hS q hqP hqS A φ hφ hqA ↦
        exists_mem_inertiaGroup_derivativeSum_insert_eq_of_isJacobiFamily hJ rfl (base_dvd S)
          (prime_dvd S) (hp_level hS) (fun r hr ↦ hP_one r (hS hr)) (hP_one q hqP) hqS
          (hp_one.of_dvd (prime_dvd P q hqP)) (hL q hqP) hφ hqA }
  -- The relation for `κ ∅` is proved at the level `N lⁿ`.
  have hp_base : (p : ℕ) ≡ 1 [MOD N * l ^ n] := hp_one.of_dvd (base_dvd P)
  exact ⟨κ, system,
    cyclotomicPowDirichlet_sub_one_smul_sum_eq_zero_of_isJacobiFamily (hJ (N * l ^ n) hp_base) hpB
      hp_base⟩

end Selmer.OddPart
