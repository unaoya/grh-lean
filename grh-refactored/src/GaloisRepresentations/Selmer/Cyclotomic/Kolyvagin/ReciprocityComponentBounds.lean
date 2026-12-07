module

public import NumberTheory.ClassField.Global.Chebotarev
public import GaloisRepresentations.Selmer.Cyclotomic.Kolyvagin.DerivativeCocycles
public import GaloisRepresentations.Existence.PadicComparison.Descent.TestCategory
public import GaloisRepresentations.Selmer.Cyclotomic.Voronoi
public import GaloisRepresentations.Selmer.Cyclotomic.Kolyvagin.CocycleReciprocityLaws
public import GaloisRepresentations.Selmer.Cyclotomic.Kolyvagin.StickelbergerMultiplicities

/-!
# Reciprocity laws and Stickelberger and Kolyvagin bounds for odd-part cocycles

The file studies cocycles on `Gal(Ω/ℚ)`, with `Ω` an algebraic closure of ℚ. Here
`Selmer.cyclotomicPowDirichlet l e ψ` is `cyc^e ψ` with `cyc` the `l`-adic cyclotomic character. The
module `Selmer.OddPart.component l e ψ ν` consists of the cocycles for `(cyc^e ψ)⁻¹` with values in
`O / l^ν`, where `O` (`PadicIntegerRing O l`) is the integer ring of a finite extension of ℚ_l, that
satisfy three conditions. They are unramified off `l` over ℚ(μ_N), split at `l` over ℚ(μ_{N l^∞})
and zero at `ClassField.cmConj`, a complex conjugation. Reciprocity laws at primes `q ≡ 1` relate the value
of one cocycle at a Frobenius element to the ramification of another. Using these laws and
Chebotarev's theorem, the file bounds these components in two ways. One bound is an annihilation
result analogous to Stickelberger's theorem. The other uses Kolyvagin's descent with the Euler
system of Gauss sums.

## Main definitions and results

* `Selmer.OddPart.artin_reciprocity_of_mem_component`: Artin reciprocity over ℚ(μ_{N m}), where the
  prime q ≡ 1 splits completely, pairs a cocycle `x` with a number `y`; only the places above q
  contribute.
* `Selmer.OddPart.reciprocity_mod_ell`: the same law modulo `l` for a cocycle κ for cyc^(e+1) ψ; if
  `2 (a ^ e - 1) x φ ≠ 0`, then κ vanishes on the inertia group of `B`.
* `Selmer.OddPart.nsmul_component_eq_zero`: if `X` has the Stickelberger property
  (`Selmer.OddPart.IsStickelbergerBound N e X`), `cyc^e ψ` is odd and `e ≠ 0`, then `4 X²` kills
  `Selmer.OddPart.component l e ψ ν` (an analogue of Stickelberger's theorem).
* `Selmer.OddPart.exists_detecting_points_component`: for large `l`, a cocycle in
  `Selmer.OddPart.component l e ψ ν` is determined by its values at `v_l(X) + 1` elements (Kolyvagin's
  descent with the Euler system of Gauss sums).

Notions from other files:
* `Selmer.cyclotomicPowDirichlet l e ψ`: the character `cyc^e ψ` of `Gal(Ω/ℚ)` with values in `Oˣ`; the
  Dirichlet character `ψ` is read through the action on the `N`-th roots of unity.
* `Selmer.OddPart.vanishingCocycles χ M s`: the `O`-module of locally constant maps `x : Gal(Ω/ℚ) → M`
  with `x (g h) = x g + χ(g) x h` (cocycles for `χ`) that vanish on `s`.
* `NumberFields.IsFrob A q σ`: `σ` stabilises the place `A` and `σ • x ≡ x ^ q` modulo its maximal ideal for
  all `x ∈ A`.
* `NumberFields.ordRat K A`: the order `Ωˣ → ℚ` at the place `A`, normalised to be `1` on uniformisers of
  `K`. `NumberFields.cyclotomicCharMod Ω n` gives the action on the `n`-th roots of unity, in `(ℤ/n)ˣ`.

## Relation to the literature

Known result: Stickelberger annihilation and the Kolyvagin–Rubin bound for odd twisted components.
Here the value is taken at a negative integer instead of at zero, and for an integer X whose
multiples (a^(e+1) − 1) X, for a ≡ 1 mod N, are congruent modulo each m prime to a to 2w times the
Stickelberger sum at level N m, and which for each prime ℓ is divisible by (a^e − 1)(a^(e+1) − 1)
for some such a prime to ℓ, 4X² kills the odd component at every prime. For large primes ℓ, at most
v_ℓ(X)+1 Galois elements detect its classes. Source: J. Coates, W. Sinnott, An analogue of
Stickelberger's theorem for the higher K-groups, Invent. Math. 24 (1974); K. Rubin, Euler Systems,
2000, III.4, Thm 4.6.
-/

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields PadicHodge Selmer ThetaFunction UnitaryGroups

@[expose] public section

namespace Selmer.OddPart
open NumberFields.OddPart

/-!
## Stickelberger and Kolyvagin bounds for the components

The proofs of `Selmer.OddPart.nsmul_component_eq_zero` and
`Selmer.OddPart.exists_detecting_points_component` use Chebotarev's theorem
(`Selmer.OddPart.exists_isFrob_notMem`) to find a Frobenius element at which a cocycle does not vanish.
They also use the reciprocity laws.
-/

section ComponentBound

open NeZero ZMod Selmer Ideal.Quotient Function QZ Finset Nat HasEnoughRootsOfUnity

variable {O : Type} [CommRing O]
  {N l e X ν : ℕ} [NeZero N] [L : Fact l.Prime]
    [IsDomain O] [IsDiscreteValuationRing O] [PadicIntegerRing O l] {ψ : DirichletCharacter O N}

/-- If neither of the open subgroups `U`, `V` contains the Galois group over `ℚ(ζ_m)`, then some
Frobenius element at a place above a prime `q ≡ 1 mod m` lies outside both. -/
lemma exists_isFrob_notMem (m : ℕ) [NeZero m] {U V : OpenSubgroup Gal(Ω/ℚ)}
    (hU : ¬cycloGalGroup m ≤ U) (hV : ¬cycloGalGroup m ≤ V) :
    ∃ q : Primes, q ≡ 1 [MOD m] ∧
      ∃ (A : ClosurePlace) (σ : Gal(Ω/ℚ)),
        A.valuation (q : Ω) < 1 ∧ IsFrob A q σ ∧ σ ∉ U ∧ σ ∉ V := by
  -- A group is not the union of two proper subgroups, so the open set below is not empty.
  have h_ne : ((cycloGalGroup m : Set Gal(Ω/ℚ)) \ (U ∪ V)).Nonempty :=
    Set.sdiff_nonempty.2 fun h_sub ↦ (SubgroupClass.subset_union.1 h_sub).elim hU hV
  -- Chebotarev: it contains a Frobenius at a prime not dividing `m`.
  obtain ⟨v, hv, h_prime, A, hA, σ, ⟨hσ, hσ_not⟩, h_frob, -⟩ :=
    chebotarev (isOpen_ker_cyclotomicCharMod.out.sdiff (U.isClosed.union V.isClosed)) h_ne
      (finite_natCast_mem m)
  exact ⟨⟨v.q, h_prime⟩,
    (h_frob.mem_ker_cyclotomicCharMod_iff (hA.valuation_natCast_eq_one_iff.2 hv)).1 hσ,
    A, σ, hA.valuation_q_lt_one, h_frob, not_or.1 hσ_not⟩

lemma exists_place_above (r : Primes) : ∃ A : ClosurePlace, A.valuation (r : Ω) < 1 :=
  have : Fact (r : ℕ).Prime := ⟨r.prop⟩
  ⟨_, valuation_comap_intQpBar_lt_one (IsAlgClosed.lift : Ω →ₐ[ℚ] PadicAlgCl r).toRingHom⟩

/-- The function `x` on the Galois group vanishes on the decomposition group of every place above
the prime `r`. -/
def IsTrivialAbove {M : Type} [Zero M] (x : Gal(Ω/ℚ) → M) (r : Primes) : Prop :=
  ∀ A : ClosurePlace, A.valuation (r : Ω) < 1 → ∀ g ∈ decompGroup Gal(Ω/ℚ) A, x g = 0

private lemma ne_zero_of_coprime {a : ℕ} (hla : l.Coprime a) : a ≠ 0 := by
  rintro rfl
  exact L.out.ne_one ((Nat.coprime_zero_right l).1 hla)

/-- An analogue of Stickelberger's theorem. Let `X` have the Stickelberger property
`IsStickelbergerBound N e X` (a divisibility for each prime and a congruence for the Stickelberger
sums), let `cyc ^ e ψ` be odd (its value at the complex conjugation `cmConj` is `-1`), and let
`e ≠ 0`. Then `4 X²` kills every cocycle `z` in `component l e ψ ν`, the locally constant cocycles
`Gal(Ω/ℚ) → O/l^ν` for `(cyc ^ e ψ)⁻¹` that vanish at `cmConj` and at the elements of
`Gal(Ω/ℚ(μ_N))` lying in an inertia group at a place prime to `l` or in `shaLocalSet l ℚ 1`. -/
lemma nsmul_component_eq_zero (h_bound : IsStickelbergerBound N e X)
    (hc : cyclotomicPowDirichlet l e ψ cmConj = -1) (he_ne_zero : e ≠ 0)
    {z : Gal(Ω/ℚ) → QuotSpan (l ^ ν : O)} (hz : z ∈ component l e ψ ν) :
    (4 * X * X) • z = 0 := by
  -- At a Frobenius `σ` above `p ≡ 1 mod N l ^ ν`, Artin's law for a Jacobi sum shows that the
  -- Stickelberger sum kills `2 (a ^ e - 1) z σ`, hence `2 X² z σ = 0`. If `4 X² z ≠ 0`, Chebotarev
  -- gives such a `σ` with `2 X² z σ ≠ 0`.
  by_contra h_ne
  -- The character of `z` is `-1` at `cmConj`, so `not_cycloGalGroup_le_openCocycleKer` asks for
  -- `-2 • 2 X² z ≠ 0`.
  have h_conj_zero : ((2 * X * X) • z) cmConj = 0 := by
    simp [apply_eq_zero_of_mem_vanishingCocycles hz (Set.mem_insert cmConj _)]
  have h_char : ((cyclotomicPowDirichlet l e ψ)⁻¹ cmConj : O) - 1 = -(2 : ℕ) := by norm_num [hc]
  have h_visible : ¬cycloGalGroup (N * l ^ ν) ≤ openCocycleKer (nsmul_mem hz (2 * X * X)) := by
    refine not_cycloGalGroup_le_openCocycleKer _ cmConj h_conj_zero ?_ _
    rwa [h_char, neg_smul, cast_smul_eq_nsmul, smul_smul, neg_ne_zero, ← mul_assoc, ← mul_assoc]
  obtain ⟨p, hp : p ≡ 1 [MOD N * l ^ ν], B, σ, hB : B.valuation (p : Ω) < 1, hσ : IsFrob B p σ,
      hzσ : ((2 * X * X) • z) σ ≠ 0, -⟩ :=
    exists_isFrob_notMem (N * l ^ ν) h_visible h_visible
  obtain ⟨a, ha, hla, h_dvd⟩ := h_bound.exists_modEq_one_coprime_dvd L.out
  obtain ⟨b, hX⟩ : ∃ b : ℕ, X = (a ^ e - 1) * (a ^ (e + 1) - 1) * b := h_dvd
  -- The Jacobi sum `J (1 / (N l ^ ν))` is a unit off `p`, and its conjugates have the orders
  -- `μ u = floorDiff a (u / (N l ^ ν))` at `B`.
  obtain ⟨J, hJ⟩ := exists_isJacobiFamily hB a
  have hJ_level : IsJacobiFamily p B a (N * l ^ ν) J := hJ (N * l ^ ν) hp
  have h_tors (u : ZMod (N * l ^ ν)) : (N * l ^ ν) • ofZMod (N * l ^ ν) u = 0 := by
    rw [← map_nsmul, nsmul_eq_mul, natCast_self, zero_mul, map_zero]
  have hz_tors (g : Gal(Ω/ℚ)) : l ^ ν • z g = 0 := nsmul_quot_eq_zero dvd_rfl (z g)
  have hJ_fix (g : cycloGalGroup (N * l ^ ν)) :
      galUnitsRep g (J (ofZMod (N * l ^ ν) 1)) = J (ofZMod (N * l ^ ν) 1) := by
    rw [hJ_level.galUnitsRep_apply (h_tors 1) g 1 (by simp [MonoidHom.mem_ker.1 g.prop]),
      one_nsmul]
  have hJ_away (A : ValuationSubring Ω) (_hA_l : A.valuation (l : Ω) = 1)
      (hA_p : A.valuation (p : Ω) = 1) :
      (∃ r : DiscreteUnits Ω, A.valuation (J (ofZMod (N * l ^ ν) 1) - l ^ ν • r).toMul = 1 ∧
        ∀ i ∈ inertiaGroup (cycloGalGroup (N * l ^ ν)) A, galUnitsRep i r = r) ∨
        ∀ g ∈ decompGroup Gal(Ω/ℚ) A, z g = 0 :=
    .inl ⟨0, by simpa using hJ_level.valuation_eq_one (h_tors 1) A hA_p, fun i _ ↦ map_zero _⟩
  -- Apply Artin's law with representatives of the units modulo `N l ^ ν` in the Galois group.
  have h_reps (u : (ZMod (N * l ^ ν))ˣ) : cyclotomicCharMod Ω (N * l ^ ν)
      (surjInv (cyclotomicCharMod_surjective _) u) = u :=
    surjInv_eq (cyclotomicCharMod_surjective _) u
  obtain ⟨μ, hμ, h_law⟩ := artin_reciprocity_of_mem_component hla ha hB hσ hz hp hz_tors hJ_fix
    hJ_away h_reps
  have h_ord (u : (ZMod (N * l ^ ν))ˣ) :
      μ u = floorDiff a (ofZMod (N * l ^ ν) (u : ZMod (N * l ^ ν))) := by
    simpa [hJ_level.galUnitsRep_apply (h_tors 1) _ _ zmod_eq_natCast_val, surjInv_eq,
      ← map_nsmul, hJ_level.ordRat_eq (h_tors _)] using (hμ u).symm
  -- In `O / l ^ ν`, the Stickelberger sum `t` divides `(a ^ (e + 1) - 1) X` with quotient `k`, and
  -- `X = (a ^ e - 1) (a ^ (e + 1) - 1) b`; so `k b` times Artin's law gives `2 X² z σ = 0`.
  set t : QuotSpan (l ^ ν : O) := ((∑ u : (ZMod (N * l ^ ν))ˣ,
      floorDiff a (ofZMod (N * l ^ ν) u) *
        ((u : ZMod (N * l ^ ν)).val ^ e * ψ (u : ZMod (N * l ^ ν)).val) : O) :
      QuotSpan (l ^ ν : O)) with ht
  obtain ⟨k, hk⟩ : t ∣ ((a : QuotSpan (l ^ ν : O)) ^ (e + 1) - 1) * X := by
    simpa [ht] using sum_floorDiff_dvd h_bound hc he_ne_zero ν ha hla
  have h_law_t : t * (2 * ((a : QuotSpan (l ^ ν : O)) ^ e - 1) * z σ) = 0 := by
    simpa [ht, h_ord, Algebra.smul_def, map_ofNat] using h_law
  have hX_q : (X : QuotSpan (l ^ ν : O)) =
      ((a : QuotSpan (l ^ ν : O)) ^ e - 1) * ((a : QuotSpan (l ^ ν : O)) ^ (e + 1) - 1) * b := by
    simp [hX, Nat.pos_of_ne_zero (ne_zero_of_coprime hla)]
  have h_zero : 2 * (X : QuotSpan (l ^ ν : O)) * X * z σ = 0 := by
    linear_combination k * b * h_law_t +
      2 * ((a : QuotSpan (l ^ ν : O)) ^ e - 1) * b * z σ * hk + 2 * X * z σ * hX_q
  exact hzσ (by simpa [nsmul_eq_mul] using h_zero)

omit [NeZero N] in
lemma isUnit_natCast_of_not_dvd {k : ℕ} (hk : ¬l ∣ k) : IsUnit (k : O) := by
  have h_unit : IsUnit (k : ℤ_[l]) :=
    .of_map PadicInt.toZMod _ (by simpa [natCast_eq_zero_iff] using hk)
  simpa using h_unit.map (algebraMap ℤ_[l] O)

/-- For `l > N` the number `φ (N l) = φ(N) (l - 1)` is a unit of `O`: both factors lie strictly
between `0` and `l`. -/
lemma isUnit_totient_mul (hl : N < l) : IsUnit (φ (N * l) : O) := by
  have hl_one : 1 < l := L.out.one_lt
  rw [totient_mul (N.coprime_of_lt_prime (NeZero.ne N) hl L.out).symm, totient_prime L.out,
    Nat.cast_mul]
  exact (isUnit_natCast_of_not_dvd
      (not_dvd_of_pos_of_lt (NeZero.pos _) (N.totient_le.trans_lt hl))).mul
    (isUnit_natCast_of_not_dvd (not_dvd_of_pos_of_lt (by lia) (by lia)))

/-- For `l > N` some `a ≡ 1 mod N` prime to `l` (a primitive root modulo `l`) makes `a ^ k - 1` a
unit of `O` for all `0 < k < l - 1`. -/
lemma exists_modEq_one_forall_isUnit_pow_sub_one (hl : N < l) :
    ∃ a : ℕ, a ≡ 1 [MOD N] ∧ l.Coprime a ∧
      ∀ k : ℕ, 0 < k → k < l - 1 → IsUnit (a ^ k - 1 : O) := by
  obtain ⟨b, hb⟩ : ∃ b : ZMod l, IsPrimitiveRoot b (l - 1) :=
    exists_isPrimitiveRoot (ZMod l) (l - 1)
  -- `a` is `b` modulo `l` and `1` modulo `N`.
  obtain ⟨a, hab, ha⟩ : {a : ℕ // a ≡ b.val [MOD l] ∧ a ≡ 1 [MOD N]} :=
    chineseRemainder (N.coprime_of_lt_prime (NeZero.ne N) hl L.out) b.val 1
  obtain rfl : (a : ZMod l) = b := by simpa [← natCast_eq_natCast_iff] using hab
  have hl_one : 1 < l := L.out.one_lt
  have hla : l.Coprime a := ((isUnit_iff_coprime a l).1 (hb.isUnit (by lia))).symm
  refine ⟨a, ha, hla, fun k hk hkl ↦ ?_⟩
  -- `a ^ k ≠ 1` modulo `l`, as `k` lies strictly between `0` and the order `l - 1` of `a`.
  have h_unit : IsUnit (a ^ k - 1 : ℤ_[l]) :=
    .of_map PadicInt.toZMod _ (by simpa [sub_eq_zero] using hb.pow_ne_one_of_pos_of_lt hk.ne' hkl)
  simpa using h_unit.map (algebraMap ℤ_[l] O)

private lemma isUnit_two_of_two_lt (hl : 2 < l) : IsUnit (2 : O) := by
  exact_mod_cast isUnit_natCast_of_not_dvd (O := O) (not_dvd_of_pos_of_lt two_pos hl)

/-- For `e ≠ 0` and `l > N + e + 3`, the numbers `a ^ e - 1` and `a ^ (e + 1) - 1` are units of `O`
for some `a ≡ 1 mod N` prime to `l`. -/
lemma exists_modEq_one_coprime_isUnit_pow_sub_one (he_ne_zero : e ≠ 0) (hl : N + e + 3 < l) :
    ∃ a : ℕ, a ≡ 1 [MOD N] ∧ l.Coprime a ∧
      IsUnit (a ^ e - 1 : O) ∧ IsUnit (a ^ (e + 1) - 1 : O) := by
  obtain ⟨a, ha, hla, h_pow⟩ :=
    exists_modEq_one_forall_isUnit_pow_sub_one (O := O) (show N < l by lia)
  exact ⟨a, ha, hla, h_pow e (by lia) (by lia), h_pow (e + 1) e.succ_pos (by lia)⟩

omit [Fact l.Prime] in
/-- Let `i` lie in the inertia group of a place `A` above a prime `r ≡ 1 mod N l`. Then `i` fixes
the `N`-th roots of unity, and `A` is not above `l`. The last clause repeats `hi`, so that the
conclusion has the form of the membership condition of `inertiaOff`. -/
lemma mem_cycloGalGroup_and_valuation_eq_one {r : Primes} {A : ClosurePlace} {i : Gal(Ω/ℚ)}
    (hr : r ≡ 1 [MOD N * l]) (hA : A.valuation (r : Ω) < 1) (hi : i ∈ inertiaGroup Gal(Ω/ℚ) A) :
    i ∈ cycloGalGroup N ∧ A.valuation (l : Ω) = 1 ∧ i ∈ inertiaGroup Gal(Ω/ℚ) A :=
  ⟨decompGroup_le_cycloGalGroup hA hr.of_mul_right (mem_decompGroup_of_mem_inertiaGroup hi),
    hr.of_mul_left.coprime_of_modEq_one.valuation_eq_one hA, hi⟩

/-- Let `O` be the integer ring of a finite extension of ℚ_l, `ψ` a Dirichlet character mod `N` with
values in `O`, and `component l e ψ ν` the locally constant cocycles for `(cyc ^ e ψ)⁻¹` on Gal(Ω/ℚ)
with values in `O / l ^ ν` that vanish at `cmConj` and at those elements of Gal(Ω/ℚ(μ_N)) lying in
an inertia group at a place prime to `l` or in `shaLocalSet l ℚ 1`. At a place `A` above a prime
`r ≡ 1 mod N l` (`A.valuation r < 1`) there is a Frobenius element `σ` with this property: every
cocycle `x` in `component l e ψ ν` that is killed by `l` and zero at `σ` is trivial above `r`
(`IsTrivialAbove x r`: it vanishes on the decomposition group of every place above `r`). -/
lemma exists_isFrob_forall_isTrivialAbove {r : Primes} {A : ClosurePlace} (hr : r ≡ 1 [MOD N * l])
    (hA : A.valuation (r : Ω) < 1) :
    ∃ σ : Gal(Ω/ℚ), IsFrob A r σ ∧
      ∀ x ∈ component l e ψ ν, l • x = 0 → x σ = 0 → IsTrivialAbove x r := by
  let v := ratPlace r.prop
  have hv : v.q = r := q_ratPlace r.prop
  have h_over (A : ClosurePlace) : A.valuation (r : Ω) < 1 → IsPlaceOver A v :=
    isPlaceOver_ratPlace_of_valuation_lt_one r.prop
  obtain ⟨σ, hσ⟩ : ∃ σ : Gal(Ω/ℚ), IsFrob A v.q σ := (h_over A hA).exists_isFrob Gal(Ω/ℚ)
  refine ⟨σ, by rwa [← hv], fun x hx h_tors hxσ B hB ↦ ?_⟩
  -- `B` is a conjugate `ρ • A`. The zeros of `x` form an open subgroup that contains inertia at
  -- `B` and the Frobenius element `ρ σ ρ⁻¹`, so it contains the decomposition group.
  have hBv : IsPlaceOver B v := h_over B hB
  obtain ⟨ρ, hρ⟩ := (h_over A hA).exists_smul Gal(Ω/ℚ) hBv
  have h_frob : IsFrob B v.q (ρ * σ * ρ⁻¹) := by
    rw [← hρ]
    exact hσ.conj ρ
  have h_inertia (i : Gal(Ω/ℚ)) (hi : i ∈ inertiaGroup Gal(Ω/ℚ) B) : x i = 0 := by
    obtain ⟨h_fix, h_val, -⟩ := mem_cycloGalGroup_and_valuation_eq_one hr hB hi
    have h_off_l : i ∈ inertiaAbove (placesDividing ℚ l)ᶜ :=
      ⟨v, hBv.valuation_natCast_eq_one_iff.1 h_val, B, hBv, hi⟩
    exact apply_eq_zero_of_mem_vanishingCocycles hx (.inr ⟨h_fix, .inl h_off_l⟩)
  -- `σ` fixes the `N l`-th roots of unity, so it fixes the values of `x`, which `l` kills.
  have h_conj : x (ρ * σ * ρ⁻¹) = 0 := by
    have h_fix : σ ∈ cycloGalGroup (N * l) :=
      decompGroup_le_cycloGalGroup hA hr (mem_decompGroup_of_isFrob hσ)
    have h_inv_fix : (cyclotomicPowDirichlet l e ψ σ)⁻¹.val • x ρ⁻¹ = x ρ⁻¹ :=
      (cyclotomicPowDirichlet_smul_eq_self h_fix (congrFun h_tors ρ⁻¹)).right
    rw [cocycle_conj_eq_smul (apply_mul_of_mem_vanishingCocycles hx) h_inv_fix, hxσ, smul_zero]
  exact hBv.decompGroup_le h_frob (openCocycleKer hx).isOpen' h_inertia h_conj

/-- Suppose no `m` points detect the cocycles in `component`: for every `γ : Fin m → Gal(Ω/ℚ)` some
non-zero `x` in `component` vanishes at all `γ i`. Then for every set `T` of at most `m` primes
`≡ 1 mod N l` some non-zero `z` in `component`, killed by `l`, is trivial above every prime of `T`
(it vanishes on the decomposition groups of the places above them). -/
lemma exists_ne_zero_forall_isTrivialAbove {m : ℕ}
    (h_blind : ∀ γ : Fin m → Gal(Ω/ℚ), ∃ x ∈ component l e ψ ν, (∀ i : Fin m, x (γ i) = 0) ∧ x ≠ 0)
    {T : Finset Primes} (hT : ∀ r ∈ T, r ≡ 1 [MOD N * l]) (h_card : #T ≤ m) :
    ∃ z ∈ component l e ψ ν, z ≠ 0 ∧ l • z = 0 ∧ ∀ r ∈ T, IsTrivialAbove z r := by
  -- Some `x ≠ 0` vanishes at the Frobenius elements `σ r`, `r ∈ T`, that detect triviality above
  -- `r`.
  choose place h_place using exists_place_above
  have h_detect : ∀ r : Primes, r ≡ 1 [MOD N * l] → ∃ σ : Gal(Ω/ℚ), IsFrob (place r) r σ ∧
      ∀ x ∈ component l e ψ ν, l • x = 0 → x σ = 0 → IsTrivialAbove x r :=
    fun r hr ↦ exists_isFrob_forall_isTrivialAbove hr (h_place r)
  choose! σ _hσ_frob hσ using h_detect
  obtain ⟨x, hx, hx_zero, hx_ne⟩ := h_blind fun i ↦ σ T.toList[i]!
  -- Replace `x` by its last non-zero multiple `l ^ k • x`.
  obtain ⟨k, hk, hk_succ⟩ : ∃ k : ℕ, l ^ k • x ≠ 0 ∧ l ^ (k + 1) • x = 0 :=
    exists_not_and_succ_of_not_zero_of_exists (p := fun k ↦ l ^ k • x = 0) (by simpa using hx_ne)
      ⟨ν, funext fun g ↦ nsmul_quot_eq_zero dvd_rfl (x g)⟩
  have h_tors : l • l ^ k • x = 0 := by rwa [← mul_nsmul]
  refine ⟨l ^ k • x, nsmul_mem hx _, hk, h_tors,
    fun r hr ↦ hσ r (hT r hr) _ (nsmul_mem hx _) h_tors ?_⟩
  have h_index : T.toList.idxOf r < m :=
    (List.idxOf_lt_length_iff.2 (mem_toList.2 hr)).trans_le (by rwa [length_toList])
  have hxσ : x (σ r) = 0 := by simpa [hr] using hx_zero ⟨_, h_index⟩
  simp [hxσ]

/-- Reciprocity modulo `l`. Let `a ≡ 1 mod N` be prime to `l`, with `2`, `φ (N l)` and `a ^ e - 1`
units of `O`. Let `z` in `component`, killed by `l`, be trivial above every prime of `T` but not
above a prime `r ≡ 1 mod N l`. Then a dual cocycle `y` for `cyc ^ (e + 1) ψ`, killed by `l`, that
vanishes on `inertiaOff N l (insert r T)`, vanishes on `inertiaOff N l T`. -/
lemma mem_vanishingCocycles_of_mem_insert {a m : ℕ} (ha : a ≡ 1 [MOD N]) (hla : l.Coprime a)
    (h_two : IsUnit (2 : O)) (h_totient : IsUnit (φ (N * l) : O)) (h_pow : IsUnit (a ^ e - 1 : O))
    {T : Finset Primes} {r : Primes} (hr : r ≡ 1 [MOD N * l])
    {z : Gal(Ω/ℚ) → QuotSpan (l ^ ν : O)} (hz : z ∈ component l e ψ ν) (hz_tors : l • z = 0)
    (hzT : ∀ t ∈ T, IsTrivialAbove z t) (hzr : ¬IsTrivialAbove z r)
    {y : Gal(Ω/ℚ) → QuotSpan (l ^ m : O)}
    (hy : y ∈ vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
      (inertiaOff N l (insert r T)))
    (hy_tors : l • y = 0) :
    y ∈ vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
      (inertiaOff N l T) := by
  -- Local constancy and the cocycle identity come from `hy`; it remains to show that `y` vanishes
  -- on the inertia groups of the places above neither `l` nor a prime of `T`.
  suffices hy_zero : ∀ τ ∈ inertiaOff N l T, y τ = 0 by
    obtain ⟨hy_const, hy_cocycle, -⟩ := hy
    exact ⟨hy_const, hy_cocycle, hy_zero⟩
  rintro τ ⟨A, ⟨h_fix, h_val, hτ⟩, hA⟩
  by_cases hAr : A.valuation (r : Ω) < 1
  · obtain ⟨σ, hσ, h_detect⟩ := exists_isFrob_forall_isTrivialAbove (e := e) (ψ := ψ) (ν := ν) hr
      hAr
    -- A place that is not above `r` lies above no prime of `insert r T`, or `z` is trivial there.
    have h_away (B : ClosurePlace) (hB : B.valuation (r : Ω) = 1) :
        (∀ t ∈ insert r T, ¬B.valuation (t : Ω) < 1) ∨
          ∀ g ∈ decompGroup Gal(Ω/ℚ) B, z g = 0 := by
      rw [or_iff_not_imp_right, forall_mem_insert]
      exact fun h_nontrivial ↦ ⟨hB.not_lt, fun t ht hBt ↦ h_nontrivial (hzT t ht B hBt)⟩
    -- `z σ ≠ 0`, since `σ` detects triviality above `r`.
    have hzσ : (2 * (a ^ e - 1) : O) • z σ ≠ 0 :=
      (h_two.mul h_pow).smul_eq_zero.ne.2 fun h_zero ↦ hzr (h_detect z hz hz_tors h_zero)
    exact reciprocity_mod_ell hla ha hAr hσ hz h_totient hr hz_tors hy (congrFun hy_tors) hτ
      h_away hzσ
  · -- `A` lies above neither `r` nor a prime of `T`, so `hy` applies.
    exact apply_eq_zero_of_mem_vanishingCocycles hy
      ⟨A, ⟨h_fix, h_val, hτ⟩, (forall_mem_insert r T _).2 ⟨hAr, hA⟩⟩

/-- Let `v_l(X) = X.factorization l`. If `l ^ (v_l(X) + 1)` divides `X ≠ 0` in `O`, then `l` is a
unit of `O`: it divides the part of `X` prime to `l`. -/
lemma isUnit_natCast_of_pow_factorization_succ_dvd (hX : X ≠ 0)
    (h_dvd : (l ^ (X.factorization l + 1) : O) ∣ X) :
    IsUnit (l : O) := by
  -- Write `X = l ^ v_l(X) * X'`; cancelling `l ^ v_l(X)` gives `l ∣ X'`, and `X'` is prime to `l`.
  nth_rw 2 [← X.ordProj_mul_ordCompl_eq_self l] at h_dvd
  have h_dvd_compl : (l : O) ∣ (ordCompl[l] X : ℕ) := by
    simpa [pow_succ, NeZero.ne, mul_dvd_mul_iff_left] using h_dvd
  exact (X.coprime_ordCompl L.out hX).cast.isUnit_of_dvd h_dvd_compl

lemma finite_component : Finite (component l e ψ ν) :=
  finite_vanishingCocycles (n := ν)
    (fun g y ↦ (cyclotomicPowDirichlet_smul_eq_self g.prop (nsmul_quot_eq_zero dvd_rfl y)).right)
    fun _ ⟨h_fix, h_inertia⟩ ↦ .inr ⟨h_fix, .inl h_inertia⟩

/-- There are finitely many cocycles for `cyc ^ e ψ` modulo `l ^ m` that are unramified off `l`
over `ℚ(ζ_N)`. -/
lemma finite_vanishingCocycles_inertiaOff_empty (m : ℕ) :
    Finite (vanishingCocycles (cyclotomicPowDirichlet l e ψ) (QuotSpan (l ^ m : O))
      (inertiaOff N l ∅)) :=
  finite_vanishingCocycles (n := m)
    (fun g y ↦ (cyclotomicPowDirichlet_smul_eq_self g.prop (nsmul_quot_eq_zero dvd_rfl y)).left)
    fun _ ⟨h_fix, _, hv, A, hA, h_inertia⟩ ↦
      ⟨A, ⟨h_fix, hA.valuation_natCast_eq_one_iff.2 hv, h_inertia⟩, nofun⟩

/-- If `cyc ^ e ψ` is odd (value `-1` at `cmConj`) and `2` is a unit of `O`, a non-zero cocycle `z`
in `component` does not vanish on the Galois group over `ℚ(ζ_f)`, that is, this group does not lie
in the open subgroup `openCocycleKer hz` of zeros of `z`. The reason: `z` is zero at `cmConj`, where
the character of `z` has the value `-1`, and `-1 - 1 = -2` is a unit. -/
lemma not_cycloGalGroup_le_openCocycleKer_of_ne_zero (hc : cyclotomicPowDirichlet l e ψ cmConj = -1)
    (h_two : IsUnit (2 : O))
    {z : Gal(Ω/ℚ) → QuotSpan (l ^ ν : O)} (hz : z ∈ component l e ψ ν) (hz_ne : z ≠ 0)
    (f : ℕ) [NeZero f] : ¬cycloGalGroup f ≤ openCocycleKer hz := by
  have h_char : ((cyclotomicPowDirichlet l e ψ)⁻¹ cmConj : O) - 1 = -2 := by norm_num [hc]
  refine not_cycloGalGroup_le_openCocycleKer hz cmConj
    (apply_eq_zero_of_mem_vanishingCocycles hz (Set.mem_insert cmConj _)) ?_ f
  rw [h_char]
  exact h_two.neg.smul_eq_zero.ne.2 hz_ne

/-- Let `cyc ^ e ψ` be odd (value `-1` at `cmConj`) and `2` a unit of `O`. There is a finite set `Q`
of primes `≡ 1 mod f` with this property. Let `y` be a cocycle for the dual character
`cyc ^ (e + 1) ψ` with values in `O / l ^ m`, unramified off `l` over `ℚ(ζ_N)` and not zero on the
Galois group over `ℚ(ζ_f)`, and let `z` be a non-zero cocycle in `component`. Then at some
Frobenius element `σ` at a place above a prime of `Q` neither `y` nor `z` vanishes. -/
lemma exists_finset_forall_exists_isFrob (hc : cyclotomicPowDirichlet l e ψ cmConj = -1)
    (h_two : IsUnit (2 : O)) (m f : ℕ) [NeZero f] :
    ∃ Q : Finset Primes, (∀ r ∈ Q, r ≡ 1 [MOD f]) ∧
      ∀ (y : vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
          (inertiaOff N l ∅)) (z : component l e ψ ν),
        ¬cycloGalGroup f ≤ openCocycleKer y.prop → z ≠ 0 →
          ∃ r ∈ Q, ∃ (A : ClosurePlace) (σ : Gal(Ω/ℚ)),
            A.valuation (r : Ω) < 1 ∧ IsFrob A r σ ∧ y.val σ ≠ 0 ∧ z.val σ ≠ 0 := by
  -- Choose a prime for each pair; there are finitely many pairs.
  have h_finite_y : Finite (vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ)
      (QuotSpan (l ^ m : O)) (inertiaOff N l ∅)) := finite_vanishingCocycles_inertiaOff_empty m
  have h_finite_z : Finite (component l e ψ ν) := finite_component
  have h_pair (y : {y : vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ)
      (QuotSpan (l ^ m : O)) (inertiaOff N l ∅) // ¬cycloGalGroup f ≤ openCocycleKer y.prop})
      (z : {z : component l e ψ ν // z ≠ 0}) :
      ∃ q : Primes, q ≡ 1 [MOD f] ∧ ∃ (A : ClosurePlace) (σ : Gal(Ω/ℚ)),
        A.valuation (q : Ω) < 1 ∧ IsFrob A q σ ∧ σ ∉ openCocycleKer y.val.prop ∧
          σ ∉ openCocycleKer z.val.prop :=
    exists_isFrob_notMem f y.prop (not_cycloGalGroup_le_openCocycleKer_of_ne_zero hc h_two
      z.val.prop (Subtype.coe_ne_coe.2 z.prop) f)
  choose q hq hq_frob using h_pair
  refine ⟨(Set.finite_range (uncurry q)).toFinset, fun r hr ↦ ?_, fun y z hy hz ↦ ?_⟩
  · obtain ⟨⟨y, z⟩, rfl⟩ : r ∈ Set.range (uncurry q) := (Set.Finite.mem_toFinset _).1 hr
    exact hq y z
  · have h_mem : q ⟨y, hy⟩ ⟨z, hz⟩ ∈ (Set.finite_range (uncurry q)).toFinset :=
      (Set.Finite.mem_toFinset _).2 ⟨(⟨y, hy⟩, ⟨z, hz⟩), rfl⟩
    exact ⟨q ⟨y, hy⟩ ⟨z, hz⟩, h_mem, hq_frob ⟨y, hy⟩ ⟨z, hz⟩⟩

omit [Fact l.Prime] [IsDomain O] [IsDiscreteValuationRing O] [PadicIntegerRing O l] in
/-- A cocycle unramified off `l` over `ℚ(ζ_N)` vanishes on inertia above a prime `≡ 1 mod N l`. -/
lemma apply_eq_zero_of_mem_inertiaGroup {M : Type} [AddCommGroup M] [Module O M]
    {χ : Gal(Ω/ℚ) →* Oˣ} {y : Gal(Ω/ℚ) → M} (hy : y ∈ vanishingCocycles χ M (inertiaOff N l ∅))
    {r : Primes} (hr : r ≡ 1 [MOD N * l]) {A : ClosurePlace} (hA : A.valuation (r : Ω) < 1)
    {ι : Gal(Ω/ℚ)} (hι : ι ∈ inertiaGroup Gal(Ω/ℚ) A) : y ι = 0 :=
  apply_eq_zero_of_mem_vanishingCocycles hy
    ⟨A, mem_cycloGalGroup_and_valuation_eq_one hr hA hι, nofun⟩

variable (l e ψ) in
/-- A finite set `T` of primes is tight at level `m` when its primes are `≡ 1 mod N l` and every
cocycle for the dual character `cyc ^ (e + 1) ψ` with values in `O / l ^ m` that is killed by `l`
and vanishes on `inertiaOff N l T` (unramified over `ℚ(ζ_N)` off `l` and `T`) also vanishes on
`inertiaOff N l ∅` (unramified off `l`). -/
private def IsTight (m : ℕ) (T : Finset Primes) : Prop :=
  (∀ r ∈ T, r ≡ 1 [MOD N * l]) ∧
    ∀ y ∈ vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
        (inertiaOff N l T), l • y = 0 →
        y ∈ vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
          (inertiaOff N l ∅)

private lemma IsTight.modEq_one {m : ℕ} {T : Finset Primes} (hT : IsTight l e ψ m T) :
    ∀ r ∈ T, r ≡ 1 [MOD N * l] :=
  hT.1

/-- For a tight set `T`, a dual cocycle killed by `l` and unramified off `l` and `T` is unramified
off `l`. -/
private lemma IsTight.mem_vanishingCocycles_of_nsmul_eq_zero {m : ℕ} {T : Finset Primes}
    (hT : IsTight l e ψ m T) {y : Gal(Ω/ℚ) → QuotSpan (l ^ m : O)}
    (hy : y ∈ vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
      (inertiaOff N l T))
    (hy_tors : l • y = 0) :
    y ∈ vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
      (inertiaOff N l ∅) :=
  hT.2 y hy hy_tors

/-- Reciprocity keeps a set tight. Let `a ≡ 1 mod N` be prime to `l`, with `2`, `φ (N l)` and
`a ^ e - 1` units of `O`. If `T` is tight and some `z` in `component`, killed by `l`, is trivial
above every prime of `T` but not above a prime `r ≡ 1 mod N l`, then `insert r T` is tight. -/
private lemma IsTight.insert {a m : ℕ} (ha : a ≡ 1 [MOD N]) (hla : l.Coprime a)
    (h_two : IsUnit (2 : O)) (h_totient : IsUnit (φ (N * l) : O)) (h_pow : IsUnit (a ^ e - 1 : O))
    {T : Finset Primes} (hT : IsTight l e ψ m T) {r : Primes} (hr : r ≡ 1 [MOD N * l])
    {z : Gal(Ω/ℚ) → QuotSpan (l ^ ν : O)} (hz : z ∈ component l e ψ ν) (hz_tors : l • z = 0)
    (hzT : ∀ t ∈ T, IsTrivialAbove z t) (hzr : ¬IsTrivialAbove z r) :
    IsTight l e ψ m (insert r T) := by
  refine ⟨(forall_mem_insert r T _).2 ⟨hr, hT.modEq_one⟩, fun y hy hy_tors ↦ ?_⟩
  -- By reciprocity modulo `l`, `y` is unramified off `l` and `T`.
  have hy_T : y ∈ vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
      (inertiaOff N l T) :=
    mem_vanishingCocycles_of_mem_insert ha hla h_two h_totient h_pow hr hz hz_tors hzT hzr hy
      hy_tors
  exact hT.mem_vanishingCocycles_of_nsmul_eq_zero hy_T hy_tors

/-- Kolyvagin's descent. Suppose no `m` points detect the cocycles in `component l e ψ ν`; let
`a ≡ 1 mod N` be prime to `l` with `2`, `φ (N l)`, `a ^ e - 1` units. Let `κ` be a Kolyvagin system
for `cyc ^ (e + 1) ψ` in `O / l ^ m` over the primes of `Q` (all `≡ 1 mod a N l ^ m`), with
auxiliary prime `p`, zero at `γ` (`cyc ^ (e + 1) ψ (γ) - 1` a unit), and `hQ_frob` supplying
detecting Frobenius elements. If `i ≤ m` and `S ⊆ Q` has at most `i` primes with `insert p S` tight,
`l ^ i • κ S` is unramified off `l`. -/
private lemma nsmul_mem_vanishingCocycles_of_isTight {a m : ℕ} [NeZero a] (ha : a ≡ 1 [MOD N])
    (hla : l.Coprime a) (h_two : IsUnit (2 : O)) (h_totient : IsUnit (φ (N * l) : O))
    (h_pow : IsUnit (a ^ e - 1 : O))
    (h_blind : ∀ δ : Fin m → Gal(Ω/ℚ),
      ∃ x ∈ component l e ψ ν, (∀ j : Fin m, x (δ j) = 0) ∧ x ≠ 0)
    {γ : Gal(Ω/ℚ)} (hγ_unit : IsUnit (cyclotomicPowDirichlet l (e + 1) ψ γ - 1 : O))
    {Q : Finset Primes} (hQ_mod : ∀ r ∈ Q, r ≡ 1 [MOD a * (N * l ^ m)])
    (hQ_frob : ∀ (y : vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
          (inertiaOff N l ∅)) (z : component l e ψ ν),
        ¬cycloGalGroup (a * (N * l ^ m)) ≤ openCocycleKer y.prop → z ≠ 0 →
          ∃ r ∈ Q, ∃ (A : ClosurePlace) (σ : Gal(Ω/ℚ)),
            A.valuation (r : Ω) < 1 ∧ IsFrob A r σ ∧ y.val σ ≠ 0 ∧ z.val σ ≠ 0)
    {p : Primes} {κ : Finset Primes → Gal(Ω/ℚ) → QuotSpan (l ^ m : O)}
    (hκ : IsKolyvaginSystem (cyclotomicPowDirichlet l (e + 1) ψ) γ N l p Q κ) {i : ℕ} (hi : i ≤ m) :
    ∀ S ⊆ Q, #S ≤ i → IsTight l e ψ m (insert p S) →
      l ^ i • κ S ∈ vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
        (inertiaOff N l ∅) := by
  -- Descent on `i`, from `i = m`, where `l ^ m` kills the coefficients.
  induction hi using decreasingInduction with
  | self =>
    intro S _ _ _
    simp [show l ^ m • κ S = 0 from funext fun g ↦ nsmul_quot_eq_zero dvd_rfl (κ S g)]
  | of_succ i hi ih =>
    intro S hS h_card h_tight
    suffices h_tors : l • l ^ i • κ S = 0 from
      h_tight.mem_vanishingCocycles_of_nsmul_eq_zero (nsmul_mem (hκ.mem_vanishingCocycles S hS) _)
        h_tors
    by_contra h_ne
    -- If `y = l ^ (i + 1) • κ S` is not zero, it is not zero on the Galois group over
    -- `ℚ(ζ_{a N l ^ m})`, because `y γ = 0` and `cyc ^ (e + 1) ψ (γ) - 1` is a unit.
    let y : vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
        (inertiaOff N l ∅) :=
      ⟨l ^ (i + 1) • κ S, ih S hS h_card.step h_tight⟩
    have hy_ne : l ^ (i + 1) • κ S ≠ 0 := by rwa [← mul_nsmul] at h_ne
    have hyγ : (l ^ (i + 1) • κ S) γ = 0 := by simp [hκ.apply_eq_zero S hS]
    have hy : ¬cycloGalGroup (a * (N * l ^ m)) ≤ openCocycleKer y.prop :=
      not_cycloGalGroup_le_openCocycleKer y.prop γ hyγ (hγ_unit.smul_eq_zero.ne.2 hy_ne) _
    -- Some `w ≠ 0` in `component`, killed by `l`, is trivial above `p` and the primes of `S`.
    obtain ⟨w, hw, hw_ne, hw_tors, hw_triv⟩ := exists_ne_zero_forall_isTrivialAbove h_blind
      h_tight.modEq_one ((card_insert_le p S).trans (Nat.succ_le_of_lt (h_card.trans_lt hi)))
    -- The prime `r` of the pair `(y, w)` is new (`w` is not trivial above it); the set stays tight.
    obtain ⟨r, hrQ, A, σ, hA, hσ, hyσ, hwσ⟩ := hQ_frob y ⟨w, hw⟩ hy (Subtype.coe_ne_coe.1 hw_ne)
    have h_level : N * l ∣ N * l ^ m := mul_dvd_mul_left N (dvd_pow_self l (Nat.ne_zero_of_lt hi))
    have hr : r ≡ 1 [MOD N * l] := (hQ_mod r hrQ).of_dvd (h_level.mul_left a)
    have hwr : ¬IsTrivialAbove w r := fun h_triv ↦
      hwσ (h_triv A hA σ (mem_decompGroup_of_isFrob hσ))
    have hrS : r ∉ S := fun hrS ↦ hwr (hw_triv r (mem_insert_of_mem hrS))
    have h_tight_next : IsTight l e ψ m (insert p (insert r S)) := by
      rw [insert_comm]
      exact h_tight.insert ha hla h_two h_totient h_pow hr hw hw_tors hw_triv hwr
    have h_next : l ^ (i + 1) • κ (insert r S) ∈ vanishingCocycles
        (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O)) (inertiaOff N l ∅) :=
      ih _ (insert_subset hrQ hS) ((card_insert_le r S).trans (Nat.succ_le_succ h_card))
        h_tight_next
    -- Hence `y σ = l ^ (i + 1) • κ (insert r S) ι = 0`, against the choice of `σ`.
    obtain ⟨ι, hι, h_eq⟩ := hκ.exists_mem_inertiaGroup_eq S hS r hrQ hrS A σ hσ hA
    refine hyσ ?_
    calc l ^ (i + 1) • κ S σ = (l ^ (i + 1) • κ (insert r S)) ι := by rw [← h_eq, Pi.smul_apply]
      _ = 0 := apply_eq_zero_of_mem_inertiaGroup h_next hr hA hι

/-- The Kolyvagin–Rubin bound, from the Euler system of Gauss sums. Let `X ≠ 0` satisfy
`IsStickelbergerBound N e X`, a divisibility for each prime plus a congruence for the Stickelberger
sums. Let `cyc ^ e ψ` be odd (value `-1` at `cmConj`), `e ≠ 0` and `l > N + e + 3`. Then there are
`v_l(X) + 1` elements `γ i` of the Galois group, where `v_l(X) = X.factorization l`, such that a
cocycle in `component l e ψ ν` vanishing at all of them is zero. That space consists of cocycles
`Gal(Ω/ℚ) → O/l^ν` for `(cyc^e ψ)⁻¹` under local conditions.

It is used instead of the Iwasawa main conjecture proved by Mazur and Wiles: for l > N + e + 3 it
bounds, at finite level, the number of Galois elements needed to detect the cocycles. -/
lemma exists_detecting_points_component (h_bound : IsStickelbergerBound N e X)
    (hc : cyclotomicPowDirichlet l e ψ cmConj = -1) (he_ne_zero : e ≠ 0) (hX : X ≠ 0)
    (hl : N + e + 3 < l) :
    ∃ γ : Fin (X.factorization l + 1) → Gal(Ω/ℚ),
      ∀ x ∈ component l e ψ ν, (∀ i : Fin (X.factorization l + 1), x (γ i) = 0) → x = 0 := by
  -- Suppose no `m = v_l(X) + 1` points detect the cocycles. Then for any `m` primes `≡ 1 mod N l`
  -- some non-zero cocycle killed by `l` is trivial above all of them. By reciprocity this bounds
  -- the ramification of Kolyvagin's cocycles `κ S`; by descent `κ ∅` is unramified at `p`, so that
  -- `l ^ m ∣ X` in `O`.
  by_contra! h_blind
  set m : ℕ := X.factorization l + 1
  have h_two : IsUnit (2 : O) := isUnit_two_of_two_lt (by lia)
  have h_totient : IsUnit (φ (N * l) : O) := isUnit_totient_mul (by lia)
  obtain ⟨a, ha, hla, h_pow, h_pow_succ⟩ :=
    exists_modEq_one_coprime_isUnit_pow_sub_one (O := O) he_ne_zero hl
  have ha_ne_zero : NeZero a := ⟨ne_zero_of_coprime hla⟩
  have h_level : N * l ∣ N * l ^ m := mul_dvd_mul_left N (dvd_pow_self l (NeZero.ne m))
  -- At `γ` the dual character has the value `a ^ (e + 1)`.
  obtain ⟨P, hP⟩ := exists_place_above ⟨l, L.out⟩
  obtain ⟨γ, -, hγ⟩ := exists_inertia_cyclotomicPowDirichlet_eq (ψ := ψ) hla ha hP (e + 1)
  have hγ_unit : IsUnit (cyclotomicPowDirichlet l (e + 1) ψ γ - 1 : O) := by rwa [hγ]
  obtain ⟨Q, hQ_mod, hQ_frob⟩ :=
    exists_finset_forall_exists_isFrob (ν := ν) hc h_two m (a * (N * l ^ m))
  -- Choose `z ≠ 0` killed by `l`, and a prime `p ≡ 1` modulo `N l ^ m` and all of `Q` at which `z`
  -- is not trivial.
  obtain ⟨z, hz, hz_ne, hz_tors, -⟩ :=
    exists_ne_zero_forall_isTrivialAbove h_blind (T := ∅) (by simp) bot_le
  have h_prod_ne_zero : NeZero (∏ r ∈ Q, (r : ℕ)) := NeZero.of_pos (Q.prod_pos fun r _ ↦ r.prop.pos)
  have hz_visible : ¬cycloGalGroup (N * l ^ m * ∏ r ∈ Q, (r : ℕ)) ≤ openCocycleKer hz :=
    not_cycloGalGroup_le_openCocycleKer_of_ne_zero hc h_two hz hz_ne _
  obtain ⟨p, hp : p ≡ 1 [MOD N * l ^ m * ∏ r ∈ Q, (r : ℕ)], B, τ, hB : B.valuation (p : Ω) < 1,
      hτ : IsFrob B p τ, hzτ : z τ ≠ 0, -⟩ :=
    exists_isFrob_notMem _ hz_visible hz_visible
  have hp_split : p ≡ 1 [MOD N * l] := hp.of_dvd (h_level.mul_right _)
  have h_tight_empty : IsTight l e ψ m ∅ := ⟨by simp, fun y hy _hy_tors ↦ hy⟩
  have hp_tight : IsTight l e ψ m (insert p ∅) :=
    h_tight_empty.insert ha hla h_two h_totient h_pow hp_split hz hz_tors (by simp)
      fun h_triv ↦ hzτ (h_triv B hB τ (mem_decompGroup_of_isFrob hτ))
  -- Kolyvagin's cocycles `κ S` for `S ⊆ Q`; if `κ ∅` is unramified at `B`, then
  -- `cyc ^ (e + 1) ψ (γ) - 1` kills the Stickelberger sum (`h_value`).
  obtain ⟨κ, hκ : IsKolyvaginSystem (cyclotomicPowDirichlet l (e + 1) ψ) γ N l p Q κ, h_value⟩ :=
    exists_isKolyvaginSystem (ψ := ψ) e a γ hQ_mod hp hB
  -- By descent down to `i = 0`, `κ ∅` is unramified off `l`, so it kills inertia at `B`.
  have h_κ_mem : κ ∅ ∈ vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) (QuotSpan (l ^ m : O))
      (inertiaOff N l ∅) := by
    simpa using nsmul_mem_vanishingCocycles_of_isTight ha hla h_two h_totient h_pow h_blind
      hγ_unit hQ_mod hQ_frob hκ (zero_le m) ∅ (empty_subset Q) le_rfl hp_tight
  have h_inertia (ι : Gal(Ω/ℚ)) (hι : ι ∈ inertiaGroup Gal(Ω/ℚ) B) : κ ∅ ι = 0 :=
    apply_eq_zero_of_mem_inertiaGroup h_κ_mem hp_split hB hι
  -- So the Stickelberger sum is `0` modulo `l ^ m`, and `l ^ m ∣ X`.
  have h_sum_zero : ((∑ u : (ZMod (N * l ^ m))ˣ, floorDiff a (ofZMod (N * l ^ m) u) *
      ((u : ZMod (N * l ^ m)).val ^ e * ψ (u : ZMod (N * l ^ m)).val) : O) :
        QuotSpan (l ^ m : O)) = 0 :=
    hγ_unit.smul_eq_zero.1 (h_value h_inertia)
  have h_dvd_mul : (l ^ m : O) ∣ (a ^ (e + 1) - 1) * X := by
    obtain ⟨c, h_eq⟩ := sum_floorDiff_dvd h_bound hc he_ne_zero m ha hla
    simpa only [h_sum_zero, zero_mul, eq_zero_iff_dvd] using h_eq
  have h_dvd : (l ^ m : O) ∣ X := h_pow_succ.dvd_mul_left.1 h_dvd_mul
  -- Then `l` is a unit of `O`, and a unit kills no `z ≠ 0`.
  have hl_unit : IsUnit (l : O) := isUnit_natCast_of_pow_factorization_succ_dvd hX h_dvd
  exact hz_ne (hl_unit.smul_eq_zero.1 (by rwa [Nat.cast_smul_eq_nsmul]))

end ComponentBound

end Selmer.OddPart
