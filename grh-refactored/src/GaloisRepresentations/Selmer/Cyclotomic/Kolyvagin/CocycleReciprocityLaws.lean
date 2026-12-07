module

public import NumberTheory.ClassField.Global.Chebotarev
public import GaloisRepresentations.Selmer.Cyclotomic.Kolyvagin.PrincipalUnitCongruences
public import GaloisRepresentations.Existence.PadicComparison.Descent.TestCategory
public import GaloisRepresentations.Selmer.Cyclotomic.Voronoi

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
## Reciprocity laws for Galois cocycles and finiteness

Places are valuation subrings of `Ω`, and the group Ω^× is written additively. `NumberFields.cycloGalGroup N`
is the Galois group over ℚ(μ_N). The cocycles in `Selmer.OddPart.component l e ψ ν` vanish at
`ClassField.cmConj`. Over ℚ(μ_N) they also vanish on inertia at places prime to `l` and on
`Selmer.shaLocalSet` above `l`.
-/

section ReciprocityLaw

open DiscreteUnits Finset Subgroup QZ MonoidHom NeZero Fact Pointwise Submodule IsLocalRing
  IsPlaceOver

variable {O M : Type} [CommRing O]
  {N l m e q ν : ℕ} [NeZero N] [NeZero m] [Fact l.Prime] [Fact q.Prime]
    [IsDomain O] [IsDiscreteValuationRing O] [PadicIntegerRing O l]
  {ψ : DirichletCharacter O N} {g τ φ : Gal(Ω/ℚ)}
  {B : ClosurePlace} [AddCommGroup M] [Module O M]
  {χ : Gal(Ω/ℚ) →* Oˣ} {s : Set Gal(Ω/ℚ)} {z : Gal(Ω/ℚ) → M} (hz : z ∈ vanishingCocycles χ M s)

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- A map `z` in `vanishingCocycles χ M s` satisfies the cocycle rule
`z (g h) = z g + χ(g) z h`. -/
lemma apply_mul_of_mem_vanishingCocycles (hz : z ∈ vanishingCocycles χ M s)
    (g h : Gal(Ω/ℚ)) : z (g * h) = z g + (χ g).val • z h :=
  hz.2.1 g h

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- A map `z` in `vanishingCocycles χ M s` is locally constant. -/
private lemma isLocallyConstant_of_mem_vanishingCocycles (hz : z ∈ vanishingCocycles χ M s) :
    IsLocallyConstant z :=
  hz.1

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- A map `z` in `vanishingCocycles χ M s` vanishes on `s`. -/
lemma apply_eq_zero_of_mem_vanishingCocycles (hz : z ∈ vanishingCocycles χ M s)
    {g : Gal(Ω/ℚ)} (hg : g ∈ s) : z g = 0 :=
  hz.2.2 g hg

/-- A Frobenius element `σ` at the place `A` lies in the decomposition group of `A`. -/
lemma mem_decompGroup_of_isFrob {A : ClosurePlace} {q : ℕ} {σ : Gal(Ω/ℚ)}
    (hσ : IsFrob A q σ) : σ ∈ decompGroup Gal(Ω/ℚ) A :=
  hσ.1

/-- The inertia group of the place `A` lies in its decomposition group. -/
lemma mem_decompGroup_of_mem_inertiaGroup {A : ClosurePlace} {i : Gal(Ω/ℚ)}
    (hi : i ∈ inertiaGroup Gal(Ω/ℚ) A) : i ∈ decompGroup Gal(Ω/ℚ) A :=
  hi.1

/-- Let `g` fix the `N m`-th roots of unity (`g ∈ cycloGalGroup (N * m)`) and let `m • y = 0`.
Then `cyc^e ψ (g)` and its inverse fix `y`. -/
lemma cyclotomicPowDirichlet_smul_eq_self (hg : g ∈ cycloGalGroup (N * m)) {y : M}
    (hy : m • y = 0) :
    (cyclotomicPowDirichlet l e ψ g).val • y = y ∧
      (cyclotomicPowDirichlet l e ψ g)⁻¹.val • y = y := by
  have h_fix {σ : Gal(Ω/ℚ)} (hσ : σ ∈ cycloGalGroup (N * m)) :
      (cyclotomicPowDirichlet l e ψ σ).val • y = y := by
    simpa using cyclotomicPowDirichlet_smul (a := 1) (by simp [mem_ker.1 hσ]) hy
  exact ⟨h_fix hg, by simpa using h_fix (inv_mem hg)⟩

/-- The open subgroup `{g | z g = 0}` of zeros of a map `z` in `vanishingCocycles χ M s` (given by
`hz`): it is a subgroup by the cocycle rule, and open since `z` is locally constant. -/
noncomputable def openCocycleKer : OpenSubgroup Gal(Ω/ℚ) :=
  OpenSubgroup.mk (cocycleKer χ hz.2.1) (hz.1 {0})

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- Let `z` be in `vanishingCocycles χ M s`, with `z γ = 0` and `(χ γ - 1) • z ≠ 0`. Then `z` does
not vanish on the Galois group over ℚ(μ_f), for any `f ≠ 0`. -/
lemma not_cycloGalGroup_le_openCocycleKer (γ : Gal(Ω/ℚ)) (hγ : z γ = 0)
    (h_ne : ((χ γ).val - 1) • z ≠ 0) (f : ℕ) [NeZero f] :
    ¬cycloGalGroup f ≤ openCocycleKer hz := by
  -- If `z` vanishes on `cycloGalGroup f`, it kills all commutators, so Sah's lemma gives
  -- `(χ γ - 1) • z g = (χ g - 1) • z γ`; and `z γ = 0`.
  refine fun h_le ↦ h_ne (funext fun g ↦ ?_)
  have h_comm_mem : (γ * g)⁻¹ * (g * γ) ∈ cycloGalGroup f := by simp [mul_right_comm]
  simpa [hγ] using sah (apply_mul_of_mem_vanishingCocycles hz) γ g (h_le h_comm_mem)

omit [IsDomain O] [IsDiscreteValuationRing O] [PadicIntegerRing O l] in
/-- Let `M` be finite, let ℚ(μ_{N l^n}) trivialise the action through `χ`, and let `s` contain
the inertia over ℚ(μ_N) at all non-trivial places prime to `l`. Then there are finitely many
locally constant cocycles for `χ` that vanish on `s`. -/
lemma finite_vanishingCocycles [Finite M] {n : ℕ}
    (h_triv : ∀ g : cycloGalGroup (N * l ^ n), ∀ {y : M}, (χ g).val • y = y)
    (hs : ↑(cycloGalGroup N) ∩ inertiaAbove (placesDividing ℚ l)ᶜ ⊆ s) :
    Finite (vanishingCocycles χ M s) := by
  -- These cocycles are continuous for the discrete topology and unramified outside `N l`, and
  -- there are finitely many such (`selmerZ1.finite_unramified_cocycles`).
  let : TopologicalSpace M := ⊥
  have : DiscreteTopology M := discreteTopology_bot M
  let : MulAction Gal(Ω/ℚ) M := .compHom M χ
  have cont : ContinuousSMul Gal(Ω/ℚ) M :=
    continuousSMul_iff_stabilizer_isOpen.2 fun y ↦ isOpen_mono (fun g hg ↦ h_triv ⟨g, hg⟩) out
  refine (selmerZ1.finite_unramified_cocycles (.of (charRep M χ) cont.1)
    ((finite_natCast_mem N).union (placesDividing ℚ l).toFinite)).subset
    fun z ⟨z_lc, z_cocycle, z_zero⟩ ↦
      ⟨⟨z_lc.continuous, z_cocycle⟩, Submodule.mem_pi.2 fun g hg ↦ z_zero g ?_⟩
  -- Inertia at a place prime to `N l` fixes the `N`-th roots of unity, so `g ∈ s`.
  show g ∈ s
  simp_all [inertiaAbove, Set.subset_def]
  grind [valuation_natCast_eq_one_iff, cyclotomicCharMod_eq_one_of_mem_inertiaGroup]

/-- Let `B` be a place of `Ω` above `l`, and let `a ≡ 1 mod N` be prime to `l`. Then some element
`i` of the inertia group of `B` has `cyc^e ψ (i) = a ^ e`. -/
lemma exists_inertia_cyclotomicPowDirichlet_eq {a : ℕ} (ha : l.Coprime a) (ha_one : a ≡ 1 [MOD N])
    (hB : B.valuation (l : Ω) < 1) (e : ℕ) :
    ∃ i ∈ inertiaGroup Gal(Ω/ℚ) B, (cyclotomicPowDirichlet l e ψ i).val = a ^ e := by
  -- Take `i` in inertia with `l`-adic cyclotomic character `a`.
  obtain ⟨i, hi, cyc_i⟩ := exists_inertia_cyclotomicChar_eq hB ha
  -- It fixes the roots of unity of order the `l`-part of `N`, since `a ≡ 1` modulo that number.
  have fix_l_part : i ∈ cycloGalGroup (ordProj[l] N) := Units.ext <| by
    simp [cyclotomicCharMod_prime_pow_eq, cyc_i,
      (ZMod.natCast_eq_natCast_iff a 1 _).2 (ha_one.of_dvd (N.ordProj_dvd l))]
  -- By rigidity it fixes all `N`-th roots of unity, so `ψ` contributes nothing.
  have hB_compl : B.valuation (ordCompl[l] N : ℕ) = 1 :=
    (N.coprime_ordCompl out (NeZero.ne N)).valuation_eq_one hB
  have fix_N : i ∈ cycloGalGroup N :=
    mem_cycloGalGroup_of_mem_inertiaGroup hi hB_compl (N.ordProj_mul_ordCompl_eq_self l) fix_l_part
  exact ⟨i, hi, by simp [cyclotomicPowDirichlet, cyc_i, mem_ker.1 fix_N]⟩

/-- A cocycle `x ∈ component l e ψ ν` vanishes at every `g` that fixes the `N m`-th roots of unity
and lies in the inertia group of a place `A` of `Ω` prime to `l`, above the place `t` of `ℚ`. -/
private lemma apply_eq_zero_of_mem_inertiaGroup_of_valuation_eq_one
    {x : Gal(Ω/ℚ) → QuotSpan ((l : O) ^ ν)} (hx : x ∈ component l e ψ ν) {A : ClosurePlace}
    {t : FinPlace ℚ} (hA : IsPlaceOver A t) (hA_l : A.valuation l = 1) {g : Gal(Ω/ℚ)}
    (hg : g ∈ cycloGalGroup (N * m)) (hg_inertia : g ∈ inertiaGroup Gal(Ω/ℚ) A) : x g = 0 := by
  have hg_N : g ∈ cycloGalGroup N := cyclotomicCharMod_eq_one_of_dvd ⟨_, rfl⟩ hg
  have hg_off : g ∈ inertiaAbove (placesDividing ℚ l)ᶜ :=
    ⟨t, hA.valuation_natCast_eq_one_iff.1 hA_l, A, hA, hg_inertia⟩
  exact apply_eq_zero_of_mem_vanishingCocycles hx (.inr ⟨hg_N, .inl hg_off⟩)

/-- Let `x ∈ component l e ψ ν` be killed by `m`, let `A` be a place of `Ω` above `l`, and let
`a ≡ 1 mod N` be prime to `l`. Then `(a ^ e - 1) • x g = 0` for every `g` that fixes the `N m`-th
roots of unity and lies in the decomposition group of `A`. -/
private lemma pow_sub_one_smul_apply_eq_zero_of_mem_decompGroup {a : ℕ} (ha : l.Coprime a)
    (ha_one : a ≡ 1 [MOD N]) {x : Gal(Ω/ℚ) → QuotSpan ((l : O) ^ ν)} (hx : x ∈ component l e ψ ν)
    (hx_tors : ∀ g : Gal(Ω/ℚ), m • x g = 0) {A : ClosurePlace} (hA : A.valuation l < 1)
    {g : Gal(Ω/ℚ)} (hg : g ∈ cycloGalGroup (N * m)) (hg_dec : g ∈ decompGroup Gal(Ω/ℚ) A) :
    (a ^ e - 1 : O) • x g = 0 := by
  -- Take `δ` in the inertia group of `A` with `cyc^e ψ (δ) = a ^ e`. The cocycle `x` vanishes on
  -- the commutator of `δ⁻¹` and `g`, so Sah's lemma gives `(Υ δ - 1) • x g = ((Υ g)⁻¹ - 1) • x δ⁻¹`
  -- for `Υ = cyc^e ψ`, and the right side is `0` because `g` acts trivially.
  obtain ⟨δ, hδ_inertia, hδ⟩ := exists_inertia_cyclotomicPowDirichlet_eq (ψ := ψ) ha ha_one hA e
  have hδ_dec : δ ∈ decompGroup Gal(Ω/ℚ) A := mem_decompGroup_of_mem_inertiaGroup hδ_inertia
  have h_comm_mem : (δ⁻¹ * g)⁻¹ * (g * δ⁻¹) ∈
      ↑(cycloGalGroup N) ∩ (inertiaAbove (placesDividing ℚ l)ᶜ ∪ Selmer.shaLocalSet l ℚ 1) :=
    ⟨by simp [mul_comm], .inr ⟨A, by simp_all [mul_comm, mul_mem]⟩⟩
  have h_sah : (((cyclotomicPowDirichlet l e ψ)⁻¹ δ⁻¹).val - 1) • x g =
      (((cyclotomicPowDirichlet l e ψ)⁻¹ g).val - 1) • x δ⁻¹ :=
    sah (apply_mul_of_mem_vanishingCocycles hx) δ⁻¹ g
      (apply_eq_zero_of_mem_vanishingCocycles hx (.inr h_comm_mem))
  simpa [hδ, hx_tors, sub_smul, cyclotomicPowDirichlet_smul_eq_self hg] using h_sah

/-- Let `x ∈ component l e ψ ν` be killed by `m`, let `φ` fix the `N m`-th roots of unity, and let
`σ` act on them by `u ∈ (ℤ/N m)ˣ`. Then `x (σ⁻¹ φ σ) = (u ^ e ψ(u)) • x φ`. -/
private lemma apply_conj_eq_smul_of_cyclotomicCharMod_eq {x : Gal(Ω/ℚ) → QuotSpan ((l : O) ^ ν)}
    (hx : x ∈ component l e ψ ν) (hx_tors : ∀ g : Gal(Ω/ℚ), m • x g = 0) {φ σ : Gal(Ω/ℚ)}
    (hφ : φ ∈ cycloGalGroup (N * m)) {u : (ZMod (N * m))ˣ}
    (hσ : cyclotomicCharMod Ω (N * m) σ = u) :
    x (σ⁻¹ * φ * σ⁻¹⁻¹) = (u.val.val ^ e * ψ u.val.val : O) • x φ := by
  -- The cocycle rule gives `x (σ⁻¹ φ σ) = Υ⁻¹ (σ⁻¹) • x φ = Υ σ • x φ` for `Υ = cyc^e ψ`, as `φ`
  -- acts trivially.
  have h_fix : ((cyclotomicPowDirichlet l e ψ)⁻¹ φ).val • x σ⁻¹⁻¹ = x σ⁻¹⁻¹ := by
    simp [cyclotomicPowDirichlet_smul_eq_self hφ (hx_tors _)]
  have h_cyc : (cyclotomicCharMod Ω (N * m) σ).val = (u.val.val : ℕ) := by simp [hσ]
  rw [cocycle_conj_eq_smul (apply_mul_of_mem_vanishingCocycles hx) h_fix]
  simpa using cyclotomicPowDirichlet_smul h_cyc (hx_tors φ)

/-- Let `x ∈ component l e ψ ν` be killed by `m`, and let `σ` fix the `N m`-th roots of unity and
satisfy `σ * σ = 1`. Then `2 • x σ = 0`. -/
private lemma two_smul_apply_eq_zero_of_mul_self_eq_one {x : Gal(Ω/ℚ) → QuotSpan ((l : O) ^ ν)}
    (hx : x ∈ component l e ψ ν) (hx_tors : ∀ g : Gal(Ω/ℚ), m • x g = 0) {σ : Gal(Ω/ℚ)}
    (hσ : σ ∈ cycloGalGroup (N * m)) (hσ_sq : σ * σ = 1) :
    (2 : O) • x σ = 0 := by
  -- `σ` acts trivially on `x σ`, so the cocycle rule gives `x (σ * (σ * σ)) = 3 • x σ`, while
  -- `σ * (σ * σ) = σ`.
  have h_val : x (σ * (σ * σ)) = x σ := by rw [hσ_sq, mul_one]
  simpa [apply_mul_of_mem_vanishingCocycles hx, hx_tors, two_smul,
    cyclotomicPowDirichlet_smul_eq_self hσ] using h_val

/-- Let `s u ∈ Gal(Ω/ℚ)` act on the `N m`-th roots of unity by `u ∈ (ℤ/N m)ˣ`, and let the
decomposition group of the place `B` fix them. If `w u` is a place of `ℚ(μ_{N m})` below
`(s u)⁻¹ • B` for each `u`, then the places `w u` are pairwise distinct. -/
private lemma injective_of_forall_isPlaceOver_inv_smul {s : (ZMod (N * m))ˣ → Gal(Ω/ℚ)}
    (hs : ∀ u : (ZMod (N * m))ˣ, cyclotomicCharMod Ω (N * m) (s u) = u)
    (dec_B : decompGroup Gal(Ω/ℚ) B ≤ cycloGalGroup (N * m))
    {w : (ZMod (N * m))ˣ → FinPlace (fixedFieldOf (cycloGalGroup (N * m)))}
    (hw : ∀ u : (ZMod (N * m))ˣ, IsPlaceOver ((s u)⁻¹ • B) (w u)) :
    Function.Injective w := by
  -- If `w u = w t`, some `g` over ℚ(μ_{N m}) carries `(s t)⁻¹ • B` to `(s u)⁻¹ • B`. Then
  -- `s u * g * (s t)⁻¹` fixes `B`, so it fixes the roots of unity, and `u = t`.
  intro u t hut
  obtain ⟨g, hg⟩ : ∃ g : cycloGalGroup (N * m), (g : Gal(Ω/ℚ)) • (s t)⁻¹ • B = (s u)⁻¹ • B :=
    (hw t).exists_smul (cycloGalGroup (N * m)) (by simpa only [hut] using hw u)
  have h_dec : s u * g * (s t)⁻¹ ∈ decompGroup Gal(Ω/ℚ) B :=
    MulAction.mem_stabilizer_iff.2 (by simp [mul_smul, hg])
  simpa [mem_ker.1, mul_inv_eq_one, hs] using dec_B h_dec

/-- Let `v` be a place of `ℚ` such that every place of `Ω` at which `v.q` is not a unit lies over
`v`, and let `B` be such a place. Let `s u ∈ Gal(Ω/ℚ)` act on the `N m`-th roots of unity by `u`,
and let `w u` be a place of `ℚ(μ_{N m})` below `(s u)⁻¹ • B`. Then every place `t` of `ℚ(μ_{N m})`
at which `v.q` is not a unit is one of the `w u`. -/
private lemma mem_range_of_valuation_lt_one {v : FinPlace ℚ}
    (over_v : ∀ A : ClosurePlace, A.valuation (v.q : Ω) < 1 → IsPlaceOver A v)
    (hB : B.valuation (v.q : Ω) < 1) {s : (ZMod (N * m))ˣ → Gal(Ω/ℚ)}
    (hs : ∀ u : (ZMod (N * m))ˣ, cyclotomicCharMod Ω (N * m) (s u) = u)
    {w : (ZMod (N * m))ˣ → FinPlace (fixedFieldOf (cycloGalGroup (N * m)))}
    (hw : ∀ u : (ZMod (N * m))ˣ, IsPlaceOver ((s u)⁻¹ • B) (w u))
    {t : FinPlace (fixedFieldOf (cycloGalGroup (N * m)))}
    (ht : (placeOver t).valuation (v.q : Ω) < 1) :
    t ∈ Set.range w := by
  -- Some `σ` carries a place above `t` to `B`. With `u` the action of `σ` on the roots of unity,
  -- `(s u)⁻¹ * σ` fixes them, so `(s u)⁻¹ • B` also lies above `t`, and `t = w u`.
  obtain ⟨σ, hσ⟩ : ∃ σ : Gal(Ω/ℚ), σ • placeOver t = B :=
    (over_v _ ht).exists_smul Gal(Ω/ℚ) (over_v B hB)
  let u : (ZMod (N * m))ˣ := cyclotomicCharMod Ω (N * m) σ
  let g : cycloGalGroup (N * m) := ⟨(s u)⁻¹ * σ, (eq_iff _).1 (hs u).symm⟩
  have h_over_g : IsPlaceOver (((s u)⁻¹ * σ : Gal(Ω/ℚ)) • placeOver t) t :=
    t.isPlaceOver_placeOver.smul g
  have h_over : IsPlaceOver ((s u)⁻¹ • B) t := by simpa [← hσ, smul_smul] using h_over_g
  exact ⟨u, (hw u).unique h_over⟩

/-- Artin reciprocity over `K = ℚ(μ_{N m})` at a prime `q ≡ 1 mod N m`, with `φ` a Frobenius at `B`
above `q`. The space `component l e ψ ν` consists of cocycles `Gal(Ω/ℚ) → O/l^ν` for `(cyc^e ψ)⁻¹`
under local conditions, including vanishing at `cmConj` and on inertia over `ℚ(μ_N)` away from `l`.
Let `x` in it be killed by `m`, and let `a ≡ 1 mod N` be prime to `l`. Let `y ∈ Kˣ` be, at each
place prime to `l q`, a unit times the `m`-th power of an element fixed by inertia, unless `x` kills
the decomposition group there. With `s u` acting on `μ_{N m}` by `u`, the orders `k u` of `s u • y`
at `B`, weighted by `u ^ e ψ(u)`, sum to a scalar killing `2 (a ^ e - 1) x φ`. -/
lemma artin_reciprocity_of_mem_component {a : ℕ} (ha : l.Coprime a) (ha_one : a ≡ 1 [MOD N])
    (hB : B.valuation q < 1) (hφ : IsFrob B q φ) {x : Gal(Ω/ℚ) → QuotSpan ((l : O) ^ ν)}
    (hx : x ∈ component l e ψ ν) (hq_one : q ≡ 1 [MOD N * m])
    (hx_tors : ∀ g : Gal(Ω/ℚ), m • x g = 0) {y : DiscreteUnits Ω}
    (hy : ∀ g : cycloGalGroup (N * m), galUnitsRep g y = y)
    (h_away : ∀ A : ValuationSubring Ω, A.valuation (l : Ω) = 1 → A.valuation q = 1 →
      (∃ r : DiscreteUnits Ω,
        A.valuation (y - m • r).toMul = 1 ∧
        ∀ i ∈ inertiaGroup (cycloGalGroup (N * m)) A, galUnitsRep i r = r) ∨
        ∀ g ∈ decompGroup Gal(Ω/ℚ) A, x g = 0)
    {s : (ZMod (N * m))ˣ → Gal(Ω/ℚ)}
    (hs : ∀ u : (ZMod (N * m))ˣ, cyclotomicCharMod Ω (N * m) (s u) = u) :
    ∃ k : (ZMod (N * m))ˣ → ℤ,
      -- (a) `k u` is the order at `B` of the conjugate of `y` by `s u`
      (∀ u : (ZMod (N * m))ˣ, ordRat ℚ B (galUnitsRep (s u) y) = k u) ∧
      -- (b) the weighted sum of these orders kills `2 (a ^ e - 1) • x φ`
      (∑ u : (ZMod (N * m))ˣ, k u * (u.val.val ^ e * ψ u.val.val)) • (2 * (a ^ e - 1) : O) • x φ =
        0 := by
  -- Over `F = ℚ(μ_{N m})`, with group `G`, the map `g ↦ lam (d • x g)` is a character `χ` for each
  -- `lam` with values in `ℚ/ℤ`. Apply Artin's law `sum_ord_smul_frob_eq_zero` to `χ` and `y`: only
  -- the places above `q`, which lie below the conjugates `(s u)⁻¹ • B`, contribute.
  set d : O := 2 * (a ^ e - 1)
  let G : Subgroup Gal(Ω/ℚ) := cycloGalGroup (N * m)
  let F : IntermediateField ℚ Ω := fixedFieldOf G
  -- `v` is the place of `ℚ` at `q`; from here on `q` is `v.q`.
  have hq_place := q_ratPlace (Fact.out : q.Prime)
  have over_v (A : ClosurePlace) := isPlaceOver_ratPlace_of_valuation_lt_one (Fact.out : q.Prime) (A := A)
  generalize h_place : ratPlace (Fact.out : q.Prime) = v at hq_place over_v
  obtain rfl := hq_place
  -- `y` is fixed by `G`, so it comes from `Fˣ`; from here on `y` is that element of `Fˣ`.
  obtain ⟨y, rfl⟩ : ∃ y₀ : Fˣ, (ofBase G Ω (Additive.ofMul y₀) : DiscreteUnits Ω) = y :=
    ((ofBase_bijective G).surjective ⟨y, hy⟩).imp fun _ ↦ congrArg Subtype.val
  -- `q` splits completely in `F`; let `w u` be the place of `F` below `(s u)⁻¹ • B`.
  have dec_B : decompGroup Gal(Ω/ℚ) B ≤ G := decompGroup_le_cycloGalGroup hB hq_one
  have conj_over (u : (ZMod (N * m))ˣ) : IsPlaceOver ((s u)⁻¹ • B) v := (over_v B hB).smul (s u)⁻¹
  let w u := (conj_over u).placeAbove (L := F)
  have hw u := ((conj_over u).placeAbove_spec (L := F)).1
  have split (u : (ZMod (N * m))ˣ) :
      FinPlace.q (w u) = v.q ∧ ordRat F ((s u)⁻¹ • B) = ordRat ℚ ((s u)⁻¹ • B) :=
    ((conj_over u).ramification_in_tower G (hw u)).1
      (decompGroup_le_cycloGalGroup (conj_over u).valuation_q_lt_one hq_one)
  refine ⟨fun u ↦ -((w u).valuation F y).log, fun u ↦ ?_,
    eq_zero_of_forall_hom_eq_zero fun lam ↦ ?_⟩
  · show ordRat ℚ B (unitsRep (s u) (ofBase G Ω (Additive.ofMul y) : DiscreteUnits Ω)) =
      -((w u).valuation F y).log
    simpa [split, ← (conj_over u).ordRat_smul (s u)] using (hw u).ordRat_ofBase (Γ := G) y
  have h_lc : IsLocallyConstant fun g : Gal(Ω/ℚ) ↦ lam (d • x g) :=
    (isLocallyConstant_of_mem_vanishingCocycles hx).comp fun z ↦ lam (d • z)
  let χ : QZChar G := ⟨fun g ↦ lam (d • x g), h_lc.continuous.comp continuous_subtype_val,
    fun g h ↦ by simp [apply_mul_of_mem_vanishingCocycles hx,
      cyclotomicPowDirichlet_smul_eq_self g.prop, hx_tors]⟩
  have torsion : m • χ = 0 := by
    ext
    simp [χ, ← map_nsmul, smul_comm, hx_tors]
  -- `χ` kills complex conjugations `σ`, since `2 • x σ = 0` and `2 ∣ d`.
  have conj_zero (σ : G) (hσ : IsComplexConj σ) : χ.1 σ = 0 := by
    have hσ_sq : (σ : Gal(Ω/ℚ)) * σ = 1 := by simp [← Subgroup.coe_mul, hσ.mul_self]
    simp [χ, d, mul_comm (2 : O), mul_smul,
      two_smul_apply_eq_zero_of_mul_self_eq_one hx hx_tors σ.prop hσ_sq]
  -- Above `l`, `χ` kills the decomposition group, since `(a ^ e - 1) • x g = 0` there.
  have dec_zero (A : ClosurePlace) (hA : A.valuation l < 1) (g : G)
      (hg : (g : Gal(Ω/ℚ)) ∈ decompGroup Gal(Ω/ℚ) A) : χ.1 g = 0 := by
    simp [χ, d, mul_smul,
      pow_sub_one_smul_apply_eq_zero_of_mem_decompGroup ha ha_one hx hx_tors hA g.prop hg]
  -- `χ` is unramified: off `l`, `x` vanishes on inertia over `ℚ(μ_N)`.
  have unramified {A : ClosurePlace} {t : FinPlace ℚ} (hA : IsPlaceOver A t) (g : G)
      (hg : g ∈ inertiaGroup G A) : χ.1 g = 0 := by
    rcases (A.valuation_le_one l).eq_or_lt with h | h
    · simp [χ, apply_eq_zero_of_mem_inertiaGroup_of_valuation_eq_one hx hA h g.prop hg]
    · exact dec_zero A h g (mem_decompGroup_of_mem_inertiaGroup hg)
  -- The places `w u` are all the places of `F` above `q`.
  have unit_q (t : FinPlace F) (ht : t ∉ Set.range w) : (placeOver t).valuation v.q = 1 :=
    eq_of_le_of_not_lt (by simp) fun h ↦ ht (mem_range_of_valuation_lt_one over_v hB hs hw h)
  have hφ_G : φ ∈ G := dec_B (mem_decompGroup_of_isFrob hφ)
  let frob u : G := ⟨(s u)⁻¹ * φ * (s u)⁻¹⁻¹, (normal_ker _).conj_mem _ hφ_G _⟩
  -- The conjugate `frob u` of `φ` is a Frobenius element at `(s u)⁻¹ • B`, above `w u`.
  have frob_isFrob (u : (ZMod (N * m))ˣ) : IsFrob ((s u)⁻¹ • B) (w u).q (frob u) := by
    rw [(split u).left]
    exact hφ.conj (s u)⁻¹
  have reciprocity : ∑ u, -((w u).valuation F y).log • χ.1 (frob u) = 0 := by
    -- `χ` kills complex conjugations, hence the Artin symbol of `y`.
    refine sum_ord_smul_frob_eq_zero torsion
      (abelianLift_artinMap_principalIdele_eq_one χ y conj_zero)
      (injective_of_forall_isPlaceOver_inv_smul hs dec_B hw) hw frob_isFrob
      (fun u ↦ unramified (conj_over u)) fun t ht ↦ ?_
    -- At another place either `χ` kills the decomposition group, or `y` is a unit times an
    -- `m`-th power of an element fixed by inertia.
    have h_over : IsPlaceOver (placeOver t) t := t.isPlaceOver_placeOver
    rcases ((placeOver t).valuation_le_one l).eq_or_lt with h | h
    · rcases h_away _ h (unit_q t ht) with h_unit | h_dec
      · exact .inr ⟨h_unit, unramified h_over.isPlaceOver_below⟩
      · exact .inl ((h_over.artinAt_trivial_iff_decompGroup_le χ).2
          (fun g hg ↦ show χ.1 g = 0 by simp [χ, h_dec g hg]) _)
    · exact .inl ((h_over.artinAt_trivial_iff_decompGroup_le χ).2 (dec_zero _ h) _)
  -- Each `x (frob u)` is `(u ^ e * ψ u) • x φ`, so `reciprocity` is the claim.
  have frob_val (u : (ZMod (N * m))ˣ) : x (frob u) = (u.val.val ^ e * ψ u.val.val : O) • x φ :=
    apply_conj_eq_smul_of_cyclotomicCharMod_eq hx hx_tors hφ_G (hs u)
  rw [← reciprocity]
  simp [sum_smul, χ, frob_val, smul_comm d, mul_smul, ← zsmul_eq_mul]

/-- Hilbert 90 for a cocycle read through `L : M →+ Ωˣ`. Let `κ` be a cocycle for `cyc^(e+1) ψ` with
values in `M`, killed by `l`. Then on the Galois group over ℚ(μ_{N l}) the map `g ↦ L (κ g)` is a
coboundary: `L (κ g) = g • r - r` for some `r ∈ Ωˣ` (the group `Ωˣ` is written additively). -/
private lemma exists_apply_eq_galUnitsRep_sub {κ : Gal(Ω/ℚ) → M} {s : Set Gal(Ω/ℚ)}
    (hκ : κ ∈ vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) M s)
    (hκ_tors : ∀ g : Gal(Ω/ℚ), l • κ g = 0) (L : M →+ DiscreteUnits Ω) :
    ∃ r : DiscreteUnits Ω, ∀ g : cycloGalGroup (N * l), L (κ g) = galUnitsRep g r - r := by
  have h_lc : IsLocallyConstant (L ∘ κ) := (isLocallyConstant_of_mem_vanishingCocycles hκ).comp L
  refine hilbert90_unitsRep ⟨_, h_lc.continuous.comp continuous_subtype_val, fun g h ↦ ?_⟩
  -- `g` fixes the root of unity `L (κ h)` and acts trivially on `κ h`.
  show L (κ (g * h)) = L (κ g) + unitsRep (g : Gal(Ω/ℚ)) (L (κ h))
  rw [cyclotomicCharMod_eq_one_iff.1 g.2]
  · simp [hκ_tors, apply_mul_of_mem_vanishingCocycles hκ, cyclotomicPowDirichlet_smul_eq_self g.2]
  · simp [mul_smul, ← map_nsmul, hκ_tors]

omit [PadicIntegerRing O l] in
/-- Let `z` be an element of `M`, let `b` be a basis of `O ∙ z` over `ZMod l`, and let `j ∈ ZMod l`.
Suppose that for every unit `u` modulo `N l` the vector with coordinates `m i u * j` in the basis
`b`, scaled by `u ^ e ψ(u)`, is `z`. Suppose also that each weighted sum `∑_u m i u u ^ e ψ(u)`
kills a nonzero `c`, and that the totient of `N l` is a unit of `O`. Then `z = 0`. -/
private lemma eq_zero_of_forall_smul_equivFun_symm_eq {z : M} [Module (ZMod l) (O ∙ z)]
    (b : Module.Basis (Fin (Module.finrank (ZMod l) (O ∙ z))) (ZMod l) (O ∙ z))
    (m : Fin (Module.finrank (ZMod l) (O ∙ z)) → (ZMod (N * l))ˣ → ℤ) (j : ZMod l)
    (h_coords : ∀ u : (ZMod (N * l))ˣ,
      (u.val.val ^ e * ψ u.val.val) • b.equivFun.symm (m · u * j) = z)
    {Y : Type} [AddCommGroup Y] [Module O Y] {c : Y} (hc : c ≠ 0)
    (h_kill : ∀ i : Fin (Module.finrank (ZMod l) (O ∙ z)),
      (∑ u : (ZMod (N * l))ˣ, m i u * (u.val.val ^ e * ψ u.val.val : O)) • c = 0)
    (h_totient : IsUnit ((N * l).totient : O)) :
    z = 0 := by
  -- The weighted sums kill `c ≠ 0`, so they lie in the maximal ideal. Summing `h_coords` over the
  -- units `u` gives `t • z = φ(N l) • z` for some `t` in the maximal ideal.
  obtain ⟨t, t_mem, ht⟩ : ∃ t ∈ maximalIdeal O,
      t • z = ∑ i, (∑ u, m i u * (u.val.val ^ e * ψ u.val.val)) • ((j • b i : O ∙ z) : M) :=
    mem_smul_span_singleton.1 <| sum_mem fun i _ ↦
      (maximalIdeal O).smul_mem_smul (fun h ↦ hc (h.smul_eq_zero.1 (h_kill i))) (j • b i).prop
  have unit : IsUnit (t - (N * l).totient) :=
    by_contra fun h ↦ (sub_mem_iff_right _ t_mem).1 h h_totient
  have sum_coords : ∑ u : (ZMod (N * l))ˣ,
      (((u.val.val ^ e * ψ u.val.val) • b.equivFun.symm (m · u * j) : O ∙ z) : M) =
        ∑ u : (ZMod (N * l))ˣ, z :=
    sum_congr rfl fun u _ ↦ h_coords u
  rw [← unit.smul_eq_zero, sub_smul, sub_eq_zero, ht]
  simpa [smul_sum, sum_smul, sum_comm (γ := _ˣ), ← zsmul_eq_mul, Nat.cast_smul_eq_nsmul,
    smul_comm (_ : O)] using sum_coords

/-- Reciprocity modulo `l`, when the totient of `N l` is a unit of `O`. The space
`component l e ψ ν` consists of cocycles `Gal(Ω/ℚ) → O/l^ν` for `(cyc^e ψ)⁻¹` under local
conditions, including vanishing at `cmConj` and on inertia over `ℚ(μ_N)` away from `l`. Let `φ` be a
Frobenius at `B` above a prime `q ≡ 1 mod N l`. Let `l` kill `x ∈ component l e ψ ν` and a cocycle
`κ` for `cyc ^ (e + 1) ψ` zero on `inertiaOff N l T`: the elements over `ℚ(μ_N)` in the inertia
group of a place above neither `l` nor a prime of `T`. Let each place prime to `q` lie above no
prime of `T`, or have its decomposition group killed by `x`. If `2 (a ^ e - 1) x φ ≠ 0` for some
`a ≡ 1 mod N` prime to `l`, then `κ` vanishes on the inertia group of `B`. -/
lemma reciprocity_mod_ell {a : ℕ} (ha : l.Coprime a) (ha_one : a ≡ 1 [MOD N])
    (hB : B.valuation q < 1) (hφ : IsFrob B q φ) {x : Gal(Ω/ℚ) → QuotSpan ((l : O) ^ ν)}
    (hx : x ∈ component l e ψ ν) [Finite M] (h_totient : IsUnit ((N * l).totient : O))
    (hq_one : q ≡ 1 [MOD N * l]) (hx_tors : l • x = 0) {κ : Gal(Ω/ℚ) → M} {T : Finset Nat.Primes}
    (hκ : κ ∈ vanishingCocycles (cyclotomicPowDirichlet l (e + 1) ψ) M (inertiaOff N l T))
    (hκ_tors : ∀ g : Gal(Ω/ℚ), l • κ g = 0) (hτ : τ ∈ inertiaGroup Gal(Ω/ℚ) B)
    (h_away : ∀ A : ValuationSubring Ω, A.valuation (q : Ω) = 1 →
      (∀ r ∈ T, ¬A.valuation r < 1) ∨ ∀ g ∈ decompGroup Gal(Ω/ℚ) A, x g = 0)
    (h_ne : (2 * (a ^ e - 1) : O) • x φ ≠ 0) :
    κ τ = 0 := by
  -- Kummer theory turns each coordinate of `κ` in the `𝔽_l`-space `O ∙ κ τ` into an element
  -- `l • r i` of `ℚ(μ_{N l})`; the orders `m i u` at `B` of its conjugates give the coordinates of
  -- `κ τ`. By `artin_reciprocity_of_mem_component` their weighted sums lie in the maximal ideal, so
  -- `κ τ` is killed by a unit.
  have h_zmodModule : Module (ZMod l) (O ∙ κ τ) :=
    AddCommGroup.zmodModule (by simp [mem_span_singleton, smul_comm, hκ_tors])
  have b := Module.finBasis (ZMod l) (O ∙ κ τ)
  have τ_fix : cyclotomicCharMod Ω (N * l) τ = 1 :=
    mem_ker.1 (decompGroup_le_cycloGalGroup hB hq_one (mem_decompGroup_of_mem_inertiaGroup hτ))
  obtain ⟨v, hv, -, ord_q⟩ := exists_isPlaceOver_prime hB
  choose σ hσ using cyclotomicCharMod_surjective (N * l)
  -- `μ` identifies `ℤ/l` with the `l`-th roots of unity; `τ` moves an `l`-th root `π` of `q`
  -- by `μ j`.
  set μ : ZMod l →+ DiscreteUnits Ω := (rootPowHom Ω l).val with hμ
  obtain ⟨-, μ_range⟩ := (rootPowHom Ω l).property
  obtain ⟨π, hπ⟩ := (ofNeZero (q : Ω) (NeZero.ne _)).exists_nsmul (NeZero.ne l)
  obtain ⟨j, hj⟩ : galUnitsRep τ π - π ∈ μ.range :=
    (μ_range _).2 (DiscreteUnits.ext (by simp [smul_sub, ← map_nsmul, hπ]))
  -- Extend the coordinates, read in `μ_l`, to `M`; by Hilbert 90 `L i ∘ κ` is a coboundary.
  have extend i : ∃ L : M →+ DiscreteUnits Ω, ∀ y hy, L y = μ (b.repr ⟨y, hy⟩ i) := by
    simpa [DFunLike.ext_iff] using
      exists_extend (O ∙ κ τ).subtype.toAddMonoidHom (μ.comp (b.coord i)) (by aesop_cat)
  choose L hL using extend
  have kummer i :
      ∃ r : DiscreteUnits Ω, ∀ g : cycloGalGroup (N * l), L i (κ g) = galUnitsRep g r - r :=
    exists_apply_eq_galUnitsRep_sub hκ hκ_tors (L i)
  choose r hr using kummer
  have reciprocity i : ∃ m : (ZMod (N * l))ˣ → ℤ,
      (∀ u, ordRat ℚ B (galUnitsRep (σ u) (l • r i)) = m u) ∧
      (∑ u, m u * (u.val.val ^ e * ψ u.val.val)) • (2 * (a ^ e - 1) : O) • x φ = 0 := by
    refine artin_reciprocity_of_mem_component ha ha_one hB hφ hx hq_one (congrFun hx_tors)
      (fun g ↦ ?_)
      (fun A hAl hAq ↦ ?_) hσ
    · simp [← add_eq_of_eq_sub (hr i g), ← map_nsmul, hκ_tors]
    · -- At a place off `l` and `T` the cocycle `κ` kills inertia, which therefore fixes `r i`.
      refine (h_away A hAq).imp_left fun off_T ↦ ⟨r i, by simp, fun g hg ↦ ?_⟩
      have hκ_g : κ g = 0 := apply_eq_zero_of_mem_vanishingCocycles hκ
        ⟨A, ⟨cyclotomicCharMod_eq_one_of_dvd (N.dvd_mul_right l) g.prop, hAl, hg⟩, off_T⟩
      simp [← sub_eq_zero, ← hr, hκ_g]
  choose m hm m_sum using reciprocity
  -- For each `u`, the `m i u * j` are the coordinates of `κ τ` up to the weight `u ^ e * ψ u`.
  have coords (u : (ZMod (N * l))ˣ) :
      (u.val.val ^ e * ψ u.val.val) • b.equivFun.symm (m · u * j) = κ τ := by
    have cyc_u : (cyclotomicCharMod Ω (N * l) (σ u)).val = u.val.val := by simp [hσ]
    have κ_conj :
        κ ((σ u)⁻¹ * τ * (σ u)⁻¹⁻¹) = (cyclotomicPowDirichlet l (e + 1) ψ (σ u)⁻¹).val • κ τ :=
      cocycle_conj_eq_smul (apply_mul_of_mem_vanishingCocycles hκ)
        (cyclotomicPowDirichlet_smul_eq_self τ_fix (hκ_tors _)).left
    let y : O ∙ κ τ := ⟨_, mem_span_singleton.2 ⟨_, κ_conj.symm⟩⟩
    -- `l • (m i u • π - σ u • r i)` is a unit at `B`, so `τ` moves `m i u • π - σ u • r i` by a
    -- principal unit; it moves it by the root of unity `μ (m i u * j - u * b.repr y i)`.
    have coord i : m i u * j = b.equivFun (u.val.val • y) i := by
      have unit : B.valuation (l • (m i u • π - galUnitsRep (σ u) (r i))).toMul.1 = 1 := by
        simp [↓← hv.ordRat_eq_zero_iff, smul_comm, hπ, ord_q, smul_sub, ← hm]
      refine eq_of_mem_principalUnits
        (hq_one.of_mul_left.coprime_of_modEq_one.valuation_eq_one hB) ?_
      -- `using!` matches the conjugation by `σ u` inside `galUnitsRep`.
      simpa [y, smul_smul, ← hμ, hj, τ_fix, hr _ ⟨_, _⟩, ← zsmul_eq_mul, smul_sub, ↓map_nsmul, ← hL,
        ← cyclotomicCharMod_eq_of_dvd _ cyc_u, sub_sub_sub_comm, map_cyclotomicCharMod_mul] using!
        hτ.sub_nsmul_mem_principalUnits unit
    rw [b.equivFun.symm_apply_eq.2 (funext coord)]
    calc (u.val.val ^ e * ψ u.val.val : O) • u.val.val • y.val
        = (cyclotomicPowDirichlet l (e + 1) ψ (σ u)).val • y.val := by
          rw [← Nat.cast_smul_eq_nsmul O, smul_smul, mul_right_comm, ← pow_succ,
            cyclotomicPowDirichlet_smul cyc_u (hκ_tors _)]
      _ = κ τ := by simp [y, ↓κ_conj, smul_smul]
  -- By `m_sum i` the weighted sums kill the nonzero `2 (a ^ e - 1) • x φ`; with `coords` this
  -- makes `κ τ` killed by a unit.
  exact eq_zero_of_forall_smul_equivFun_symm_eq b m j coords h_ne m_sum h_totient

end ReciprocityLaw

end Selmer.OddPart
