module

public import GaloisRepresentations.Selmer.ClassField.GreenbergWiles.SelmerLevels
public import GaloisRepresentations.Selmer.Cyclotomic.Stickelberger

/-! # Inertia and Frobenius congruences in principal units -/

open Analysis ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields Selmer ThetaFunction UnitaryGroups

namespace NumberFields.IsFrob
end NumberFields.IsFrob

@[expose] public section

namespace Selmer.OddPart
open NumberFields.OddPart

open QZ Finset MulAut Function ZMod NeZero DiscreteUnits Cohomology Representation Multiplicative
  Selmer

section

variable {O : Type} [CommRing O] {B : ClosurePlace} {g : Gal(Ω/ℚ)} {u : DiscreteUnits Ω}
  {m a M N l n e : ℕ} [NeZero m] [NeZero N] [Fact l.Prime] [Algebra ℤ_[l] O]
  {ψ : DirichletCharacter O N} [Algebra (ZMod (l ^ n)) (QuotSpan (l ^ n : O))]
  {L : ∀ q : Nat.Primes, (ZMod q)ˣ →* Multiplicative (ZMod (l ^ n))}
  {S : Finset Nat.Primes} {d f : Nat.Primes → ZMod (l ^ n)} {G G' : QZ → ZMod (l ^ n)}
  {γ : Gal(Ω/ℚ)} {q : Nat.Primes} {τ φ : Gal(Ω/ℚ)} {Y : ZMod q → DiscreteUnits Ω}
  {y : DiscreteUnits Ω} {v : (ZMod q)ˣ} {lg : (ZMod q)ˣ → ℤ}

private lemma mem_principalUnits_iff {x : DiscreteUnits Ω} :
    x ∈ principalUnits B ↔ B.valuation ((x.toMul : Ω) - 1) < 1 :=
  Iff.rfl

private lemma val_toMul_galUnitsRep : ((galUnitsRep g u).toMul : Ω) = g • (u.toMul : Ω) :=
  rfl

open NumberFields.IsFrob in
/-- Let `g` act as the `a`-th power modulo the maximal ideal of `B` (`IsFrob B a g`), and let
the `m`-th power of `u` be a unit at `B`, where `m ≠ 0`. Then `g u / uᵃ` is a principal unit at
`B`. -/
lemma _root_.NumberFields.IsFrob.sub_nsmul_mem_principalUnits (hg : IsFrob B a g)
    (hu : B.valuation ((m • u).toMul : Ω) = 1) :
    galUnitsRep g u - a • u ∈ principalUnits B := by
  -- `u` is a unit at `B`, so `g u / u ^ a - 1` has the valuation of `g u - u ^ a`.
  obtain ⟨-, hg_cong⟩ : g ∈ decompGroup Gal(Ω/ℚ) B ∧
      ∀ x : Ω, B.valuation x ≤ 1 → B.valuation (g • x - x ^ a) < 1 := hg
  have h_unit : B.valuation (u.toMul : Ω) = 1 := by simpa [NeZero.ne] using hu
  have h_cong : B.valuation (g • (u.toMul : Ω) - (u.toMul : Ω) ^ a) < 1 := hg_cong _ h_unit.le
  rw [mem_principalUnits_iff]
  simpa [div_sub_one, h_unit] using h_cong

/-- Roots of unity of order prime to the residue characteristic stay distinct modulo `B`. Let
`μ = NumberFields.rootPowHom Ω m` be the fixed map `t ↦ ζᵗ` from `ℤ/m` to `Ω^×`. If `m` is a unit at `B`
and `μ (a - b)` is a principal unit at `B`, then `a = b`. -/
lemma eq_of_mem_principalUnits {a b : ZMod m} (hm : B m = 1)
    (h_mem : (rootPowHom Ω m).val (a - b) ∈ principalUnits B) :
    a = b := by
  -- The image of `a - b` is an `m`-th root of unity congruent to one, and `m` is a unit at `B`.
  obtain ⟨μ_inj, μ_range⟩ : Injective (rootPowHom Ω m).val ∧
      ∀ y : DiscreteUnits Ω, y ∈ (rootPowHom Ω m).val.range ↔ m • y = 0 := (rootPowHom Ω m).prop
  have h_root : m • (rootPowHom Ω m).val (a - b) = 0 := (μ_range _).mp ⟨a - b, rfl⟩
  have h_pow : (((rootPowHom Ω m).val (a - b)).toMul : Ω) ^ m = 1 := by
    simpa using congr_arg (fun z : DiscreteUnits Ω ↦ (z.toMul : Ω)) h_root
  have h_eq_one : (((rootPowHom Ω m).val (a - b)).toMul : Ω) = 1 :=
    eq_of_val_sub_lt_one hm h_pow (one_pow m) (mem_principalUnits_iff.mp h_mem)
  exact sub_eq_zero.mp (μ_inj ((DiscreteUnits.ext h_eq_one).trans (map_zero _).symm))

/-- Let `M = m a` with `a` a unit at `B`. An element `g` of the inertia group of `B` that fixes
the `m`-th roots of unity fixes the `M`-th roots of unity. -/
lemma mem_cycloGalGroup_of_mem_inertiaGroup [NeZero M] (hg : g ∈ inertiaGroup Gal(Ω/ℚ) B)
    (ha : B a = 1) (hM : m * a = M) (hgm : g ∈ cycloGalGroup m) :
    g ∈ cycloGalGroup M := by
  -- `a • z` is an `m`-th root of unity, so it is a unit at `B` and `g` fixes it; as `a` is a unit
  -- at `B`, inertia then fixes its `a`-th root `z`.
  refine cyclotomicCharMod_eq_one_iff.mpr fun z hz ↦ DiscreteUnits.ext ?_
  have h_fix : galUnitsRep g (a • z) = a • z :=
    cyclotomicCharMod_eq_one_iff.mp hgm (a • z) (by rwa [smul_smul, hM])
  have h_fix_val : g • ((a • z).toMul : Ω) = (a • z).toMul := by rw [← val_toMul_galUnitsRep, h_fix]
  have h_unit : B.valuation ((a • z).toMul : Ω) = 1 := by
    simpa [NeZero.ne, ← hM] using congr_arg (fun w : DiscreteUnits Ω ↦ B w.toMul) hz
  rw [val_toMul_galUnitsRep]
  exact inertia_fixes_root_of_unit hg ha rfl h_unit h_fix_val

/-- If `B` lies above the prime `l` and `a` is prime to `l`, some element of the inertia group of
`B` in `Gal(Ω/ℚ)` has `l`-adic cyclotomic character `a`. -/
lemma exists_inertia_cyclotomicChar_eq (hB : B l < 1) (ha : l.Coprime a) :
    ∃ γ ∈ inertiaGroup Gal(Ω/ℚ) B, (cyclotomicChar Ω l γ).val = a := by
  -- `B` is pulled back from the integers of `ℚ̄_l` along an embedding `e`, and `res` restricts the
  -- local Galois group along `e`. It carries local inertia into inertia and keeps `cyclotomicChar`.
  obtain ⟨e, rfl⟩ := exists_comap_intQpBar_eq hB
  have h_fix (g : Gp l) (x : ℚ) : g • e (algebraMap ℚ Ω x) = e (algebraMap ℚ Ω x) := by simp
  let res := galoisRestrict Gal(Ω/ℚ) (Gp l) e h_fix
  have h_res := galoisRestrict_spec Gal(Ω/ℚ) (Gp l) e h_fix
  -- the local statement: `ℚ_l(μ_{l^∞})` is totally ramified
  have h_prime : ThePrime l := ThePrime.mk
  obtain ⟨g, hg_ine, hg_val⟩ := exists_inertia_cyclotomicGp_eq a ha
  exact ⟨res g, .map h_res hg_ine, by rwa [cyclotomicChar_eq_of_equivariant l (h_res g)]⟩

/-- If `g` raises the `(N m)`-th roots of unity to the power `a`, then on an element `x` of an
`O`-module with `m x = 0` the value `cyclotomicPowDirichlet l e ψ g` acts as the scalar
`aᵉ ψ(a)`. -/
lemma cyclotomicPowDirichlet_smul (hg : (cyclotomicCharMod Ω (N * m) g).val = a) {V : Type*}
    [AddCommGroup V] [Module O V] {x : V} (hx : m • x = 0) :
    (cyclotomicPowDirichlet l e ψ g).val • x = (a ^ e * ψ a) • x := by
  -- Up to a unit, `m` is a power of `l` in `ℤ_[l]`, and modulo that power the `l`-adic cyclotomic
  -- character of `g` is `a`.
  have hm_ne : (m : ℤ_[l]) ≠ 0 := NeZero.ne _
  have h_pow_dvd : (l : ℤ_[l]) ^ padicValNat l m ∣ (cyclotomicChar Ω l g).val - a :=
    (pow_dvd_cyclotomicChar_sub_iff _).mpr
      (cyclotomicCharMod_eq_of_dvd (.mul_left pow_padicValNat_dvd N) hg)
  have h_adic : (m : ℤ_[l]) ∣ (cyclotomicChar Ω l g).val - a :=
    (PadicInt.unitCoeff_spec hm_ne).dvd.trans (by simpa [PadicInt.valuation] using h_pow_dvd)
  obtain ⟨b, hb⟩ : (m : O) ∣ algebraMap ℤ_[l] O (cyclotomicChar Ω l g).val ^ e - a ^ e := by
    simpa using map_dvd (algebraMap ℤ_[l] O) (h_adic.trans (sub_dvd_pow_sub_pow _ _ e))
  have h_scalar : ((cyclotomicPowDirichlet l e ψ g : Oˣ) : O) =
      algebraMap ℤ_[l] O (cyclotomicChar Ω l g).val ^ e * ψ a := by
    simp [cyclotomicPowDirichlet, cyclotomicCharMod_eq_of_dvd (dvd_mul_right N m) hg]
  -- The two scalars differ by `ψ a * b * m`, and `m` kills `x`.
  rw [h_scalar]
  linear_combination (norm := module) ψ a • (hb • x + b • hx)

/-- Discrete logarithm: for a prime `q ≡ 1 mod k` there is a homomorphism `L` from `(ℤ/q)ˣ` to
`ℤ/k` (written multiplicatively) that sends some unit `g` to `1`, so `L` is onto. -/
lemma exists_monoidHom_units_zmod_eq_ofAdd_one {q : Nat.Primes} {k : ℕ} (hq : q ≡ 1 [MOD k]) :
    ∃ L : (ZMod q)ˣ →* Multiplicative (ZMod k), ∃ g : (ZMod q)ˣ, L g = ofAdd 1 := by
  obtain ⟨g, gen⟩ := (isCyclic_units_prime q.prop).exists_zpow_surjective
  have h_gen (x : (ZMod q)ˣ) : x ∈ Subgroup.zpowers g := Subgroup.mem_zpowers_iff.mpr (gen x)
  -- `1` has order `k` in `ℤ/k`, and `k` divides `q - 1`, the order of `g`.
  have h_order : orderOf (ofAdd (1 : ZMod k)) ∣ orderOf g := by
    simp [orderOf_eq_card_of_forall_mem_zpowers h_gen, Nat.totient_prime q.prop, hq.symm.dvd']
  exact ⟨monoidHomOfForallMemZpowers h_gen h_order, g,
    monoidHomOfForallMemZpowers_apply_gen h_gen h_order⟩

/-- An `m`-th root of unity `u` of `Ω` is moved alike by `γ` and by its conjugate `g γ g⁻¹`. -/
lemma galUnitsRep_conj_of_nsmul_eq_zero (γ g : Gal(Ω/ℚ)) {u : DiscreteUnits Ω} (hu : m • u = 0) :
    galUnitsRep γ u = galUnitsRep (g * γ * g⁻¹) u := by
  have h_ker : γ⁻¹ * conj g γ ∈ cycloGalGroup m := by simp [mul_comm]
  have h_fix : galUnitsRep (γ⁻¹ * conj g γ) u = u := cyclotomicCharMod_eq_one_iff.mp h_ker u hu
  calc galUnitsRep γ u = galUnitsRep γ (galUnitsRep (γ⁻¹ * conj g γ) u) := by rw [h_fix]
    _ = galUnitsRep (g * γ * g⁻¹) u := by simp

/-- Shifts do not matter. Let `Λ S d` be linear maps, for finite sets `S` of primes and shifts
`d`, such that adding a prime `q` to `S` first translates by `u/q` with weight `L q u - d q` and
sums over the units `u` mod `q` (`Λ_insert`), and `Λ S d G` reads only `G` and the shifts on `S`
when `S ⊆ I` (`Λ_congr`). If summing `F` over the translates by `b/r`, `r ∈ I ∖ S`, only changes
the shifts (`distr`), then for `S ⊆ I` the value `Λ S d F` does not depend on `d`. -/
lemma shift_indep_of_distribution {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {Λ : Finset Nat.Primes → (Nat.Primes → R) → (QZ → R) →ₗ[R] V}
    {L : ∀ q : Nat.Primes, (ZMod q)ˣ → R} {I : Finset Nat.Primes} {F : QZ → R}
    (Λ_insert : ∀ {q : Nat.Primes} {S : Finset Nat.Primes}, q ∉ S →
      ∀ (d : Nat.Primes → R) (G : QZ → R),
      Λ (insert q S) d G = Λ S d fun x : QZ ↦ ∑ u : (ZMod q)ˣ, (L q u - d q) * G (x + ofZMod q u))
    (Λ_congr : ∀ {S : Finset Nat.Primes} {d f : Nat.Primes → R}, S ⊆ I → (∀ q ∈ S, f q = d q) →
      ∀ {G G' : QZ → R}, (∀ x : QZ, G x = G' x) → Λ S d G = Λ S f G')
    (distr : ∀ r ∈ I, ∀ S ⊆ I, r ∉ S → ∀ d : Nat.Primes → R, ∃ f : Nat.Primes → R,
      Λ S d (fun x : QZ ↦ ∑ b : ZMod r, F (x + ofZMod r b)) = Λ S f F)
    {S : Finset Nat.Primes} (hS : S ⊆ I) {d f : Nat.Primes → R} :
    Λ S d F = Λ S f F := by
  -- Changing `d` at one `r ∈ S` changes `Λ S d F` by a multiple of
  -- `Λ (S \ r) d (∑_b F (· + b/r) - F)`, which is zero by `distr` and induction on `S`.
  revert hS d f
  refine S.strongInductionOn fun S ih hS d f ↦ ?_
  -- `step T`: the shifts may be changed from `f` to `d` on `T ⊆ S`, one prime at a time.
  have step (T : Finset Nat.Primes) (hT : T ⊆ S) : Λ S (T.piecewise d f) F = Λ S f F := by
    induction T using Finset.induction with
    | empty => rfl
    | insert r T hrT ihT =>
      obtain ⟨hr, hT⟩ := insert_subset_iff.mp hT
      refine .trans ?_ (ihT hT)
      have erase_le : S.erase r ⊆ I := (erase_subset r S).trans hS
      have r_notMem : r ∉ S.erase r := notMem_erase r S
      -- The functions that `Λ (S.erase r)` is applied to on the two sides, and the difference
      -- `H - F` with `H = ∑_b F (· + b/r)`, which it kills.
      let G₁ : QZ → R := fun x : QZ ↦
        ∑ u : (ZMod r)ˣ, (L r u - (insert r T).piecewise d f r) * F (x + ofZMod r u)
      let G₂ : QZ → R := fun x : QZ ↦
        ∑ u : (ZMod r)ˣ, (L r u - T.piecewise d f r) * F (x + ofZMod r u)
      let H : QZ → R := fun x : QZ ↦ ∑ b : ZMod r, F (x + ofZMod r b)
      have vanish {d : Nat.Primes → R} : Λ (S.erase r) d H = Λ (S.erase r) d F := by
        obtain ⟨d', hd'⟩ := distr r (hS hr) (S.erase r) erase_le r_notMem d
        exact hd'.trans (ih (S.erase r) (erase_ssubset hr) erase_le)
      have h_shift (q : Nat.Primes) (hq : q ∈ S.erase r) :
          T.piecewise d f q = (insert r T).piecewise d f q := by
        simp [ne_of_mem_erase hq]
      have h_fun (x : QZ) : (G₁ + (d r - f r) • (H - F)) x = G₂ x := by
        simp [G₁, G₂, H, hrT, mul_sum, sum_eq_add_sum_units, ← add_mul, ← sum_add_distrib]
      rw [← insert_erase hr, Λ_insert r_notMem, Λ_insert r_notMem]
      calc Λ (S.erase r) ((insert r T).piecewise d f) G₁
          = Λ (S.erase r) ((insert r T).piecewise d f) (G₁ + (d r - f r) • (H - F)) := by
            simp [vanish]
        _ = Λ (S.erase r) (T.piecewise d f) G₂ := Λ_congr erase_le h_shift h_fun
  exact (Λ_congr hS (fun q hq ↦ by simp [hq]) fun x : QZ ↦ rfl).trans (step S le_rfl)

section CommutatorLog

/-- The exponent `t` with `γ y / (g γ g⁻¹) y = ζᵗ`, for the fixed primitive `m`-th root of unity
`ζ` of `NumberFields.rootPowHom`, when this quotient is an `m`-th root of unity (otherwise some value that
is of no use). -/
noncomputable def commutatorLog (m : ℕ) [NeZero m] (γ : Gal(Ω/ℚ)) (y : DiscreteUnits Ω)
    (g : Gal(Ω/ℚ)) : ZMod m :=
  invFun (rootPowHom Ω m).1 (galUnitsRep γ y - galUnitsRep (g * γ * g⁻¹) y)

/-- If the commutator `γ⁻¹ (g γ g⁻¹)` moves `y` by an `m`-th root of unity, then `commutatorLog`
is the exponent of `γ y / (g γ g⁻¹) y`: `ζ ^ commutatorLog m γ y g = γ y / (g γ g⁻¹) y`. -/
lemma rootPowHom_commutatorLog (hy : m • (galUnitsRep (γ⁻¹ * conj g γ) y - y) = 0) :
    (rootPowHom Ω m).val (commutatorLog m γ y g) =
      galUnitsRep γ y - galUnitsRep (g * γ * g⁻¹) y := by
  obtain ⟨-, μ_range⟩ : Injective (rootPowHom Ω m).val ∧
      ∀ z : DiscreteUnits Ω, z ∈ (rootPowHom Ω m).val.range ↔ m • z = 0 := (rootPowHom Ω m).prop
  -- Applying `γ` to `hy` shows that `γ y / (g γ g⁻¹) y` is an `m`-th root of unity.
  have h_root : m • (galUnitsRep γ y - galUnitsRep (g * γ * g⁻¹) y) = 0 := by
    simpa [smul_sub] using congr_arg (fun z : DiscreteUnits Ω ↦ -galUnitsRep γ z) hy
  exact invFun_eq ((μ_range _).mpr h_root)

/-- `commutatorLog m γ y g` is locally constant in `g`, since the orbit map `g ↦ (g γ g⁻¹) y` is. -/
lemma isLocallyConstant_commutatorLog : IsLocallyConstant (commutatorLog m γ y) := by
  -- The orbit map of `y` under the conjugates of `γ` is locally constant, read in `Ω`.
  have h_orbit_val : IsLocallyConstant fun g : Gal(Ω/ℚ) ↦ (g * γ * g⁻¹) • (y.toMul : Ω) :=
    (isLocallyConstant_smul (y.toMul : Ω)).comp_continuous (by fun_prop)
  have orbit : IsLocallyConstant fun g : Gal(Ω/ℚ) ↦ galUnitsRep (g * γ * g⁻¹) y :=
    .desc _ (fun z : DiscreteUnits Ω ↦ (z.toMul : Ω)) h_orbit_val fun _ _ ↦ DiscreteUnits.ext
  exact orbit.comp fun z : DiscreteUnits Ω ↦ invFun (rootPowHom Ω m).val (galUnitsRep γ y - z)

/-- The cocycle rule. Let `g` act on the `m`-th roots of unity by `a`, and let `g y / y'` be an
`m`-th root of unity. If `ζᵗ = γ y / (g' γ g'⁻¹) y`, `ζˢ = γ y' / (g g' γ (g g')⁻¹) y'` and
`ζ ^ s' = γ y' / (g γ g⁻¹) y'`, where `ζ ^ t` is `rootPowHom Ω m t`, then `a t = s - s'`. -/
lemma nsmul_exponent_eq_sub {g' : Gal(Ω/ℚ)} {y' : DiscreteUnits Ω} {t s s' : ZMod m}
    (hg : (cyclotomicCharMod Ω m g : ZMod m) = a) (hgy : m • (galUnitsRep g y - y') = 0)
    (ht : (rootPowHom Ω m).val t = galUnitsRep γ y - galUnitsRep (g' * γ * g'⁻¹) y)
    (hs : (rootPowHom Ω m).val s = galUnitsRep γ y' - galUnitsRep (g * g' * γ * (g * g')⁻¹) y')
    (hs' : (rootPowHom Ω m).val s' = galUnitsRep γ y' - galUnitsRep (g * γ * g⁻¹) y') :
    a • t = s - s' := by
  obtain ⟨μ_inj, μ_range⟩ : Injective (rootPowHom Ω m).val ∧
      ∀ z : DiscreteUnits Ω, z ∈ (rootPowHom Ω m).val.range ↔ m • z = 0 := (rootPowHom Ω m).prop
  -- `g` raises the `m`-th root of unity `ζᵗ` to the power `a`.
  have g_pow : galUnitsRep g ((rootPowHom Ω m).val t) = a • (rootPowHom Ω m).val t :=
    cyclotomicCharMod_eq_iff_unitsRep.mp hg ((μ_range _).mp ⟨t, rfl⟩)
  -- Apply `g` to `ζᵗ`; conjugates of `γ` act alike on the root of unity `g y / y'`.
  apply μ_inj
  show (rootPowHom Ω m).val (a • t) = (rootPowHom Ω m).val (s - s')
  linear_combination (norm := skip) galUnitsRep_conj_of_nsmul_eq_zero γ (g * g') hgy -
    galUnitsRep_conj_of_nsmul_eq_zero γ g hgy - g_pow
  -- `-nsmul_eq_mul` keeps `a •` outside `rootPowHom`, where `abel` can match it.
  simp [ht, hs, hs', -nsmul_eq_mul]
  abel

/-- Let `B` lie above the prime `q` and let `M` be a unit at `B`. For a unit `v` mod `q` there is
an element `τ` of the inertia group of `B` whose cyclotomic character mod `q M`, acting on `ℚ/ℤ`,
sends `x + v u / q` to `x + u / q` for every `x` in the `M`-torsion and every `u` mod `q`. -/
lemma exists_inertia_smul_add_ofZMod [NeZero M] {q : Nat.Primes} (hq : B.valuation (q : Ω) < 1)
    (hM : B.valuation M = 1) (v : (ZMod q)ˣ) :
    ∃ τ ∈ inertiaGroup Gal(Ω/ℚ) B, ∀ x : QZ, M • x = 0 → ∀ u : ZMod q,
      (cyclotomicCharMod Ω (q * M) τ : ZMod (q * M)).val • (x + ofZMod q (v * u)) =
        x + ofZMod q u := by
  -- Take `τ` with `cyc_q τ = v⁻¹`; it fixes the `M`-th roots of unity, as `M` is a unit at `B`.
  obtain ⟨τ, hτ, cyc_τ⟩ := exists_inertia_cyclotomicChar_eq hq (val_coe_unit_coprime v⁻¹).symm
  refine ⟨τ, hτ, fun x hx u ↦ ?_⟩
  obtain ⟨b, rfl⟩ := exists_ofZMod hx
  -- The character of `τ` is `1` mod `M` and `v⁻¹` mod `q`.
  have cyc_M : (cyclotomicCharMod Ω M τ : ZMod M) = (1 : ℕ) := hτ.cyclotomicCharMod_eq hM
  have cyc_mod_q : (cyclotomicCharMod Ω q τ : ZMod q) = ((v⁻¹ : (ZMod q)ˣ) : ZMod q).val :=
    cyclotomicCharMod_eq_of_dvd (dvd_pow_self (q : ℕ) one_ne_zero)
      ((pow_dvd_cyclotomicChar_sub_iff 1).mp (by simp only [cyc_τ, sub_self, dvd_zero]))
  -- Without `-inv_coe_unit` this `simp` call loops.
  simp [← map_nsmul, ← cyclotomicCharMod_eq_of_dvd _ zmod_eq_natCast_val, cyc_M, cyc_mod_q,
    -inv_coe_unit]

/-- Let `g` lie in the inertia group of a place `B` at which `m` is a unit, let `γ` act on the
`m`-th roots of unity by `a`, and let `g r / r = ζᵇ`. Suppose that `g y / y` and `γ y / y'` are
`m`-th roots of unity, and that `(y / rˢ)ᵐ` and `(y' / r ^ s')ᵐ` are units at `B`. If
`γ y / (g γ g⁻¹) y = ζᵗ`, then `t = a s b - s' b`. Here `ζ ^ t` is `rootPowHom Ω m t`. -/
lemma exponent_eq_of_inertia {γ : Gal(Ω/ℚ)} {y y' r : DiscreteUnits Ω} {b t : ZMod m} {s s' : ℤ}
    (hg : IsFrob B 1 g) (hm : B.valuation m = 1) (hγ : (cyclotomicCharMod Ω m γ : ZMod m) = a)
    (hr : galUnitsRep g r - r = (rootPowHom Ω m).val b)
    (hgy : m • (galUnitsRep g y - y) = 0) (hγy : m • (galUnitsRep γ y - y') = 0)
    (hy : B.valuation ((m • (y - s • r)).toMul : Ω) = 1)
    (hy' : B.valuation ((m • (y' - s' • r)).toMul : Ω) = 1)
    (ht : (rootPowHom Ω m).val t = galUnitsRep γ y - galUnitsRep (g * γ * g⁻¹) y) :
    a • (s * b) - t = s' * b := by
  -- Reduce modulo `B`, where the `m`-th roots of unity stay distinct and `g` fixes the units.
  have g_fix : galUnitsRep g (galUnitsRep γ y - y') = 1 • (galUnitsRep γ y - y') :=
    cyclotomicCharMod_eq_iff_unitsRep.mp (hg.cyclotomicCharMod_eq hm) hγy
  have γ_pow : galUnitsRep γ (galUnitsRep g y - y) = a • (galUnitsRep g y - y) :=
    cyclotomicCharMod_eq_iff_unitsRep.mp hγ hgy
  have h_mem : galUnitsRep g (y' - s' • r) - 1 • (y' - s' • r) -
      a • (galUnitsRep g (y - s • r) - 1 • (y - s • r)) ∈ principalUnits B :=
    sub_mem (hg.sub_nsmul_mem_principalUnits hy')
      (nsmul_mem (hg.sub_nsmul_mem_principalUnits hy) a)
  have h_eq : (rootPowHom Ω m).val (a • (s * b) - t - s' * b) =
      galUnitsRep g (y' - s' • r) - 1 • (y' - s' • r) -
        a • (galUnitsRep g (y - s • r) - 1 • (y - s • r)) := by
    linear_combination (norm := skip) g_fix - γ_pow + galUnitsRep_conj_of_nsmul_eq_zero γ g hgy
    -- `-nsmul_eq_mul` keeps `a •` outside `rootPowHom`, where `abel` can match it.
    simp [ht, ← hr, ← zsmul_eq_mul, smul_sub, -nsmul_eq_mul]
    abel
  exact eq_of_mem_principalUnits hm (by rwa [h_eq])

end CommutatorLog

section Telescoping

/-- Let `τ` lie in the inertia group of `B` and let `φ` be a `q`-Frobenius at `B`. Let the `Y b`,
for `b` mod `q`, have `m`-th powers that are units at `B` and congruent to each other modulo `B`,
and let `lg (v u) ≡ lg u + 1 mod m` for the units `u` mod `q`. Then
`∏_b Y b / φ (Y 0) · ∏_u (τ Y(v u) / Y u) ^ lg u` is a principal unit at `B`. -/
lemma telescoping_mem_principalUnits (hτ : IsFrob B 1 τ) (hφ : IsFrob B q φ)
    (h_unit : ∀ b : ZMod q, B.valuation ((m • Y b).toMul : Ω) = 1)
    (h_cong : ∀ b : ZMod q, m • (Y b - Y 0) ∈ principalUnits B)
    (hlg : ∀ u : (ZMod q)ˣ, (m : ℤ) ∣ lg (v * u) - lg u - 1) :
    ∑ b : ZMod q, Y b - galUnitsRep φ (Y 0) +
        ∑ u : (ZMod q)ˣ, lg u • (galUnitsRep τ (Y (v * u)) - Y u) ∈
      principalUnits B := by
  -- Modulo `B`, `τ` acts trivially on units and `φ` as the `q`-th power; the sum over `u`
  -- telescopes.
  have h_quot : ∀ u : (ZMod q)ˣ, ∃ k : ℤ, lg (v * u) - lg u - 1 = m * k := hlg
  choose k hk using h_quot
  have inertia (b : ZMod q) : galUnitsRep τ (Y b) - 1 • Y b ∈ principalUnits B :=
    hτ.sub_nsmul_mem_principalUnits (h_unit b)
  have frobenius : galUnitsRep φ (Y 0) - (q : ℕ) • Y 0 ∈ principalUnits B :=
    hφ.sub_nsmul_mem_principalUnits (h_unit 0)
  have h_mem : ∑ u : (ZMod q)ˣ, (lg u • (galUnitsRep τ (Y (v * u)) - 1 • Y (v * u)) -
      k u • m • (Y (v * u) - Y 0)) - (galUnitsRep φ (Y 0) - (q : ℕ) • Y 0) ∈ principalUnits B :=
    sub_mem (sum_mem fun u _ ↦
      sub_mem (zsmul_mem (inertia (v * u)) (lg u)) (zsmul_mem (h_cong (v * u)) (k u))) frobenius
  -- Reindex the sum by `u ↦ v u`; the exponents telescope by `hk`.
  have h_eq : ∑ b : ZMod q, Y b - galUnitsRep φ (Y 0) +
        ∑ u : (ZMod q)ˣ, lg u • (galUnitsRep τ (Y (v * u)) - Y u) =
      ∑ u : (ZMod q)ˣ, (lg u • (galUnitsRep τ (Y (v * u)) - 1 • Y (v * u)) -
        k u • m • (Y (v * u) - Y 0)) - (galUnitsRep φ (Y 0) - (q : ℕ) • Y 0) := by
    simp_rw [← natCast_zsmul, ← mul_zsmul', ← hk]
    linear_combination (norm := skip) Equiv.sum_comp (.mulLeft v) fun u ↦ lg u • (Y u - Y 0) - Y u
    simp [sub_smul, smul_sub, sub_nsmul, q.prop.one_le, Nat.totient_prime q.prop,
      sum_eq_add_sum_units]
    abel
  rw [h_eq]
  exact h_mem

open Pointwise in
/-- The congruence behind the relation between Frobenius and inertia. Let `B` lie above `q`, let `τ`
lie in its inertia group, let `φ` be a `q`-Frobenius at `B`, and let `γ ∈ Gal(Ω/ℚ)` and `y ∈ Ωˣ`.
Let `Y : ℤ/q → Ωˣ` be such that at every place above `q`, `Y bᵐ` is a unit and `(Y b / Y 0)ᵐ` is a
principal unit. Let `v` be a unit mod `q` and `lg` satisfy `lg (v u) ≡ lg u + 1 mod m`. Suppose
`φ (Y 0) / y` and `τ Y(v u) / Y u` are `m`-th roots of unity, and `(∏_b Y b / y)ᵐ` is a root of
unity. Then `∏_u (γ Y u / τγτ⁻¹ Y u) ^ lg u ≡ γ y / φγφ⁻¹ y` modulo `B`, i.e. their quotient is a
principal unit at `B`. -/
lemma derivative_sub_frob_mem_principalUnits (γ : Gal(Ω/ℚ)) (hq : B.valuation (q : Ω) < 1)
    (hτ : IsFrob B 1 τ) (hφ : IsFrob B q φ)
    (h_unit : ∀ A : ClosurePlace, A.valuation (q : Ω) < 1 →
      ∀ b : ZMod q, A.valuation ((m • Y b).toMul : Ω) = 1)
    (h_cong : ∀ A : ClosurePlace, A.valuation (q : Ω) < 1 →
      ∀ b : ZMod q, m • (Y b - Y 0) ∈ principalUnits A)
    (hlg : ∀ u : (ZMod q)ˣ, (m : ℤ) ∣ lg (v * u) - lg u - 1)
    (hφY : m • (galUnitsRep φ (Y 0) - y) = 0)
    (hτY : ∀ u : ZMod q, m • (galUnitsRep τ (Y (v * u)) - Y u) = 0)
    (h_dist : IsOfFinAddOrder (m • (∑ b : ZMod q, Y b - y))) :
    ∑ u : (ZMod q)ˣ, lg u • (galUnitsRep γ (Y u) - galUnitsRep (τ * γ * τ⁻¹) (Y u)) -
      (galUnitsRep γ y - galUnitsRep (φ * γ * φ⁻¹) y) ∈ principalUnits B := by
  -- `W δ` is the telescoping product for `τ` and `φ` conjugated by `δ`; it is a principal unit at
  -- `δ B`. The wanted quotient is `γ (W 1) / γ (W γ⁻¹)`.
  let W (δ : Gal(Ω/ℚ)) : DiscreteUnits Ω :=
    ∑ b : ZMod q, Y b - galUnitsRep (δ * φ * δ⁻¹) (Y 0) +
      ∑ u : (ZMod q)ˣ, lg u • (galUnitsRep (δ * τ * δ⁻¹) (Y (v * u)) - Y u)
  have W_mem (δ : Gal(Ω/ℚ)) : galUnitsRep δ⁻¹ (W δ) ∈ principalUnits B := by
    have hqδ : (δ • B).valuation (q : Ω) < 1 := by simpa using (smul_apply_smul_lt_one_iff δ).mpr hq
    have W_conj : W δ ∈ principalUnits (δ • B) :=
      telescoping_mem_principalUnits (hτ.conj δ) (hφ.conj δ) (h_unit _ hqδ) (h_cong _ hqδ) hlg
    -- `δ` carries `B` to `δ B` and `δ⁻¹ (W δ)` to `W δ`.
    rw [mem_principalUnits_iff, ← smul_apply_smul_lt_one_iff δ]
    simpa [val_toMul_galUnitsRep, smul_sub] using mem_principalUnits_iff.mp W_conj
  -- `W 1` is a root of unity by the distribution relation, so `γ` acts on it by a power.
  obtain ⟨k, k_pos, hk⟩ := h_dist.exists_nsmul_eq_zero
  have hk_ne : NeZero k := NeZero.of_pos k_pos
  have h_diff : k • m • (∑ b : ZMod q, Y b - y) - k • m • (galUnitsRep φ (Y 0) - y) = 0 := by
    rw [hk, hφY, smul_zero, sub_zero]
  have root : (k * m) • W 1 = 0 := by
    simpa [W, ← smul_sub, smul_sum, smul_comm _ (lg _), hτY, mul_smul] using h_diff
  have γ_mem : galUnitsRep γ (W 1) ∈ principalUnits B := by
    rw [cyclotomicCharMod_eq_iff_unitsRep.mp zmod_eq_natCast_val root]
    exact nsmul_mem (by simpa using W_mem 1) _
  -- Conjugating by `φ` and `τ` does not change how `γ` acts on these roots of unity.
  have h_conj_τ : ∑ u : (ZMod q)ˣ, lg u • galUnitsRep γ (galUnitsRep τ (Y (v * u)) - Y u) =
      ∑ u : (ZMod q)ˣ, lg u • galUnitsRep (τ * γ * τ⁻¹) (galUnitsRep τ (Y (v * u)) - Y u) :=
    sum_congr rfl fun u _ ↦ by rw [galUnitsRep_conj_of_nsmul_eq_zero γ τ (hτY u)]
  have h_eq : ∑ u : (ZMod q)ˣ, lg u • (galUnitsRep γ (Y u) - galUnitsRep (τ * γ * τ⁻¹) (Y u)) -
        (galUnitsRep γ y - galUnitsRep (φ * γ * φ⁻¹) y) =
      galUnitsRep γ (W 1) - galUnitsRep γ⁻¹⁻¹ (W γ⁻¹) := by
    linear_combination (norm := skip) galUnitsRep_conj_of_nsmul_eq_zero γ φ hφY - h_conj_τ
    simp [W, smul_sub]
    abel
  rw [h_eq]
  exact sub_mem γ_mem (W_mem γ⁻¹)

end Telescoping

end

end Selmer.OddPart
