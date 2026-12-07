module

public import GaloisRepresentations.Selmer.ClassField.GreenbergWiles.SelmerLevels
public import GaloisRepresentations.Selmer.Cyclotomic.Stickelberger
public import GaloisRepresentations.Selmer.Cyclotomic.Kolyvagin.PrincipalUnitCongruences

/-! # Kolyvagin derivative sums and their transformation laws -/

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

section Derivative

variable (ψ e L S d) in
/-- Kolyvagin's derivative followed by the character sum, with values in `O/lⁿ`
(`QuotSpan (l ^ n : O)`). For each `q ∈ S`, a function on `ℚ/ℤ` is translated by `u/q` with weight
`L q u - d q` and summed over the units `u` mod `q`; the values of the result at `a / N lⁿ` are
then summed against `aᵉ ψ(a)` over the units `a` mod `N lⁿ`. -/
noncomputable def derivativeSum : (QZ → ZMod (l ^ n)) →ₗ[ZMod (l ^ n)] QuotSpan (l ^ n : O) :=
  (∑ a : (ZMod (N * l ^ n))ˣ,
      LinearMap.smulRight
        ((a : ZMod (N * l ^ n)).val ^ e • LinearMap.proj (ofZMod (N * l ^ n) a))
        (ψ (a : ZMod (N * l ^ n)).val : QuotSpan (l ^ n : O))) ∘ₗ
    asAlgebraHom (ofDistribMulAction (ZMod (l ^ n)) (Multiplicative QZ)ᵈᵐᵃ (QZ → ZMod (l ^ n)))
      (∏ q ∈ S, ∑ u : (ZMod q)ˣ,
        MonoidAlgebra.single (DomMulAct.mk (ofAdd (ofZMod q u))) ((L q u).toAdd - d q))

omit [Algebra ℤ_[l] O] in
/-- With no primes, `derivativeSum` is the character sum: the value of `G` at `a / N lⁿ` is summed
against `aᵉ ψ(a)` over the units `a` mod `N lⁿ`. -/
lemma derivativeSum_empty :
    derivativeSum e ψ L ∅ d G = ∑ a : (ZMod (N * l ^ n))ˣ,
      (((a : ZMod (N * l ^ n)).val ^ e : ℕ) * G (ofZMod (N * l ^ n) a)) •
        (ψ (a : ZMod (N * l ^ n)).val : QuotSpan (l ^ n : O)) := by
  simp [derivativeSum]

omit [Algebra ℤ_[l] O] in
/-- Adding a prime `q` to `S` applies the derivative at `q` first. -/
lemma derivativeSum_insert {q : Nat.Primes} (hq : q ∉ S) :
    derivativeSum e ψ L (insert q S) d G =
      derivativeSum e ψ L S d fun x : QZ ↦
        ∑ u : (ZMod q)ˣ, ((L q u).toAdd - d q) * G (x + ofZMod q u) := by
  -- `MonoidAlgebra.single_sub` would split the weights before the sums are matched.
  simp [derivativeSum, hq, mul_comm _ (S.prod _), sum_fn, DomMulAct.smul_apply, add_comm,
    -MonoidAlgebra.single_sub]

/-- Substituting `a u` for `u` in all the sums. Here `derivativeSum e ψ L S d G ∈ O/lⁿ` applies
Kolyvagin's derivative to `G : ℚ/ℤ → ZMod (lⁿ)`: for each `q ∈ S`, `G` is translated by `u/q` with
weight `L q u - d q` and summed over the units `u` mod `q`, and the values of the result at
`b / N lⁿ` are then summed against `bᵉ ψ(b)` over the units `b` mod `N lⁿ`. Let `M` be a multiple of
`N lⁿ` and of the primes of `S`, and let `a` be the cyclotomic character of `g` mod `N lⁿ`; if
`G x = G' (a x)` on the `M`-torsion of `ℚ/ℤ`, and `f q = L q v + d q` with `v ≡ a` mod `q` for each
`q ∈ S`, then `cycᵉ ψ (g)` (`cyclotomicPowDirichlet l e ψ g`) times `derivativeSum … d G` is
`derivativeSum … f G'`. -/
lemma cyclotomicPowDirichlet_smul_derivativeSum (hM : N * l ^ n ∣ M) (hS : ∀ q ∈ S, (q : ℕ) ∣ M)
    (hg : (cyclotomicCharMod Ω (N * l ^ n) g : ZMod (N * l ^ n)) = a)
    (hf : ∀ q ∈ S, ∃ v : (ZMod q)ˣ, f q = (L q v).toAdd + d q ∧ (v : ZMod q) = a)
    (hG : ∀ {x : QZ}, M • x = 0 → G x = G' (a • x)) :
    (cyclotomicPowDirichlet l e ψ g : O) • derivativeSum e ψ L S d G =
      derivativeSum e ψ L S f G' := by
  have killed {x : QuotSpan (l ^ n : O)} : l ^ n • x = 0 := nsmul_quot_eq_zero dvd_rfl x
  induction S using Finset.induction generalizing G G' with
  | empty =>
    -- Substitute `χ u` for `u` in the character sum, where `χ` is the character of `g` mod `N lⁿ`.
    have base_zero : (M : ZMod (N * l ^ n)) = 0 := (natCast_eq_zero_iff M (N * l ^ n)).mpr hM
    rw [derivativeSum_empty, derivativeSum_empty, smul_sum]
    refine Fintype.sum_equiv (.mulLeft (cyclotomicCharMod Ω (N * l ^ n) g)) _ _ fun u ↦ ?_
    -- Both terms become products in `O/lⁿ`, equal by `ring`.
    simp [cyclotomicPowDirichlet_smul hg killed, base_zero, Algebra.smul_def, ← map_nsmul, hG, hg]
    ring
  | insert q S hq ih =>
    obtain ⟨hqM, hS⟩ := (forall_mem_insert q S _).mp hS
    obtain ⟨⟨v, hv_shift, hv⟩, hf⟩ := (forall_mem_insert q S _).mp hf
    have q_zero : (M : ZMod q) = 0 := (natCast_eq_zero_iff M q).mpr hqM
    rw [derivativeSum_insert hq, derivativeSum_insert hq]
    -- Substitute `v u` for `u` in the sum at `q`.
    refine ih hS hf fun {x} hx ↦ sum_equiv (.mulLeft v) (fun u ↦ by simp) fun u _ ↦ ?_
    have h_tors : M • (x + ofZMod q u) = 0 := by simp [q_zero, ← map_nsmul, hx]
    have h_shift : (L q (v * u)).toAdd - f q = (L q u).toAdd - d q := by simp [hv_shift]
    have h_arg : a • (x + ofZMod q u) = a • x + ofZMod q (v * u : (ZMod q)ˣ) := by
      simp [← map_nsmul, hv]
    show ((L q u).toAdd - d q) * G (x + ofZMod q u) =
      ((L q (v * u)).toAdd - f q) * G' (a • x + ofZMod q (v * u : (ZMod q)ˣ))
    rw [hG h_tors, h_arg, h_shift]

/-- The case of a prime `r ≡ 1 mod N lⁿ` outside `S`, where `rᵉ ψ(r) = 1` in `O/lⁿ`. Let `M` be
a multiple of `N lⁿ` and of the primes of `S`. If `G x = G' (r x)` on the `M`-torsion of `ℚ/ℤ`,
then `derivativeSum` takes the same value on `d, G` as on `f, G'`, where `f q = L q r' + d q` for
the unit `r'` of `ℤ/q` that `r` gives. -/
lemma derivativeSum_eq_of_prime (hM : N * l ^ n ∣ M) (hS : ∀ q ∈ S, (q : ℕ) ∣ M) {r : Nat.Primes}
    (hr : r ≡ 1 [MOD N * l ^ n]) (hrS : r ∉ S)
    (hG : ∀ {x : QZ}, M • x = 0 → G x = G' ((r : ℕ) • x)) :
    derivativeSum e ψ L S d G =
      derivativeSum e ψ L S
        (fun q : Nat.Primes ↦ (L q (invFun Units.val ((r : ℕ) : ZMod q))).toAdd + d q) G' := by
  have h_cyc_one : (cyclotomicCharMod Ω (N * l ^ n) (1 : Gal(Ω/ℚ)) : ZMod (N * l ^ n)) =
      (r : ℕ) := by
    simpa using (natCast_eq_natCast_iff 1 r (N * l ^ n)).mpr hr.symm
  have r_unit {q : Nat.Primes} (hq : q ∈ S) : IsUnit ((r : ℕ) : ZMod q) :=
    (CharP.cast_ne_zero_of_ne_of_prime (ZMod q) r.prop
      fun h_eq ↦ ne_of_mem_of_not_mem hq hrS (Subtype.ext h_eq)).isUnit
  -- `cyclotomicPowDirichlet l e ψ` is a homomorphism, so its value at `1` acts trivially.
  simpa using cyclotomicPowDirichlet_smul_derivativeSum (e := e) (ψ := ψ) (L := L) (d := d)
    (f := fun q : Nat.Primes ↦ (L q (invFun Units.val ((r : ℕ) : ZMod q))).toAdd + d q) hM hS
    h_cyc_one (fun q hq ↦ ⟨invFun Units.val _, rfl, invFun_eq (r_unit hq)⟩) hG

/-- `derivativeSum` reads only the shifts at the primes of `S` and the values on the
`M`-torsion of `ℚ/ℤ`, where `M` is a multiple of `N lⁿ` and of the primes of `S`. -/
lemma derivativeSum_congr (hM : N * l ^ n ∣ M) (hS : ∀ q ∈ S, (q : ℕ) ∣ M)
    (hf : ∀ q ∈ S, f q = d q) (hG : ∀ {x : QZ}, M • x = 0 → G x = G' x) :
    derivativeSum e ψ L S d G = derivativeSum e ψ L S f G' := by
  -- Take `g = 1` in `cyclotomicPowDirichlet_smul_derivativeSum`.
  have h_shift : ∀ q ∈ S, ∃ v : (ZMod q)ˣ, f q = (L q v).toAdd + d q ∧ (v : ZMod q) = (1 : ℕ) :=
    fun q hq ↦ ⟨1, by simp [hf q hq], by simp⟩
  simpa using cyclotomicPowDirichlet_smul_derivativeSum (g := 1) (a := 1) (e := e) (ψ := ψ) hM hS
    (by simp) h_shift (fun {x} hx ↦ by simpa using hG hx)

/-- Equivariance of `derivativeSum` under `g`: only the shifts change. Let `M` be a multiple
of `N lⁿ` and of the primes of `S`, and let `a` be the cyclotomic character of `g` mod `M`. If
`G x = G' (a x)` on the `M`-torsion of `ℚ/ℤ`, then `cycᵉ ψ (g)` times `derivativeSum … d G` is
`derivativeSum … f G'` for some shifts `f`. -/
lemma exists_cyclotomicPowDirichlet_smul_derivativeSum [NeZero M] (hM : N * l ^ n ∣ M)
    (hS : ∀ q ∈ S, (q : ℕ) ∣ M) (hg : (cyclotomicCharMod Ω M g : ZMod M) = a)
    (hG : ∀ {x : QZ}, M • x = 0 → G x = G' (a • x)) :
    ∃ f : Nat.Primes → ZMod (l ^ n),
      (cyclotomicPowDirichlet l e ψ g : O) • derivativeSum e ψ L S d G =
        derivativeSum e ψ L S f G' := by
  have a_unit {q : Nat.Primes} (hq : q ∈ S) : IsUnit (a : ZMod q) :=
    ⟨unitsMap (hS q hq) (cyclotomicCharMod Ω M g),
      by rw [unitsMap_val, hg, cast_natCast (hS q hq) a]⟩
  -- The new shift at `q` is `L q v + d q`, where `v` is the unit of `ℤ/q` given by `a`.
  let v (q : Nat.Primes) : (ZMod q)ˣ := invFun Units.val (a : ZMod q)
  have hv (q : Nat.Primes) (hq : q ∈ S) : (v q : ZMod q) = a := invFun_eq (a_unit hq)
  exact ⟨fun q ↦ (L q (v q)).toAdd + d q, cyclotomicPowDirichlet_smul_derivativeSum hM hS
    (cyclotomicCharMod_eq_of_dvd hM hg) (fun q hq ↦ ⟨v q, rfl, hv q hq⟩) hG⟩

/-- Let `M` be a multiple of `N lⁿ`, let the natural number `a` represent the cyclotomic character
of `g ∈ Gal(ℚ̄/ℚ)` mod `N lⁿ`, and let `s : ℚ/ℤ → ℤ` and `G : ℚ/ℤ → ℤ/lⁿ` satisfy
`G x = a s(x) - s(a x)` on the `M`-torsion. Suppose that the character sum
`∑_u G(u / N lⁿ) uᵉ ψ(u)` of `G` (`derivativeSum` for no primes) vanishes in `O/lⁿ`
(`QuotSpan (l ^ n : O)`), where `u` runs over the units mod `N lⁿ`. Then `cycᵉ⁺¹ ψ (g) - 1`
(`cyclotomicPowDirichlet l (e + 1) ψ g - 1`) kills the character sum `∑_u s(u / N lⁿ) uᵉ ψ(u)` of
`s` in `O/lⁿ`. -/
lemma sub_one_smul_sum_eq_zero (hM : N * l ^ n ∣ M)
    (hg : (cyclotomicCharMod Ω (N * l ^ n) g : ZMod (N * l ^ n)) = a) {s : QZ → ℤ}
    (hG : ∀ {x : QZ}, M • x = 0 → a • (s x : ZMod (l ^ n)) - G x = s (a • x))
    (h_zero : derivativeSum e ψ L ∅ d G = 0) :
    (cyclotomicPowDirichlet l (e + 1) ψ g - 1 : O) •
        ((∑ u : (ZMod (N * l ^ n))ˣ, s (ofZMod (N * l ^ n) u) *
            ((u : ZMod (N * l ^ n)).val ^ e * ψ (u : ZMod (N * l ^ n)).val) : O) :
          QuotSpan (l ^ n : O)) =
      (0 : QuotSpan (l ^ n : O)) := by
  -- Let `Λ` be the character sum and `F` be `s` mod `lⁿ`. Equivariance gives
  -- `cycᵉ ψ (g) Λ (a F - G) = Λ F`, and the left side is `cycᵉ⁺¹ ψ (g) Λ F` since `Λ G = 0`.
  let F : QZ → ZMod (l ^ n) := fun x : QZ ↦ s x
  have killed {x : QuotSpan (l ^ n : O)} : l ^ n • x = 0 := nsmul_quot_eq_zero dvd_rfl x
  have h_sum : ((∑ u : (ZMod (N * l ^ n))ˣ, s (ofZMod (N * l ^ n) u) *
        ((u : ZMod (N * l ^ n)).val ^ e * ψ (u : ZMod (N * l ^ n)).val) : O) :
      QuotSpan (l ^ n : O)) = derivativeSum e ψ L ∅ d F := by
    rw [derivativeSum_empty, map_sum]
    refine sum_congr rfl fun u _ ↦ ?_
    simp only [F, Algebra.smul_def, map_mul, map_pow, map_natCast, map_intCast, Nat.cast_pow]
    ring
  have h_equiv : (cyclotomicPowDirichlet l e ψ g : O) • derivativeSum e ψ L ∅ d (a • F - G) =
      derivativeSum e ψ L ∅ d F :=
    cyclotomicPowDirichlet_smul_derivativeSum hM (by simp) hg (by simp) hG
  have h_sub : derivativeSum e ψ L ∅ d (a • F - G) = a • derivativeSum e ψ L ∅ d F := by
    rw [map_sub, map_nsmul, h_zero, sub_zero]
  -- On `O/lⁿ`, `cycᵉ⁺¹ ψ (g)` acts as `aᵉ⁺¹ ψ(a)` and `cycᵉ ψ (g)` as `aᵉ ψ(a)`.
  have h_scalar : (cyclotomicPowDirichlet l (e + 1) ψ g : O) • derivativeSum e ψ L ∅ d F =
      (cyclotomicPowDirichlet l e ψ g : O) • a • derivativeSum e ψ L ∅ d F := by
    rw [cyclotomicPowDirichlet_smul hg killed, cyclotomicPowDirichlet_smul hg killed]
    module
  rw [h_sum, sub_smul, one_smul, h_scalar, ← h_sub, h_equiv, sub_self]

end Derivative

end

end Selmer.OddPart
