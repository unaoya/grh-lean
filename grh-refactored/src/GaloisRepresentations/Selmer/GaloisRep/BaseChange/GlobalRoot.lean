module

public import NumberTheory.CyclotomicTower.ClassField.Global.CMSplittingCharacters
public import GaloisRepresentations.Selmer.GaloisRep.BaseChange.CommutingHeckeFamilies
public import NumberTheory.NumberFields.Adelic.Adeles.CMFields
public import GaloisRepresentations.Selmer.GaloisRep.BaseChange.IdeleHassePrinciple
public import GaloisRepresentations.Selmer.GaloisRep.BaseChange.AdelicPolynomialDescent

/-!
# Idele Hasse principle, unitary roots and rationality of adelic roots up to coboundary

The main setting is a cyclic extension `E'/E` of CM fields of prime degree with character `μ`
(`CyclotomicTower.IsStep`: `μ` kills `Eˣ`, and each idele `t` of `E` with `μ (t * star t) = 1` is a norm from
`E'` times an element of `Eˣ`) and Galois automorphism `σ`. For a unitary matrix `γ` and a
polynomial `z`, `Selmer.IsRootQuotient γ z a` means `a * z(γ)ᴴ = z(γ)`. The file proves a Hasse
principle for ideles in a single CM field `L` and develops the calculus of this relation. It
combines the two to show that an adelic root for a `σ`-fixed characteristic polynomial is rational
up to a coboundary.

## Main definitions and results

* `Selmer.exists_isSelfAdjoint_principalIdele_mul`: an adele `w` with `w = x * star w`, `x` in `L`,
  becomes conjugation invariant after multiplication by an element of `Lˣ`.
* `CyclotomicTower.IsStep.exists_isSelfAdjoint_of_mem_kerCompNorm`: the twisted form, for an idele in
  `kerCompNorm L μ` whose norm under a Galois automorphism `g` has this property, where `x` is fixed
  by `g` and `E'[x] = ⊤`. It uses the Artin map, Hasse's norm theorem and Hilbert 90 for ideles.
* `MatrixAlgebra.U.existsUnique_isRootQuotient`: if `z(γ)` is invertible there is exactly one unitary `a`.
* `Selmer.exists_global_root`: let `z` be a root for `P`, where `P` is the characteristic polynomial of
  a unitary matrix over `E'` and is fixed by `σ`. Then there are a rational `w` and an adelic `c`
  with the following property. Let `x = w * z * σ c`. At every adelic unitary `γ` killed by the
  radical of `P`, `x(γ)` is invertible, and `a = x(γ) / x(γ)ᴴ` satisfies `a * c(γ)ᴴ = c(γ)`.

Notions from other files:
* `NumberFields.adeleMap`: For an embedding f: K → L of number fields, the induced ring homomorphism from the
  finite adeles of K to those of L.
* `Selmer.kerCompNorm`: The group of finite ideles of E' whose norm to E is killed by μ.
* `MatrixAlgebra.U.mapEnd`: The endomorphism of the unitary group {g : gᴴg = 1} over R given by applying
  entrywise a ring endomorphism σ commuting with the involution.

## Relation to the literature

Known; see `GaloisRepresentations.Selmer.GaloisRep.BaseChange.PrimeDegreeTransfer` for sources.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower Existence FormalSeries MatrixAlgebra NumberFields Selmer ThetaFunction UnitaryGroups

@[expose] public section

/-!
## Rationality of adelic roots up to a coboundary

The global step of the comparison of traces for a cyclic extension `E'/E` of prime degree
(`CyclotomicTower.IsStep`, with its character `μ`). A root (`Selmer.IsNormRoot`) for a polynomial `P` is an adelic
polynomial `z` whose `σ`-norm `N` satisfies `γ = N(γ) / N(γ)ᴴ` at unitary `γ` with characteristic
polynomial `P`, with a determinant condition given by `μ`.

The proof of `Selmer.exists_global_root` works in the CM fields `E'[X] / (q)` for the prime factors `q`
of `P`, applies the Hasse principle `CyclotomicTower.IsStep.exists_isSelfAdjoint_of_mem_kerCompNorm` at each
prime factor fixed by `σ`, and glues along the orbits of `σ`.
-/

section GlobalRoot

open NumberField Matrix Polynomial UniqueFactorizationMonoid AdjoinRoot MulAction Function
  Norms.L2Operator Algebra AlgEquiv MulDistribMulAction Ideal ComplexConjugate Ring

/-- The finite idele of `y` in `Lˣ` is the image of `y` in the finite adeles. -/
private lemma Selmer.coe_principalIdele {L : Type*} [Field L] [NumberField L] (y : Lˣ) :
    ((principalIdele y : (𝔸f L)ˣ) : 𝔸f L) = algebraMap L (𝔸f L) y :=
  rfl

/-- The Hasse principle at one prime factor `q`, for the step `E'/E` with character `μ` and `σ` of
prime order `p`. Here `θ` presents the adeles of the CM field `L = E'[X] / (q)` as adelic
polynomials modulo `q`, and `T c = z * σ c`. Here `θ (f̄(v)) = star (θ f)`, `θ z` is a unit with
norm in `kerCompNorm E' μ`, and `q` divides `(X * N̄(v) - N) ^ m` for the twisted norm `N` of `z`.
For `l = p`, or `l = 1` when `σ` fixes `q`, some `y` in `Lˣ` and `c` with `θ c` a unit make
`star (θ c) * (y * θ (T^[l] c))` self-adjoint. -/
private lemma CyclotomicTower.IsStep.exists_isSelfAdjoint_principalIdele_of_dvd_pow {E E' : Type} [Field E]
    [CMType E] [Field E'] [NumberField E'] [IsCMField E'] [Algebra E E'] {p : ℕ}
    {μ : (𝔸f E)ˣ →* ℂˣ} [hμ : IsStep (E := E) E' μ]
    {σ : Gal(E'/E)} (hp : p.Prime) (hσ_pow : σ ^ p = 1) (hσ : σ ≠ 1) {q v : E'[X]}
    [Fact (Irreducible q)] [IsCMField (AdjoinRoot q)]
    {θ : (𝔸f E')[X] →ₐ[𝔸f E'] 𝔸f (AdjoinRoot q)} (hθ : θ = aeval (root q : 𝔸f (AdjoinRoot q)))
    (hθ_surj : Surjective θ)
    (hθ_dvd : ∀ f : (𝔸f E')[X], q.map (algebraMap E' (𝔸f E')) ∣ f → θ f = 0)
    (hθ_star : ∀ f : (𝔸f E')[X],
      θ ((f.map conj).comp (v.map (algebraMap E' (𝔸f E')))) = star (θ f))
    {z : (𝔸f E')[X]} (hz_unit : IsUnit (θ z))
    (hz_norm : ∃ d ∈ kerCompNorm E' μ, d.val = Algebra.norm (𝔸f E') (θ z))
    {T : (𝔸f E')[X] → (𝔸f E')[X]}
    (hT : T = fun c : (𝔸f E')[X] ↦ z * mapRingHom (adeleMap σ.toRingHom) c) {m : ℕ}
    (h_dvd : q.map (algebraMap E' (𝔸f E')) ∣
      (X * ((twistedNorm (.map (adeleMap σ)) p z).map conj).comp
        (v.map (algebraMap E' (𝔸f E'))) - twistedNorm (.map (adeleMap σ)) p z) ^ m)
    {l : ℕ} (hl : σ • q = q ∧ l = 1 ∨ l = p) :
    ∃ (y : (AdjoinRoot q)ˣ) (c : (𝔸f E')[X]), IsUnit (θ c) ∧
      IsSelfAdjoint (star (θ c) * ((principalIdele y).val * θ (T^[l] c))) := by
  -- the twisted norm `N` of `z` is `T^[p] 1`
  have norm_eq : T^[p] 1 = twistedNorm (.map (adeleMap σ)) p z := by
    rw [hT, iterate_mul_apply, map_one, mul_one, twistedNorm_map_eq_prod]
    exact Finset.prod_congr rfl fun i _ ↦ Polynomial.mapRingHom_pow_apply _ i z
  -- the adeles of `L` have no nilpotents, so `N = root * star N` holds in them
  have h_reduced : IsReduced (𝔸f (AdjoinRoot q)) :=
    isReduced_of_injective (RingHom.pi (evalAt (E := AdjoinRoot q))) DFunLike.coe_injective
  have θ_X : θ X = root q := by rw [hθ, aeval_X]
  set D : (𝔸f E')[X] :=
    X * ((T^[p] 1).map conj).comp (v.map (algebraMap E' (𝔸f E'))) - T^[p] 1 with hD
  have h_pow : θ D ^ m = 0 := by
    rw [← map_pow, hD, norm_eq]
    exact hθ_dvd _ h_dvd
  have h_zero : θ D = 0 := IsNilpotent.eq_zero ⟨m, h_pow⟩
  have h_norm : root q * star (θ (T^[p] 1)) = θ (T^[p] 1) := by
    rwa [hD, map_sub, map_mul, θ_X, hθ_star, sub_eq_zero] at h_zero
  obtain ⟨h_fix, rfl⟩ | rfl := hl
  · -- `σ` fixes `q`: it extends to an automorphism `g` of `L` of order `p` that fixes the root,
    -- and the Hasse principle for `g` applies to the idele `θ z`
    rw [smul_eq_map E' σ] at h_fix
    let g : AdjoinRoot q ≃ₐ[E] AdjoinRoot q := mapAlgEquiv σ q q (.of_eq h_fix)
    have g_conj : Semiconj (of q) σ g := by simp [g, Semiconj]
    have g_root : g (root q) = root q := by simp [g]
    have g_ord : orderOf g = p := orderOf_eq_of_semiconj hp hσ_pow hσ g_conj g_root
    obtain ⟨d, hd, hd_norm⟩ := hz_norm
    -- the norm of `θ z` from `L` to `E` is that of `d` from `E'` to `E`
    have h_norm_eq : Units.map (adeleNorm E (AdjoinRoot q)) hz_unit.unit =
        Units.map (adeleNorm E E') d := by
      ext
      simp [hd_norm]
    have z_mem : hz_unit.unit ∈ kerCompNorm (AdjoinRoot q) μ := (congrArg μ h_norm_eq).trans hd
    have T_conj : Semiconj θ T fun a ↦ θ z * adeleMap g a := by
      intro f
      simp [hθ, hT, g, aeval_def, hom_eval₂, eval₂_map, algebraMap_eq_finAdeleIncl, RingHom.comp]
    have T_iterate : θ (T^[p] 1) = ∏ i ∈ Finset.range (orderOf g),
        adeleMap (↑(g ^ i) : AdjoinRoot q →+* AdjoinRoot q) (θ z) := by
      rw [g_ord, T_conj.iterate_right p 1, map_one, iterate_mul_apply, map_one, mul_one]
      simp only [adeleMap_gal_pow]
    set N : 𝔸f (AdjoinRoot q) := ∏ i ∈ Finset.range (orderOf g),
      adeleMap (↑(g ^ i) : AdjoinRoot q →+* AdjoinRoot q) (hz_unit.unit : 𝔸f (AdjoinRoot q))
      with hN
    have h_prod : N = (root q : 𝔸f (AdjoinRoot q)) * star N := by
      rw [hN, IsUnit.unit_spec, ← T_iterate]
      exact h_norm.symm
    obtain ⟨y, c, hc, h_adj⟩ :=
      hμ.exists_isSelfAdjoint_of_mem_kerCompNorm g_root adjoinRoot_eq_top _ z_mem h_prod
    obtain ⟨c, rfl⟩ := hθ_surj c
    refine ⟨y, c, hc, ?_⟩
    have h_eq : (principalIdele y).val * θ (T^[1] c) =
        (principalIdele y * hz_unit.unit).val * adeleMap g (θ c) := by
      rw [iterate_one, T_conj c, Units.val_mul, IsUnit.unit_spec, mul_assoc]
    rw [h_eq]
    exact h_adj
  · -- `l = p`, and `θ (T^[p] 1)` is the norm `N`: take `c = 1`, and `y` from `N = root * star N`
    -- alone
    obtain ⟨y, hy⟩ := exists_isSelfAdjoint_principalIdele_mul _ h_norm.symm
    refine ⟨y, 1, by simp, ?_⟩
    rw [map_one, star_one, one_mul]
    exact hy

open scoped Classical in
/-- Transport along the orbits of `σ` (as `τ` on the prime factors `q` of `P`). `θ q` evaluates at
the root of `q` in `𝔸f (E'[X] / (q))`, and `T c = z * σ c` with all `θ q z` units. If at each `q`
some unit `y` and `c` with `θ q c` a unit make `star (θ q c) * (y * θ q (T^[period of q] c))`
self-adjoint, then some `y q`, `c₀ q` make `y q * θ q (T c)` a unit and `star (θ q c)` times it
self-adjoint at all `q`, for every `c` with `θ q c = θ q (c₀ q)` for all `q`. -/
private lemma Selmer.exists_isSelfAdjoint_principalIdele_of_forall_minimalPeriod {E E' : Type}
    [Field E] [Field E'] [NumberField E'] [Algebra E E'] {P : E'[X]}
    [∀ q : primeFactors P, Fact (Irreducible q.val)]
    [∀ q : primeFactors P, IsCMField (AdjoinRoot q.val)]
    (θ : ∀ q : primeFactors P, (𝔸f E')[X] →ₐ[𝔸f E'] 𝔸f (AdjoinRoot q.val))
    (hθ : ∀ q : primeFactors P, θ q = aeval (root q.val : 𝔸f (AdjoinRoot q.val)))
    {σ : Gal(E'/E)} (τ : primeFactors P ≃ primeFactors P)
    (hτ : ∀ q : primeFactors P, σ • q.val = (τ q).val)
    {z : (𝔸f E')[X]} (hz_unit : ∀ q : primeFactors P, IsUnit (θ q z)) {T : (𝔸f E')[X] → (𝔸f E')[X]}
    (hT : T = fun c : (𝔸f E')[X] ↦ z * mapRingHom (adeleMap σ.toRingHom) c)
    (h_hasse : ∀ q : primeFactors P, ∃ (y : (AdjoinRoot q.val)ˣ) (c : (𝔸f E')[X]),
      IsUnit (θ q c) ∧
        IsSelfAdjoint (star (θ q c) * ((principalIdele y).val * θ q (T^[minimalPeriod τ q] c)))) :
    ∃ (y : ∀ q : primeFactors P, (AdjoinRoot q.val)ˣ) (c₀ : primeFactors P → (𝔸f E')[X]),
      ∀ c : (𝔸f E')[X], (∀ q : primeFactors P, θ q c = θ q (c₀ q)) → ∀ q : primeFactors P,
        IsUnit ((principalIdele (y q)).val * θ q (T c)) ∧
          IsSelfAdjoint (star (θ q c) * ((principalIdele (y q)).val * θ q (T c))) := by
  -- `σ` induces `g q : L q ≃ L (τ q)`, which carries `T` to a twisted multiplication by `z`
  have τ_map (q : primeFactors P) : Associated (q.val.map σ) (τ q).val := by
    have h_smul : σ • q.val = (τ q).val := hτ q
    rw [smul_eq_map E' σ] at h_smul
    exact .of_eq h_smul
  let g (q : primeFactors P) : AdjoinRoot q.val ≃ₐ[E] AdjoinRoot (τ q).val :=
    mapAlgEquiv σ q (τ q) (τ_map q)
  have θ_T (q : primeFactors P) (f : (𝔸f E')[X]) :
      θ (τ q) (T f) = θ (τ q) z * adeleMap (g q) (θ q f) := by
    simp [hθ, g, hT, aeval_def, hom_eval₂, eval₂_map, algebraMap_eq_finAdeleIncl, RingHom.comp]
  exact exists_isSelfAdjoint_along_orbits τ (fun q f ↦ θ q f) (fun _ ↦ principalIdele)
    (fun q ↦ adeleMap (g q)) hz_unit θ_T h_hasse

open scoped Classical in
/-- From solutions on the orbits to one global solution: transport along the orbits of `σ`, which
permutes the prime factors `q` of `P` as `τ`, then glue by the Chinese remainder theorem. Here
`v * X ≡ 1` mod `P`, and `θ q` presents the adeles of `E'[X] / (q)` as adelic polynomials modulo
`q`. Also `z` is a unit mod each `q` and `T c = z * σ c`. For each `q`, some unit `y` of `E'[X]/(q)`
and some `c` that is a unit mod `q` make `star c · y · T^[k] c` self-adjoint mod `q`, where `k` is
the length of the `τ`-orbit of `q`. Then some `w` over `E'` and adelic `c` make `x = w * T c`
satisfy, at each adelic unitary `γ` killed by the radical of `P`: `x(γ)` is a unit, and
`a * x(γ)ᴴ = x(γ)` implies `a * c(γ)ᴴ = c(γ)`. -/
private lemma Selmer.exists_isUnit_aeval_and_isRootQuotient_of_isSelfAdjoint {E E' n : Type} [Field E]
    [Field E'] [NumberField E'] [IsCMField E'] [Algebra E E'] [Fintype n] [DecidableEq n]
    {P v v' : E'[X]} (hv : v' * P + v * X = 1) [∀ q : primeFactors P, Fact (Irreducible q.val)]
    [∀ q : primeFactors P, IsCMField (AdjoinRoot q.val)]
    (θ : ∀ q : primeFactors P, (𝔸f E')[X] →ₐ[𝔸f E'] 𝔸f (AdjoinRoot q.val))
    (hθ : ∀ q : primeFactors P, θ q = aeval (root q.val : 𝔸f (AdjoinRoot q.val)))
    (hθ_surj : ∀ q : primeFactors P, Surjective (θ q))
    (hθ_ker : ∀ (q : primeFactors P) (f : (𝔸f E')[X]),
      θ q f = 0 ↔ q.val.map (algebraMap E' (𝔸f E')) ∣ f)
    (hθ_rat : ∀ (q : primeFactors P) (f : E'[X]),
      θ q (f.map (algebraMap E' (𝔸f E'))) = AdjoinRoot.mk q.val f)
    (hθ_star : ∀ (q : primeFactors P) (f : (𝔸f E')[X]),
      θ q ((f.map conj).comp (v.map (algebraMap E' (𝔸f E')))) = star (θ q f))
    {σ : Gal(E'/E)} (τ : primeFactors P ≃ primeFactors P)
    (hτ : ∀ q : primeFactors P, σ • q.val = (τ q).val)
    {z : (𝔸f E')[X]} (hz_unit : ∀ q : primeFactors P, IsUnit (θ q z)) (T : (𝔸f E')[X] → (𝔸f E')[X])
    (hT : T = fun c : (𝔸f E')[X] ↦ z * mapRingHom (adeleMap σ.toRingHom) c)
    (h_hasse : ∀ q : primeFactors P, ∃ (y : (AdjoinRoot q.val)ˣ) (c : (𝔸f E')[X]),
      IsUnit (θ q c) ∧
        IsSelfAdjoint (star (θ q c) * ((principalIdele y).val * θ q (T^[minimalPeriod τ q] c)))) :
    ∃ (w : E'[X]) (c : (𝔸f E')[X]), ∀ γ : Gf E' n,
      aeval γ.val.val ((radical P).map (algebraMap E' (𝔸f E'))) = 0 →
      IsUnit (aeval γ.val.val (w.map (algebraMap E' (𝔸f E')) * T c)) ∧
        ∀ a : Matrix n n (𝔸f E'), IsRootQuotient γ (w.map (algebraMap E' (𝔸f E')) * T c) a →
          IsRootQuotient γ c a := by
  -- transport along the orbits of `τ`
  obtain ⟨y, c₀, h_local⟩ :=
    exists_isSelfAdjoint_principalIdele_of_forall_minimalPeriod θ hθ τ hτ hz_unit hT h_hasse
  -- choose `c` and `w` by the Chinese remainder theorem, and an inverse `x'` of `x` modulo each `q`
  obtain ⟨c, hc⟩ : ∃ c : (𝔸f E')[X], ∀ q : primeFactors P,
      q.val.map (algebraMap E' (𝔸f E')) ∣ c - c₀ q :=
    exists_forall_map_dvd_sub (algebraMap E' (𝔸f E')) P c₀
  obtain ⟨w, hw⟩ : ∃ w : E'[X], ∀ q : primeFactors P,
      q.val.map (RingHom.id E') ∣ w - (y q).val.out :=
    exists_forall_map_dvd_sub (RingHom.id E') P fun q ↦ (y q).val.out
  refine ⟨w, c, fun γ hγ ↦ ?_⟩
  set x : (𝔸f E')[X] := w.map (algebraMap E' (𝔸f E')) * T c with hx
  obtain ⟨x', hx'⟩ : ∃ x' : (𝔸f E')[X], ∀ q : primeFactors P,
      q.val.map (algebraMap E' (𝔸f E')) ∣ x' - surjInv (hθ_surj q) (θ q x)⁻¹ʳ :=
    exists_forall_map_dvd_sub (algebraMap E' (𝔸f E')) P fun q ↦ surjInv (hθ_surj q) (θ q x)⁻¹ʳ
  -- read the congruences modulo `q` as equalities in `AdjoinRoot q.val` and its adeles
  have hc_eq (q : primeFactors P) : θ q c = θ q (c₀ q) := by
    simpa only [← hθ_ker, map_sub, sub_eq_zero] using hc q
  have hw_eq (q : primeFactors P) : AdjoinRoot.mk q.val w = (y q).val := by
    have h_mk : AdjoinRoot.mk q.val w = AdjoinRoot.mk q.val (y q).val.out := by
      simpa only [Polynomial.map_id, ← mk_eq_mk] using hw q
    exact h_mk.trans (Quot.out_eq _)
  have hx'_eq (q : primeFactors P) : θ q x' = (θ q x)⁻¹ʳ := by
    simpa only [← hθ_ker, map_sub, sub_eq_zero, surjInv_eq] using hx' q
  have local_prop (q : primeFactors P) :
      IsUnit (θ q x) ∧ IsSelfAdjoint (star (θ q c) * θ q x) := by
    have θ_x : θ q x = (principalIdele (y q)).val * θ q (T c) := by
      rw [hx, map_mul, hθ_rat, hw_eq, coe_principalIdele]
    rw [θ_x]
    exact h_local c hc_eq q
  choose x_unit x_adj using local_prop
  -- an identity under all `θ q` holds modulo the radical of `P`, hence at `γ`
  have glue {f f' : (𝔸f E')[X]} (h_eq : ∀ q : primeFactors P, θ q f = θ q f') :
      aeval γ.val.val f = aeval γ.val.val f' := by
    refine aeval_eq_of_forall_map_dvd_sub _ hγ fun q hq ↦ (hθ_ker ⟨q, hq⟩ _).mp ?_
    rw [map_sub, h_eq, sub_self]
  -- `P` is a multiple of its radical, so `γ` is a root of `P`
  have hγP : aeval γ.val.val (P.map (algebraMap E' (𝔸f E'))) = 0 :=
    aeval_eq_zero_of_dvd_aeval_eq_zero (Polynomial.map_dvd _ (radical_dvd_self (a := P))) hγ
  -- `v` inverts `X` modulo `P`, so `f ↦ f̄(v)` represents the adjoint at `γ`
  have v_inv : aeval γ.val.val (v.map (algebraMap E' (𝔸f E'))) * γ.val.val = 1 := by
    have h_bezout : aeval γ.val.val ((v' * P + v * X).map (algebraMap E' (𝔸f E'))) = 1 := by
      rw [hv, Polynomial.map_one, map_one]
    simpa [hγP] using h_bezout
  have h_inv (q : primeFactors P) : θ q x * θ q x' = 1 := by
    rw [hx'_eq, mul_inverse_cancel _ (x_unit q)]
  exact isUnit_and_isRootQuotient_of_isSelfAdjoint θ glue (U.conjTranspose_aeval v_inv) hθ_star
    h_inv x_adj

open scoped Classical in
/-- Let `E'/E` be a step with character `μ`, `σ ≠ 1` with `σ ^ p = 1`, `p` prime, `P` the `σ`-fixed
characteristic polynomial of a unitary matrix over `E'`, and `z` a norm root for `P` (its twisted
norm `N` has `γ * N(γ)ᴴ = N(γ)` at adelic unitary `γ` with charpoly `P`;
`det z(A) ∈ kerCompNorm E' μ` if `P(A) = 0`). Then some `w` over `E'` and adelic `c` make
`x = w * z * σ c` satisfy, at each `γ` killed by the radical of `P`: `x(γ)` is a unit, and
`a * x(γ)ᴴ = x(γ)` gives `a * c(γ)ᴴ = c(γ)`. -/
lemma Selmer.exists_global_root {E E' n : Type} [Field E] [CMType E] [Field E'] [NumberField E']
    [IsCMField E'] [Algebra E E'] [Fintype n] [DecidableEq n] {p : ℕ} {μ : (𝔸f E)ˣ →* ℂˣ}
    [hμ : IsStep (E := E) E' μ]
    {σ : Gal(E'/E)} (hp : p.Prime) (hσ_pow : σ ^ p = 1) (hσ : σ ≠ 1) {P : E'[X]}
    (hP : ∃ γ' : U (1 : Matrix n n E'), γ'.val.val.charpoly = P) (hP_fix : σ • P = P)
    {z : (𝔸f E')[X]}
    (hz : IsNormRoot n (adeleMap σ) p 1 (kerCompNorm E' μ) (P.map (algebraMap E' (𝔸f E'))) z) :
    ∃ (w : E'[X]) (c : (𝔸f E')[X]),
      let x : (𝔸f E')[X] := w.map (algebraMap E' (𝔸f E')) * (z * c.map (adeleMap σ))
      ∀ γ : Gf E' n,
        aeval γ.val.val ((UniqueFactorizationMonoid.radical P).map (algebraMap E' (𝔸f E'))) = 0 →
        IsUnit (aeval γ.val.val x) ∧
          ∀ a : Matrix n n (𝔸f E'), IsRootQuotient γ x a → IsRootQuotient γ c a := by
  -- Work in the CM fields `L q = E'[X] / (q)` for the prime factors `q` of `P`, permuted by `σ`.
  -- At each `q` the Hasse principle gives a rational `y` and an adelic `c` making
  -- `y * T^[period] c / c` invariant under conjugation; transport these along the orbits of `σ`,
  -- and glue by the Chinese remainder theorem.
  obtain ⟨γ', hγ'⟩ := hP
  have hp_fact : Fact p.Prime := ⟨hp⟩
  let k : E' →+* 𝔸f E' := algebraMap E' (𝔸f E')
  let T (c : (𝔸f E')[X]) : (𝔸f E')[X] := z * mapRingHom (adeleMap σ.toRingHom) c
  -- `γ₀`, the image of `γ'`, is an adelic unitary element with characteristic polynomial `P`
  obtain ⟨γ₀, hγ₀⟩ : ∃ γ₀ : Gf E' n, γ₀.val.val.charpoly = P.map k :=
    ⟨U.map k (fun x : E' ↦ (star_algebraMap_finAdele x).symm) (one_map_ringHom k) γ',
      (charpoly_map γ'.val.val k).trans (congrArg (Polynomial.map k) hγ')⟩
  -- `γ'` is invertible, so `v' * P + v * X = 1` for some `v'` and `v`
  obtain ⟨v', v, hv⟩ : IsCoprime P X := by
    rw [← hγ']
    exact isUnit_aeval_iff_isCoprime.mp (by simp)
  have P_ne : P ≠ 0 := by
    rw [← hγ']
    exact (charpoly_monic _).ne_zero
  have fac (q : primeFactors P) : Fact (Irreducible q.val) ∧ q.val.Monic ∧ q.val ∣ P := by
    have h_mem : q.val ∈ normalizedFactors P := mem_primeFactors.mp q.property
    exact ((Polynomial.mem_normalizedFactors_iff P_ne).mp h_mem).imp_left Fact.mk
  choose irred monic dvd_P using fac
  -- `σ` permutes the prime factors of `P`
  let τ : primeFactors P ≃ primeFactors P :=
    (toPerm σ).subtypePermOfFintype fun q hq ↦ smul_mem_primeFactors_of_smul_eq P_ne hP_fix hq
  -- the twisted norm `N` of `z` has `N = X * N̄(v)` at `γ₀`; `P` divides a power of the difference
  have hv_map : v'.map k * P.map k + v.map k * X = 1 := by
    simpa using congrArg (Polynomial.map k) hv
  have norm_dvd : P.map k ∣ (X * ((twistedNorm (.map (adeleMap σ)) p z).map conj).comp (v.map k) -
      twistedNorm (.map (adeleMap σ)) p z) ^ Fintype.card n :=
    IsNormRoot.dvd_pow_of_charpoly_eq hz hγ₀ hv_map
  -- the roots of `P` have absolute value `1`, so each `L q` is a CM field
  have unit_root (q : primeFactors P) (φ : E' →+* ℂ) (x : ℂ) (hx : x ∈ (q.val.map φ).roots) :
      x * star x = ((1 : ℚ) : ℂ) := by
    exact_mod_cast U.mul_star_eq_one_of_mem_roots_of_dvd γ' φ hγ' (dvd_P q) hx
  -- `θ q` is evaluation at the root of `q`, an adele of `L q`; it presents the adeles of `L q` as
  -- the adelic polynomials modulo `q`
  let θ (q : primeFactors P) : (𝔸f E')[X] →ₐ[𝔸f E'] 𝔸f (AdjoinRoot q.val) :=
    aeval (root q.val : 𝔸f (AdjoinRoot q.val))
  have h_presentation (q : primeFactors P) : ∃ _ : IsCMField (AdjoinRoot q.val),
      root q.val * star (root q.val) = ((1 : ℚ) : AdjoinRoot q.val) ∧
      IsFinAdelePresentation q.val (θ q) :=
    adjoinRoot_cm_presentation (monic q) (unit_root q)
  choose isCM root_star θ_presents using h_presentation
  have surj (q : primeFactors P) : Surjective (θ q) := (θ_presents q).surjective
  have ker (q : primeFactors P) (f : (𝔸f E')[X]) : θ q f = 0 ↔ q.val.map k ∣ f :=
    (θ_presents q).eq_zero_iff f
  have θ_rat (q : primeFactors P) (f : E'[X]) : θ q (f.map k) = mk q.val f :=
    (θ_presents q).apply_map f
  have θ_comp_v_eq_star (q : primeFactors P) (f : (𝔸f E')[X]) :
      θ q ((f.map conj).comp (v.map k)) = star (θ q f) := by
    have h_bezout : mk q.val (v' * P + v * X) = 1 := by rw [hv, map_one]
    have h_inv : mk q.val v * root q.val = 1 := by
      simpa [mk_eq_zero.mpr (dvd_P q)] using h_bezout
    have h_star : root q.val * star (root q.val) = 1 := by simpa using root_star q
    exact (θ_presents q).apply_map_conj_comp (left_inv_eq_right_inv h_inv h_star) f
  -- `θ q z` is an idele of `L q` whose norm to the ideles of `E'` lies in `kerCompNorm E' μ`
  have z_norm (q : primeFactors P) :
      ∃ d ∈ kerCompNorm E' μ, d.val = Algebra.norm (𝔸f E') (θ q z) := by
    obtain ⟨-, hz_roots⟩ := hz
    obtain ⟨h_det, -⟩ := hz_roots γ₀ hγ₀
    exact exists_mem_coe_eq_norm_aeval_of_forall_det_aeval_mem h_det
      ((ker q _).mpr (map_dvd k (dvd_P q)))
  have z_unit (q : primeFactors P) : IsUnit (θ q z) := by
    obtain ⟨d, -, hd_norm⟩ := z_norm q
    exact lmul_isUnit_iff.mp ((LinearMap.isUnit_iff_isUnit_det _).mpr ⟨d, hd_norm⟩)
  -- the Hasse principle at `q`, for `T` iterated once round the orbit of `q`
  have hasse (q : primeFactors P) : ∃ (y : (AdjoinRoot q.val)ˣ) (c : (𝔸f E')[X]), IsUnit (θ q c) ∧
      IsSelfAdjoint (star (θ q c) * ((principalIdele y).val * θ q (T^[minimalPeriod τ q] c))) := by
    have τ_pow : (τ ^ p) q = q := by simp [τ, ← toPermHom_apply, ← map_pow, hσ_pow]
    have h_period : σ • q.val = q.val ∧ minimalPeriod τ q = 1 ∨ minimalPeriod τ q = p := by
      obtain h_fix | h_move := eq_or_ne (τ q) q
      · exact .inl ⟨congrArg Subtype.val h_fix, minimalPeriod_eq_one_iff_isFixedPt.mpr h_fix⟩
      · exact .inr (minimalPeriod_eq_prime τ_pow h_move)
    exact IsStep.exists_isSelfAdjoint_principalIdele_of_dvd_pow hp hσ_pow hσ rfl (surj q)
      (fun f hf ↦ (ker q f).mpr hf) (θ_comp_v_eq_star q) (z_unit q) (z_norm q) rfl
      ((map_dvd k (dvd_P q)).trans norm_dvd) h_period
  -- transport along the orbits of `τ`, and glue by the Chinese remainder theorem
  exact exists_isUnit_aeval_and_isRootQuotient_of_isSelfAdjoint (n := n) hv θ (fun _ ↦ rfl) surj
    ker θ_rat θ_comp_v_eq_star τ (fun _ ↦ rfl) z_unit T rfl hasse

end GlobalRoot
