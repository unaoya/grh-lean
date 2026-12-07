module

public import NumberTheory.CyclotomicTower.ClassField.Global.CMSplittingCharacters
public import GaloisRepresentations.Selmer.GaloisRep.BaseChange.CommutingHeckeFamilies
public import NumberTheory.NumberFields.Adelic.Adeles.CMFields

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

/-- If `v(γ)` inverts the unitary matrix `γ`, the adjoint of `f(γ)` is obtained by conjugating the
coefficients of `f` and substituting `v` for `X`. -/
lemma MatrixAlgebra.U.conjTranspose_aeval {R n : Type} [CommRing R] [StarRing R] [Fintype n] [DecidableEq n]
    {γ : U (1 : Matrix n n R)} {v : R[X]}
    (hv : aeval (γ : Matrix n n R) v * (γ : Matrix n n R) = 1) (f : R[X]) :
    (aeval (γ : Matrix n n R) f)ᴴ = aeval (γ : Matrix n n R) ((f.map conj).comp v) := by
  have h_inv : (γ : Matrix n n R)ᴴ = aeval (γ : Matrix n n R) v := by
    simpa using left_inv_eq_left_inv γ.property hv
  calc (aeval (γ : Matrix n n R) f)ᴴ = aeval (γ : Matrix n n R)ᴴ (f.map conj) :=
        star_aeval (R := R) (γ : Matrix n n R) f
    _ = aeval (γ : Matrix n n R) ((f.map conj).comp v) := by rw [h_inv, aeval_comp]

/-- The complex eigenvalues of a unitary matrix over a CM field have absolute value `1`. -/
lemma MatrixAlgebra.U.mul_star_eq_one_of_isRoot_charpoly {K n : Type} [Field K] [NumberField K]
    [IsCMField K] [Fintype n] [DecidableEq n] (γ : U (1 : Matrix n n K)) (φ : K →+* ℂ) {x : ℂ}
    (hx : ((γ : Matrix n n K).charpoly.map φ).IsRoot x) : x * star x = 1 := by
  have h_eigen : x ∈ spectrum ℂ ((γ : Matrix n n K).map φ) := by
    rw [← charpoly_map] at hx
    exact mem_spectrum_of_isRoot_charpoly hx
  have h_unitary : (γ : Matrix n n K).map φ ∈ unitaryGroup n ℂ :=
    U_one_mem_unitaryGroup (U.map φ (by simp) (one_map_ringHom φ) γ)
  exact Unitary.mul_star_self_of_mem (spectrum_subset_unitary_of_mem_unitary h_unitary h_eigen)

open scoped Classical in
/-- The Chinese remainder theorem for the prime factors of `P`, after a change of coefficients. -/
lemma Selmer.exists_forall_map_dvd_sub {K S : Type} [Field K] [CommRing S] (f : K →+* S) (P : K[X])
    (x : primeFactors P → S[X]) : ∃ r : S[X], ∀ q : primeFactors P, q.val.map f ∣ r - x q := by
  have h_coprime : Pairwise fun q q' : primeFactors P ↦
      IsCoprime (span {q.val.map f}) (span {q'.val.map f}) := by
    intro q q' h_ne
    have h_rel : IsRelPrime q.val q'.val :=
      pairwise_primeFactors_isRelPrime q.property q'.property (Subtype.coe_injective.ne h_ne)
    rw [isCoprime_span_singleton_iff]
    exact h_rel.isCoprime.map (mapRingHom f)
  obtain ⟨r, hr⟩ : ∃ r : S[X], ∀ q : primeFactors P, r - x q ∈ span {q.val.map f} :=
    exists_forall_sub_mem_ideal h_coprime x
  exact ⟨r, fun q ↦ mem_span_singleton.mp (hr q)⟩

open scoped Classical in
/-- Polynomials congruent modulo every prime factor of `P` agree at an element killed by the
radical of `P`. -/
lemma Selmer.aeval_eq_of_forall_map_dvd_sub {K S A : Type} [Field K] [CommRing S] [Ring A]
    [Algebra S A] (f : K →+* S) {P : K[X]} {a : A}
    (ha : aeval a ((UniqueFactorizationMonoid.radical P).map f) = 0) {g g' : S[X]}
    (hg : ∀ q ∈ primeFactors P, q.map f ∣ g - g') : aeval a g = aeval a g' := by
  have h_coprime : (primeFactors P : Set K[X]).Pairwise fun q q' ↦ IsCoprime (q.map f) (q'.map f) :=
    pairwise_primeFactors_isRelPrime.imp fun q q' h_rel ↦ h_rel.isCoprime.map (mapRingHom f)
  have h_dvd : ∏ q ∈ primeFactors P, q.map f ∣ g - g' := Finset.prod_dvd_of_coprime h_coprime hg
  -- the radical of `P` is the product of its prime factors
  have h_rad_dvd : (radical P).map f ∣ g - g' := by
    rw [UniqueFactorizationMonoid.radical, Polynomial.map_prod]
    exact h_dvd
  have h_zero : aeval a (g - g') = 0 := aeval_eq_zero_of_dvd_aeval_eq_zero h_rad_dvd ha
  rwa [map_sub, sub_eq_zero] at h_zero

/-- Each orbit of a permutation `τ` of a finite type has a representative `r a`, and the position
`j a` of `a` on its orbit, counted from `r a`, grows by one modulo the period under `τ`. -/
lemma Selmer.exists_orbit_representatives {α : Type} [Finite α] (τ : α ≃ α) :
    ∃ (r : α → α) (j : α → ℕ),
      (∀ a : α, r (τ a) = r a) ∧
      (∀ a : α, j a < minimalPeriod τ (r a)) ∧
      (∀ a : α, a = τ^[j a] (r a)) ∧
      ∀ a : α, j (τ a) = (j a + 1) % minimalPeriod τ (r a) := by
  let r (a : α) : α :=
    haveI : Nonempty α := ⟨a⟩
    invFun (periodicOrbit τ) (periodicOrbit τ a)
  have h_mem (a : α) : r (τ a) = r a ∧ a ∈ periodicOrbit τ (r a) := by
    simp [r, τ.injective.mem_periodicPts, invFun_eq, periodicOrbit_apply_eq]
  have h_orbit (a : α) : r (τ a) = r a ∧ ∃ j < minimalPeriod τ (r a), a = τ^[j] (r a) := by
    simpa [periodicOrbit] using h_mem a
  choose r_τ j j_lt hr using h_orbit
  refine ⟨r, j, r_τ, j_lt, hr, fun a ↦ ?_⟩
  rw [← r_τ a]
  -- both sides are the position of `τ a` on the orbit of `r (τ a)`
  have h_iter : τ^[j (τ a)] (r (τ a)) = τ^[(j a + 1) % minimalPeriod τ (r (τ a))] (r (τ a)) := by
    rw [← hr (τ a), iterate_mod_minimalPeriod_eq, r_τ, iterate_succ_apply', ← hr a]
  exact iterate_injOn_Iio_minimalPeriod (j_lt (τ a)) (Nat.mod_lt _ (j_lt (τ a)).pos) h_iter

/-- Transport along the orbits of `τ`. Let `θ a` read `B` in a star ring `A a`, with
`θ (τ a) (T b) = u (τ a) * g a (θ a b)` for units `u`. If at each `a` some `b` with `θ a b` a unit
and `y` in `Y a` make `star (θ a b) * (ι a y * θ a (T^[period of a] b))` self-adjoint, then some
`y a`, `c a` make `ι a (y a) * θ a (T b)` a unit and `star (θ a b)` times it self-adjoint, at every
`a`, whenever `θ a b = θ a (c a)` for all `a`. -/
lemma Selmer.exists_isSelfAdjoint_along_orbits {α B : Type} [Finite α] {A Y : α → Type}
    [∀ a : α, CommRing (A a)] [∀ a : α, StarRing (A a)] [∀ a : α, Monoid (Y a)] (τ : α ≃ α)
    (θ : ∀ a : α, B → A a) (ι : ∀ a : α, Y a →* (A a)ˣ) (g : ∀ a : α, A a →+* A (τ a))
    {u : ∀ a : α, A a} (hu : ∀ a : α, IsUnit (u a)) {T : B → B}
    (hT : ∀ (a : α) (b : B), θ (τ a) (T b) = u (τ a) * g a (θ a b))
    (h_period : ∀ a : α, ∃ (y : Y a) (b : B), IsUnit (θ a b) ∧
      IsSelfAdjoint (star (θ a b) * ((ι a y).val * θ a (T^[minimalPeriod τ a] b)))) :
    ∃ (y : ∀ a : α, Y a) (c : α → B), ∀ b : B, (∀ a : α, θ a b = θ a (c a)) → ∀ a : α,
      IsUnit ((ι a (y a)).val * θ a (T b)) ∧
        IsSelfAdjoint (star (θ a b) * ((ι a (y a)).val * θ a (T b))) := by
  -- With `a = τ^[j a] (r a)`, take `c a = T^[j a] (b₀ (r a))`, and the given factor at the
  -- representatives of the orbits, `1` elsewhere.
  choose y b₀ b₀_unit b₀_adj using h_period
  obtain ⟨r, j, r_τ, j_lt, hr, j_succ⟩ := exists_orbit_representatives τ
  refine ⟨fun a ↦ if j a = 0 then y a else 1, fun a ↦ T^[j a] (b₀ (r a)), fun b hb a ↦ ?_⟩
  obtain ⟨a, rfl⟩ := τ.surjective a
  have T_unit (i : ℕ) : IsUnit (θ (τ^[i] (r a)) (T^[i] (b₀ (r a)))) := by
    induction i with
    | zero => exact b₀_unit _
    | succ i ih =>
      rw [iterate_succ_apply', iterate_succ_apply', hT]
      exact (hu _).mul (ih.map _)
  have τ_eq : τ a = τ^[j a + 1] (r a) := by rw [iterate_succ_apply', ← hr]
  have T_eq : θ (τ a) (T b) = θ (τ a) (T^[j a + 1] (b₀ (r a))) := by
    rw [hT, hb, ← hT, iterate_succ_apply']
  have T_succ_unit : IsUnit (θ (τ a) (T^[j a + 1] (b₀ (r a)))) := by
    rw [τ_eq]
    exact T_unit _
  beta_reduce at hb ⊢
  rw [T_eq, hb, r_τ]
  refine ⟨(Units.isUnit _).mul T_succ_unit, ?_⟩
  obtain h_eq | h_lt := Nat.eq_or_lt_of_le (j_lt a)
  · -- `τ a` is the representative
    have hj : j (τ a) = 0 := by rw [j_succ, Nat.add_one, h_eq, Nat.mod_self]
    have h_back : τ a = r a := by rw [τ_eq, Nat.add_one, h_eq, iterate_minimalPeriod]
    rw [ite_eq_left hj, hj, Nat.add_one, h_eq, h_back]
    exact b₀_adj (r a)
  · -- elsewhere the element has the form `star t * t`
    have hj : j (τ a) = j a + 1 := by rw [j_succ, Nat.mod_eq_of_lt h_lt]
    rw [hj, ite_eq_right (Nat.succ_ne_zero _), map_one, Units.val_one, one_mul]
    exact .star_mul_self _

/-- An automorphism of `E'[X] / (q)` that extends `σ` and fixes the root has the prime order
of `σ`. -/
lemma Selmer.orderOf_eq_of_semiconj {E E' : Type} [Field E] [Field E'] [Algebra E E'] {p : ℕ}
    (hp : p.Prime) {σ : Gal(E'/E)} (hσ_pow : σ ^ p = 1) (hσ : σ ≠ 1) {q : E'[X]}
    [Fact (Irreducible q)] {g : AdjoinRoot q ≃ₐ[E] AdjoinRoot q} (hg : Semiconj (of q) σ g)
    (hg_root : g (root q) = root q) : orderOf g = p := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have g_pow : g ^ p = 1 := by
    apply coe_toAlgHom_injective
    ext
    · simp [← coe_pow σ, ← hg.iterate_right p _, hσ_pow]
    · simp [iterate_fixed hg_root]
  have g_ne : g ≠ 1 := by
    intro h_one
    apply hσ
    ext x
    have h_of : of q (σ x) = of q x := by simpa [h_one] using hg x
    exact coe_injective' h_of
  exact orderOf_eq_prime g_pow g_ne

/-- If `γ * N(γ)ᴴ = N(γ)` and `v(γ)` inverts `γ`, the same relation holds for the polynomial `N`
up to nilpotents modulo the characteristic polynomial of `γ`. -/
lemma Selmer.IsRootQuotient.charpoly_dvd_pow {R n : Type} [CommRing R] [StarRing R] [Fintype n]
    [DecidableEq n] {γ : U (1 : Matrix n n R)} {v N : R[X]}
    (hv : aeval (γ : Matrix n n R) v * (γ : Matrix n n R) = 1)
    (hN : IsRootQuotient γ N (γ : Matrix n n R)) :
    (γ : Matrix n n R).charpoly ∣ (X * (N.map conj).comp v - N) ^ Fintype.card n := by
  let D : R[X] := X * (N.map conj).comp v - N
  have h_vanish : aeval (γ : Matrix n n R) D = 0 := by
    rw [map_sub, map_mul, aeval_X, ← U.conjTranspose_aeval hv, hN, sub_self]
  -- `charpoly γ` divides `(charpoly D(γ)).comp D`, and `charpoly 0 = X ^ Fintype.card n`
  have h_dvd : (γ : Matrix n n R).charpoly ∣ (aeval (γ : Matrix n n R) D).charpoly.comp D :=
    charpoly_dvd_charpoly_aeval_comp D
  rwa [h_vanish, charpoly_zero, X_pow_comp] at h_dvd

/-- Let the maps `θ i` detect equality of values at `γ`, and let `β` represent both the adjoint at
`γ` and `star` under each `θ i`. If `x` has an inverse `x'` and `star c * x` is self-adjoint
under every `θ i`, then `x(γ)` is invertible, and every `a` with `a * x(γ)ᴴ = x(γ)` also has
`a * c(γ)ᴴ = c(γ)`. -/
lemma Selmer.isUnit_and_isRootQuotient_of_isSelfAdjoint {R n ι : Type} [CommRing R] [StarRing R]
    [Fintype n] [DecidableEq n] {A : ι → Type} [∀ i : ι, CommRing (A i)]
    [∀ i : ι, StarRing (A i)] [∀ i : ι, Algebra R (A i)] {γ : U (1 : Matrix n n R)}
    (θ : ∀ i : ι, R[X] →ₐ[R] A i)
    (h_glue : ∀ {f f' : R[X]}, (∀ i : ι, θ i f = θ i f') →
      aeval (γ : Matrix n n R) f = aeval (γ : Matrix n n R) f')
    {β : R[X] → R[X]}
    (hβ_adjoint : ∀ f : R[X], (aeval (γ : Matrix n n R) f)ᴴ = aeval (γ : Matrix n n R) (β f))
    (hβ_star : ∀ (i : ι) (f : R[X]), θ i (β f) = star (θ i f)) {x x' c : R[X]}
    (h_inv : ∀ i : ι, θ i x * θ i x' = 1)
    (h_adj : ∀ i : ι, IsSelfAdjoint (star (θ i c) * θ i x)) :
    IsUnit (aeval (γ : Matrix n n R) x) ∧
      ∀ a : Matrix n n R, IsRootQuotient γ x a → IsRootQuotient γ c a := by
  have h_inv_glued : aeval (γ : Matrix n n R) (x * x') = aeval (γ : Matrix n n R) (1 : R[X]) := by
    refine h_glue fun i ↦ ?_
    rw [map_mul, h_inv, map_one]
  have h_inv_γ : aeval (γ : Matrix n n R) x * aeval (γ : Matrix n n R) x' = 1 := by
    rwa [map_mul, map_one] at h_inv_glued
  refine ⟨.of_mul_eq_one _ h_inv_γ, fun a ha ↦ ?_⟩
  have β_eq : aeval (γ : Matrix n n R) (β c) = aeval (γ : Matrix n n R) (β x * (c * x')) := by
    refine h_glue fun i ↦ ?_
    have h_swap : star (θ i x) * θ i c = star (θ i c) * θ i x := by
      rw [← (h_adj i).star_eq, star_mul, star_star]
    rw [map_mul, map_mul, hβ_star, hβ_star, ← mul_assoc, h_swap, mul_assoc, h_inv, mul_one]
  calc
    a * (aeval (γ : Matrix n n R) c)ᴴ =
        a * (aeval (γ : Matrix n n R) x)ᴴ * aeval (γ : Matrix n n R) (c * x') := by
      rw [hβ_adjoint, hβ_adjoint, β_eq, map_mul, mul_assoc]
    _ = aeval (γ : Matrix n n R) (c * (x * x')) := by rw [ha, ← map_mul, mul_left_comm]
    _ = aeval (γ : Matrix n n R) c := by
      refine h_glue fun i ↦ ?_
      rw [map_mul, map_mul, h_inv, mul_one]

/-- The complex roots of a factor `q` of the characteristic polynomial `P` of a unitary matrix over
a CM field have absolute value `1`. -/
lemma MatrixAlgebra.U.mul_star_eq_one_of_mem_roots_of_dvd {K n : Type} [Field K] [NumberField K]
    [IsCMField K] [Fintype n] [DecidableEq n] (γ : U (1 : Matrix n n K)) (φ : K →+* ℂ)
    {P q : K[X]} (hP : (γ : Matrix n n K).charpoly = P) (hq : q ∣ P) {x : ℂ}
    (hx : x ∈ (q.map φ).roots) :
    x * star x = 1 := by
  have h_root : ((γ : Matrix n n K).charpoly.map φ).IsRoot x := by
    rw [hP]
    exact (isRoot_of_mem_roots hx).dvd (map_dvd φ hq)
  exact U.mul_star_eq_one_of_isRoot_charpoly γ φ h_root

open scoped Classical in
/-- An automorphism `σ` of `E'` over `E` that fixes the nonzero polynomial `P` maps each prime
factor of `P` to a prime factor of `P`. -/
lemma Selmer.smul_mem_primeFactors_of_smul_eq {E E' : Type} [Field E] [Field E'] [Algebra E E']
    {σ : Gal(E'/E)} {P q : E'[X]} (hP_ne : P ≠ 0) (hP_fix : σ • P = P) (hq : q ∈ primeFactors P) :
    σ • q ∈ primeFactors P := by
  have mem_fac {f : E'[X]} : f ∈ primeFactors P ↔ Irreducible f ∧ f.Monic ∧ f ∣ P :=
    mem_primeFactors.trans (Polynomial.mem_normalizedFactors_iff hP_ne)
  obtain ⟨h_irred, h_monic, h_dvd⟩ := mem_fac.mp hq
  refine mem_fac.mpr ⟨h_irred.map (toMulEquiv _ σ), ?_, ?_⟩
  · simpa [smul_eq_map] using h_monic
  · exact (_root_.map_dvd (toMulEquiv _ σ) h_dvd).trans hP_fix.dvd

/-- Let `z` be a norm root for `P` over `R` with `u = 1` (`Selmer.IsNormRoot`), let `γ` be a unitary
matrix with characteristic polynomial `P`, and let `v' * P + v * X = 1`. Then `P` divides a power
of `X * N̄(v) - N`, where `N` is the twisted norm of `z` under `σ` and `N̄` has conjugated
coefficients. -/
lemma Selmer.IsNormRoot.dvd_pow_of_charpoly_eq {R n : Type} [CommRing R] [StarRing R] [Fintype n]
    [DecidableEq n] {σ : R →+* R} {p : ℕ} {D : Subgroup Rˣ} {P z : R[X]}
    (hz : IsNormRoot n σ p 1 D P z) {γ : U (1 : Matrix n n R)}
    (hγ : (γ : Matrix n n R).charpoly = P)
    {v v' : R[X]} (hv : v' * P + v * X = 1) :
    P ∣ (X * ((twistedNorm (.map σ) p z).map conj).comp v - twistedNorm (.map σ) p z) ^
      Fintype.card n := by
  obtain ⟨-, hz_roots⟩ := hz
  obtain ⟨-, h_quot⟩ := hz_roots γ hγ
  have cayley : aeval (γ : Matrix n n R) P = 0 := by rw [← hγ, aeval_self_charpoly]
  have v_inv : aeval (γ : Matrix n n R) v * (γ : Matrix n n R) = 1 := by
    have h_bezout : aeval (γ : Matrix n n R) (v' * P + v * X) = 1 := by rw [hv, map_one]
    simpa [cayley] using h_bezout
  have h_quot_γ : IsRootQuotient γ (twistedNorm (.map σ) p z) (γ : Matrix n n R) := by
    simpa using h_quot
  rw [← hγ]
  exact IsRootQuotient.charpoly_dvd_pow v_inv h_quot_γ

/-- Let `A` be a finite free algebra over `R` and `D` a subgroup of `Rˣ`. If `det z(M)` lies in `D`
for every square matrix `M` over `R` with `P(M) = 0`, then the norm of `z(a)` from `A` to `R` lies
in `D` for every `a` in `A` with `P(a) = 0`. -/
theorem exists_mem_coe_eq_norm_aeval_of_forall_det_aeval_mem {R A : Type*} [CommRing R]
    [Nontrivial R] [CommRing A] [Algebra R A] [Module.Free R A] [Module.Finite R A] {P z : R[X]}
    {D : Subgroup Rˣ}
    (hz : ∀ (m : ℕ) (M : Matrix (Fin m) (Fin m) R), aeval M P = 0 →
      (aeval M z).det ∈ D.toSubmonoid.map (Units.coeHom R))
    {a : A} (ha : aeval a P = 0) : ∃ d ∈ D, (d : R) = Algebra.norm R (aeval a z) := by
  -- apply the hypothesis to the matrix of multiplication by `a` in a basis of `A`
  let b : Module.Basis (Fin (Module.finrank R A)) R A := Module.finBasis R A
  have h_P : aeval (leftMulMatrix b a) P = 0 := by rw [aeval_algHom_apply, ha, map_zero]
  obtain ⟨d, hd, hd_det⟩ := hz _ (leftMulMatrix b a) h_P
  refine ⟨d, hd, ?_⟩
  rw [Algebra.norm_eq_matrix_det b, ← aeval_algHom_apply]
  exact hd_det

/-- The `i`-th power of `Polynomial.mapRingHom f` maps the coefficients by `f ^ i`. -/
theorem Polynomial.mapRingHom_pow_apply {R : Type*} [Semiring R] (f : R →+* R) (i : ℕ)
    (p : R[X]) : (mapRingHom f ^ i) p = p.map (f ^ i) := by
  induction i with
  | zero => simp [RingHom.one_def]
  | succ i ih =>
    rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ih, coe_mapRingHom, Polynomial.map_map,
      pow_succ', RingHom.mul_def]

end GlobalRoot
