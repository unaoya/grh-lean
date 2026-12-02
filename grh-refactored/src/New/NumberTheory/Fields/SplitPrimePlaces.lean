module

public import Lib.General.LinearAlgebra.HermiteAlgorithm
public import New.NumberTheory.Fields.PrimeDecomposition

/-!
# Finite places over completely split primes

A prime `p ≡ 1` modulo `q₁ d` splits completely in `E`. If `a * star a = p * c`
and `c` is prime to `p`, exactly one prime in each conjugate pair over `p` contains
`a`. A specified base place makes the resulting correspondence with the
infinite places explicit.
-/

@[expose] public section

noncomputable section

namespace New.Parameters

/-!
## Places above a prime congruent to `1` modulo `q₁ d`

Such a prime `p` has trivial Frobenius element.
-/

section SplitPrimes

open NumberField IsDedekindDomain HeightOneSpectrum Ideal

variable {P : Parameters} {s p : ℕ} [hp : Fact p.Prime]

/-- Let `p ≡ 1` modulo `q₁ d` be prime and `w` a place of `E` above `p`. An infinite place `v`, read
as an element of `Gal(E/K)`, fixes `w` if and only if it is the identity. -/
lemma smul_eq_self_iff_eq_one {v : P.Φ s} {w : FinPlace (P.E s)}
    (hp_mod : p ≡ 1 [MOD P.q₁ s * P.d]) (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) :
    v • w = w ↔ v = 1 := by
  rw [smul_eq_self_iff_exists_frobElem_pow hp_mem (not_dvd_q₁_mul_d_of_modEq_one hp_mod),
    frobElem_eq_one hp_mod]
  simp

/-- If `p ≡ 1` modulo `q₁ d` is prime, every finite place `w` of `E` above `p` has absolute norm
`w.q = p`. -/
lemma q_eq_of_modEq_one {w : FinPlace (P.E s)} (hp_mod : p ≡ 1 [MOD P.q₁ s * P.d])
    (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) : w.q = p := by
  rw [q_eq_pow_orderOf_frobElem hp_mem (not_dvd_q₁_mul_d_of_modEq_one hp_mod),
    frobElem_eq_one hp_mod, orderOf_one,
    pow_one]

/-- Let `E = P.E s`, the field generated over `K` by a primitive `P.q₁ s`-th root of unity. Let `w`
be a finite place of `E` above a prime `p ≡ 1` modulo `P.q₁ s * P.d`. Let `a` in `𝓞 E` satisfy
`a * star a = p * c`, with `c` a natural number prime to `p`. Then `w` contains exactly one of `a`
and `star a`. -/
lemma star_mem_iff_notMem {w : FinPlace (P.E s)} (hp_mod : p ≡ 1 [MOD P.q₁ s * P.d])
    (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) {a : 𝓞 (P.E s)} {c : ℕ}
    (h_norm : a * star a = p * c) (h_coprime : p.Coprime c) :
    star a ∈ w.asIdeal ↔ a ∉ w.asIdeal := by
  have norm_mem : a * star a ∈ w.asIdeal := by simpa [h_norm] using mul_mem_right _ _ hp_mem
  refine ⟨fun h_star h_mem ↦ ?_, (w.isPrime.mem_or_mem norm_mem).resolve_left⟩
  -- if both `a` and `star a` lie in `w`, then `p * c` and hence `p` lie in `w ^ 2`
  have h_sq : (p * c : 𝓞 (P.E s)) ∈ w.asIdeal ^ 2 := by
    simpa [← h_norm, sq] using mul_mem_mul h_mem h_star
  rcases w.isPrime.mem_pow_mul _ h_sq with hp_sq | hc_mem
  · exact natCast_notMem_sq hp_mem (not_dvd_q₁_mul_d_of_modEq_one hp_mod) hp_sq
  · exact w.isPrime.notMem_of_isCoprime_of_mem h_coprime.cast hp_mem hc_mem

/-- Let `E = P.E s`, the field generated over `K = ℚ(√-d)` by a primitive `P.q₁ s`-th root of unity.
Let `p ≡ 1` modulo `P.q₁ s * P.d` be prime. Let `a` in `𝓞 E` satisfy `a * star a = p * c`, with `c`
a natural number prime to `p`. A finite place `w` of `E` above `p` that divides `a` divides it
exactly once: `w.intValuation a = exp (-1)`. -/
lemma intValuation_eq_of_mul_star {w : FinPlace (P.E s)} (hp_mod : p ≡ 1 [MOD P.q₁ s * P.d])
    (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) {a : 𝓞 (P.E s)} {c : ℕ}
    (h_norm : a * star a = p * c) (h_coprime : p.Coprime c) (ha_mem : a ∈ w.asIdeal) :
    w.intValuation a = WithZero.exp (-1) := by
  -- in `a * star a = p * c`, both `star a` and `c` are units at `w`
  have val_star : w.intValuation (star a) = 1 := by
    rwa [intValuation_eq_one_iff, star_mem_iff_notMem hp_mod hp_mem h_norm h_coprime, not_not]
  have val_c : w.intValuation c = 1 :=
    intValuation_eq_one_iff.2 (w.isPrime.notMem_of_isCoprime_of_mem h_coprime.cast hp_mem)
  calc w.intValuation a = w.intValuation (a * star a) := by simp [val_star]
    _ = w.intValuation p := by simp [h_norm, val_c]
    _ = WithZero.exp (-1) := intValuation_natCast_eq_exp_neg_one hp_mem
      (not_dvd_q₁_mul_d_of_modEq_one hp_mod)

/-- Let `E = P.E s`, the field generated over `K` by a primitive `P.q₁ s`-th root of unity. Let `w`
be a finite place of `E` above a prime `p ≡ 1` modulo `P.q₁ s * P.d`. Let `u` and `v` be infinite
places in `P.Φ s`, read as elements of `Gal(E/K)`. If `v • w` is `u • w` or its conjugate
`star (u • w)`, then `u = v`. -/
lemma eq_of_smul_eq_or_smul_eq_star {u v : P.Φ s} {w : FinPlace (P.E s)}
    (hp_mod : p ≡ 1 [MOD P.q₁ s * P.d]) (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    (huv : v • w = u • w ∨ v • w = star (u • w)) : u = v := by
  -- `u⁻¹ * v` sends `u • w` to `v • w`; it cannot conjugate `u • w`, and fixes it only if trivial
  have hp_mem_smul : (p : 𝓞 (P.E s)) ∈ (u • w).asIdeal :=
    mem_asIdeal_smul_iff.2 (by simpa using hp_mem)
  have inv_mul_smul_smul : (u⁻¹ * v) • u • w = v • w := by
    simp [HeightOneSpectrum.ext_iff, Ideal.ext_iff, galOfPlaceInt, smul_smul]
  rw [← inv_mul_smul_smul, smul_eq_self_iff_eq_one hp_mod hp_mem_smul, inv_mul_eq_one] at huv
  exact huv.resolve_right (smul_ne_star hp_mod hp_mem_smul)

open scoped Classical in
/-- The place `v • w` if it contains `a`, and its conjugate otherwise. -/
noncomputable def conjugatePlaceContaining (a : 𝓞 (P.E s)) (w : FinPlace (P.E s))
    (v : P.Φ s) : FinPlace (P.E s) :=
  if a ∈ (v • w).asIdeal then v • w else star (v • w)

open scoped Classical in
/-- The selected place is `v • w` on membership of `a`, and its conjugate otherwise. -/
lemma conjugatePlaceContaining_eq (a : 𝓞 (P.E s)) (w : FinPlace (P.E s)) (v : P.Φ s) :
    conjugatePlaceContaining a w v = if a ∈ (v • w).asIdeal then v • w else star (v • w) := rfl

/-- Starting at a finite place `w` above `p`, each infinite place `v` gives the one of
`v • w` and its conjugate containing `a`. For a split prime and `a * star a = p * c` with
`p` prime to `c`, this gives a bijection with the places above `p` containing `a`. -/
noncomputable def infinitePlaceEquivFinPlaceOfBase (hp_mod : p ≡ 1 [MOD P.q₁ s * P.d])
    {a : 𝓞 (P.E s)} {c : ℕ} (h_norm : a * star a = p * c) (h_coprime : p.Coprime c)
    (w : FinPlace (P.E s)) (hw : (p : 𝓞 (P.E s)) ∈ w.asIdeal) :
    P.Φ s ≃ {u : FinPlace (P.E s) // a ∈ u.asIdeal ∧ (p : 𝓞 (P.E s)) ∈ u.asIdeal} := by
  classical
  have p_mem (v : P.Φ s) : (p : 𝓞 (P.E s)) ∈ (v • w).asIdeal :=
    mem_asIdeal_smul_iff.2 (by simpa using hw)
  have star_iff (v : P.Φ s) : a ∈ (star (v • w)).asIdeal ↔ a ∉ (v • w).asIdeal := by
    rw [mem_star_place, star_mem_iff_notMem hp_mod (p_mem v) h_norm h_coprime]
  have place_cases (v : P.Φ s) :
      conjugatePlaceContaining a w v = v • w ∨ conjugatePlaceContaining a w v = star (v • w) := by
    rw [conjugatePlaceContaining_eq]
    exact ite_eq_or_eq _ _ _
  have place_mem (v : P.Φ s) : a ∈ (conjugatePlaceContaining a w v).asIdeal ∧
      (p : 𝓞 (P.E s)) ∈ (conjugatePlaceContaining a w v).asIdeal := by
    by_cases ha_mem : a ∈ (v • w).asIdeal
    · rw [conjugatePlaceContaining_eq, ite_eq_left ha_mem]
      exact ⟨ha_mem, p_mem v⟩
    · rw [conjugatePlaceContaining_eq, ite_eq_right ha_mem, star_iff, mem_star_place,
        star_natCast]
      exact ⟨ha_mem, p_mem v⟩
  refine .ofBijective (fun v ↦ ⟨conjugatePlaceContaining a w v, place_mem v⟩)
    ⟨fun u v huv ↦ ?_, fun w' ↦ ?_⟩
  · -- The same selected place puts `u • w` and `v • w` in one conjugate pair.
    have place_eq : conjugatePlaceContaining a w u = conjugatePlaceContaining a w v :=
      congrArg Subtype.val huv
    have h_or : v • w = u • w ∨ v • w = star (u • w) := by
      rcases place_cases u with hu | hu
      · rcases place_cases v with hv | hv
        · exact .inl (by rw [← hu, place_eq, hv])
        · exact .inr (by rw [← hu, place_eq, hv, star_star])
      · rcases place_cases v with hv | hv
        · exact .inr (by rw [← hu, place_eq, hv])
        · exact .inl (star_injective (by rw [← hu, place_eq, hv]))
    exact eq_of_smul_eq_or_smul_eq_star hp_mod hw h_or
  · -- `w'` is `v • w` or its conjugate for some `v`, and `a` lies in just one of the two
    obtain ⟨w', ha_mem, hp_mem⟩ := w'
    let := Fintype.ofFinite Gal(P.E s/ℚ)
    obtain ⟨order, -, h_order⟩ := ValuationPairOps.exists_fullOrder Gal(P.E s/ℚ)
    let v := primeOrbitPlace order w w'
    rcases primeOrbitPlace_spec order h_order hw hp_mem with h_v | h_v
    · have h_mem : a ∈ (v • w).asIdeal := by rwa [h_v]
      exact ⟨v, Subtype.ext ((conjugatePlaceContaining_eq a w v).trans
        ((ite_eq_left h_mem).trans h_v))⟩
    · have h_mem : a ∈ (star (v • w)).asIdeal := by rwa [h_v]
      exact ⟨v, Subtype.ext ((conjugatePlaceContaining_eq a w v).trans
        ((ite_eq_right ((star_iff v).1 h_mem)).trans h_v))⟩

/-- The forward map sends `v` to the member of the conjugate pair containing `a`. -/
lemma infinitePlaceEquivFinPlaceOfBase_apply_val (hp_mod : p ≡ 1 [MOD P.q₁ s * P.d])
    {a : 𝓞 (P.E s)} {c : ℕ} (h_norm : a * star a = p * c) (h_coprime : p.Coprime c)
    (w : FinPlace (P.E s)) (hw : (p : 𝓞 (P.E s)) ∈ w.asIdeal) (v : P.Φ s) :
    (infinitePlaceEquivFinPlaceOfBase hp_mod h_norm h_coprime w hw v).val =
      conjugatePlaceContaining a w v := rfl

/-- Let `E = P.E s`, and let `p ≡ 1` modulo `P.q₁ s * P.d` be prime. Let `a` in `𝓞 E` satisfy
`a * star a = p * c`, where `star` is complex conjugation and `c` is a natural number prime to `p`.
Then the infinite places of `E` (the type `P.Φ s`) are in bijection with the finite places above `p`
that contain `a`. -/
lemma nonempty_infinitePlace_equiv_finPlace (hp_mod : p ≡ 1 [MOD P.q₁ s * P.d]) {a : 𝓞 (P.E s)}
    {c : ℕ} (h_norm : a * star a = p * c) (h_coprime : p.Coprime c) :
    Nonempty
      (P.Φ s ≃ {w : FinPlace (P.E s) // a ∈ w.asIdeal ∧ (p : 𝓞 (P.E s)) ∈ w.asIdeal}) := by
  obtain ⟨w, hw⟩ := FinPlace.exists_natCast_mem (P.E s) p
  exact ⟨infinitePlaceEquivFinPlaceOfBase hp_mod h_norm h_coprime w hw⟩

end SplitPrimes

end New.Parameters

end
