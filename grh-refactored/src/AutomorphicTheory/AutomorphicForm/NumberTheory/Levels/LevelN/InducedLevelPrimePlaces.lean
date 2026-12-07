module

public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.LevelPrimePlaces
public import NumberTheory.CyclotomicTower.NumberTheory.Places.InducedPlaces
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.LevelGenerator
public import NumberTheory.ClassField.NumberTheory.Twists.TameTwists
public import NumberTheory.CyclotomicTower.NumberTheory.Field.WeilData

/-!
# Places above the level prime

The places conjugate to those induced by the p-adic embedding form a split
level. At each induced place, the quadratic integer generator reduces to the
same integer representative.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section


noncomputable section

namespace CyclotomicTower.Parameters

section AwayFromLevel

open NumberField

/-- A place above a different prime cannot contain the split prime `N`, and its conjugate
cannot divide an integer of norm `N`. -/
lemma natCast_notMem_and_star_notMem_placesDividingLevelGenerator_of_ne
    {P : Parameters} {s N p : ℕ} [Fact N.Prime] [Fact p.Prime] {a : 𝓞 (P.E s)}
    (h_mod : N ≡ 1 [MOD P.q₁ s * P.d]) (h_norm : a * star a = N)
    (hp : p ≠ N) {w : FinPlace (P.E s)} (hw : (p : 𝓞 (P.E s)) ∈ w.asIdeal) :
    (N : 𝓞 (P.E s)) ∉ w.asIdeal ∧
      star w ∉ placesDividingLevelGenerator a
        (left_ne_zero_of_mul (h_norm.trans_ne (Nat.cast_ne_zero.mpr (Fact.out : N.Prime).ne_zero))) := by
  suffices hN : (N : 𝓞 (P.E s)) ∉ w.asIdeal from
    ⟨hN, fun h ↦ hN (by simpa using
      (isSplitLevel_placesDividingLevelGenerator h_mod h_norm).natCast_level_mem _ h)⟩
  simp [w.natCast_mem_iff_dvd hw, Nat.prime_dvd_prime_iff_eq, Fact.out, hp]

end AwayFromLevel

section ReductionAtInducedPlaces

open NumberField Parameters Ideal Quotient QuadField

variable (P : Parameters) (s N : ℕ) [Fact N.Prime] [PadicPlace N]

open scoped Classical in
/-- Least nonnegative representative of beta at the induced prime. -/
noncomputable def inducedBetaRepresentative : ℕ :=
  let q : 𝓞 P.K →+* 𝓞 (P.E s) ⧸ (inducedPlace (p := N) (1 : P.Φ s)).asIdeal := algebraMap _ _
  ∑ i ∈ Finset.range N, if (i : 𝓞 (P.E s) ⧸ (inducedPlace (p := N) (1 : P.Φ s)).asIdeal) = q (betaK P.d) then i else 0

/-- Difference from the integer representative. -/
noncomputable def inducedBetaDifference : 𝓞 P.K := betaK P.d - P.inducedBetaRepresentative s N

/-- Let `K = ℚ(√(-d))` with `d = P.d`, let `E ⊇ K` be the CM field and `N` the level prime of the
cyclotomic tower at stage `s`, and let `ιₚ : ℂ →+* ℂ_[N]` be the chosen embedding. There is an
integer `δ` of `K` with `1 ≤ ‖ιₚ (δ̄ d)‖` that lies in every prime `inducedPlace σ` of `E`, the
prime above `N` induced by `ιₚ` and the infinite place `σ : P.Φ s` of `E`. -/
lemma inducedBetaDifference_spec (h_mod : N ≡ 1 [MOD P.q₁ s * P.d]) :
    let δ := P.inducedBetaDifference s N
    1 ≤ ‖ιₚ (star ↑δ * P.d)‖ ∧
    ∀ σ : P.Φ s, algebraMap (𝓞 P.K) (𝓞 (P.E s)) δ ∈ (inducedPlace (p := N) σ).asIdeal := by
  -- Let `q` be the reduction of the integers of `K` at the prime induced by `ιₚ`.
  -- It maps into the residue field of `E` at that prime.
  let q : 𝓞 P.K →+* 𝓞 (P.E s) ⧸ (inducedPlace (p := N) (1 : P.Φ s)).asIdeal := algebraMap _ _
  have h_ker (x : 𝓞 P.K) : q x = 0 ↔ ‖ιₚ x‖ < 1 := by
    -- `q x` is by definition the class of `algebraMap x`, hence `erw`.
    erw [eq_zero_iff_mem, mem_placeOfEmb, ιₚ.comp_apply, phi_algebraMap]
  -- The residue field has prime order `N`, so the generator `betaK P.d` reduces to some `c : ℕ`.
  have h_card : Nat.card (𝓞 (P.E s) ⧸ (inducedPlace (p := N) (1 : P.Φ s)).asIdeal) = N :=
    q_eq_of_modEq_one h_mod (p_mem_inducedPlace ..)
  let R := 𝓞 (P.E s) ⧸ (inducedPlace (p := N) (1 : P.Φ s)).asIdeal
  let c := P.inducedBetaRepresentative s N
  have hc : (c : R) = q (betaK P.d) := by
    classical
    let _ : Fintype R := Fintype.ofFinite _
    let e := ZMod.ringEquivOfPrime R (Fact.out : Nat.Prime N)
      (Fintype.card_eq_nat_card.trans h_card)
    let r := e.symm (q (betaK P.d))
    have hr : (r.val : R) = q (betaK P.d) := by
      rw [← map_natCast e, ZMod.natCast_zmod_val, RingEquiv.apply_symm_apply]
    have h_unique (i : ℕ) (hi : i < N) (h : (i : R) = q (betaK P.d)) : i = r.val := by
      have he : e (i : ZMod N) = e r := by simpa [r] using h
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hi] using congrArg ZMod.val (e.injective he)
    unfold c inducedBetaRepresentative
    rw [Finset.sum_eq_single r.val]
    · change ((if (r.val : R) = q (betaK P.d) then r.val else 0 : ℕ) : R) = q (betaK P.d)
      rwa [ite_eq_left hr]
    · intro i hi hne
      exact ite_eq_right fun h ↦ hne (h_unique i (Finset.mem_range.1 hi) h)
    · exact fun h ↦ (h (Finset.mem_range.2 r.val_lt)).elim
  let δ := P.inducedBetaDifference s N
  refine ⟨?_, fun σ ↦ ?_⟩
  · -- The conjugate `1 - betaK P.d - c` reduces to `1 - 2 q (betaK P.d)`, whose square is `-d`. As
    -- `N` does not divide `d`, neither this nor the image of `d` is zero.
    have h_ne : q (star δ * P.d) ≠ 0 := by
      suffices 1 - q (betaK P.d) - c ≠ 0 ∧ q P.d ≠ 0 by simpa [δ, inducedBetaDifference, c] using this
      have hd : (P.d : R) ≠ 0 := fun hz ↦
        not_dvd_q₁_mul_d_of_modEq_one h_mod (dvd_mul_of_dvd_right
          (((FinPlace.charP_quotient _ (p_mem_inducedPlace (1 : P.Φ s))).cast_eq_zero_iff _).1 hz) _)
      rw [hc]
      refine ⟨fun h ↦ ?_, by simpa using hd⟩
      have hz : q (sqrtNegDInt P.d) = 0 := by
        change q (2 * betaK P.d - 1) = 0
        simp only [map_sub, map_mul, map_ofNat, map_one]
        linear_combination -h
      exact hd (neg_eq_zero.mp (by simpa [hz] using (map_sqrtNegDInt_sq q).symm))
    simpa using (h_ker _).2.mt h_ne
  · -- On `K` all the induced primes give the kernel of `q`.
    erw [mem_placeOfEmb, ιₚ.comp_apply, phi_algebraMap, ← h_ker]
    simp [inducedBetaDifference, ← hc, c]

end ReductionAtInducedPlaces

end CyclotomicTower.Parameters

end
