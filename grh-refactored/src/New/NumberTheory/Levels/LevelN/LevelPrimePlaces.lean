module

public import NumberTheory.CyclotomicTower.NumberTheory.Places.InducedPlaces
public import AutomorphicTheory.AutomorphicForm.NumberTheory.Levels.LevelN.Residues
public import NumberTheory.CyclotomicTower.NumberTheory.Field.WeilData

/-!
# Places above the level prime

The places conjugate to those induced by the p-adic embedding form a split
level. At each induced place, the quadratic integer generator reduces to the
same integer representative.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.Data

section LevelPlaces

open Finset IsSplitLevel

variable {P : Parameters} (D : Data P) [PadicPlace D.N]

open scoped Classical in
/-- The set `Σ_N` of the conjugates of the places above `N` that `ιₚ` induces. -/
def nonInducedPlaces : Finset (FinPlace D.E) :=
  univ.image fun τ : D.Φ ↦ star (inducedPlace τ)

lemma star_inducedPlace_mem_nonInducedPlaces (τ : D.Φ) :
    star (inducedPlace τ) ∈ D.nonInducedPlaces := by
  classical exact mem_image_of_mem _ (mem_univ τ)

/-- The places of `Σ_N = D.nonInducedPlaces` lie above `N`. -/
lemma natCast_mem_of_mem_nonInducedPlaces {w : FinPlace D.E} (hw : w ∈ D.nonInducedPlaces) :
    ↑D.N ∈ w.asIdeal := by
  grind [p_mem_inducedPlace, mem_star_place, star_natCast, nonInducedPlaces]

/-- The set `Σ_N = D.nonInducedPlaces` is a split level for `N`: it contains exactly one place of
each pair `w, w̄` above `N`, and these places are unramified of degree one. -/
instance isSplitLevel_nonInducedPlaces : IsSplitLevel D.nonInducedPlaces D.N where
  star_notMem := by
    -- The induced places form one orbit of `Φ`, which contains no conjugate pair as `N` splits.
    have h_ne (τ σ : D.Φ) : (σ / τ) • inducedPlace τ ≠ star (inducedPlace τ) :=
      P.smul_ne_star D.N_modEq_one (p_mem_inducedPlace τ)
    simpa [nonInducedPlaces, ← inducedPlace_mul] using h_ne
  q_eq w hw := P.q_eq_of_modEq_one D.N_modEq_one (D.natCast_mem_of_mem_nonInducedPlaces hw)
  v_natCast w hw := D.v_N_eq_exp_neg_one (D.natCast_mem_of_mem_nonInducedPlaces hw)
  natCast_mem_iff w := by
    refine ⟨fun hw ↦ ?_, ?_⟩
    · -- Every place above `N` is an induced place or the conjugate of one.
      classical
      let := Fintype.ofFinite Gal(D.E/ℚ)
      obtain ⟨order, -, h_order⟩ := ValuationPairOps.exists_fullOrder Gal(D.E/ℚ)
      let τ := Parameters.primeOrbitPlace order (inducedPlace (1 : D.Φ)) w
      have hτ : τ • inducedPlace (1 : D.Φ) = w ∨ star (τ • inducedPlace (1 : D.Φ)) = w :=
        Parameters.primeOrbitPlace_spec order h_order (p_mem_inducedPlace (1 : D.Φ)) hw
      rw [← inducedPlace_mul, one_mul] at hτ
      rcases hτ with hτ | hτ <;> rw [← hτ] <;> simp [D.star_inducedPlace_mem_nonInducedPlaces τ]
    · rintro (hw | hw) <;> simpa using D.natCast_mem_of_mem_nonInducedPlaces hw

end LevelPlaces

section AwayFromLevel

variable {P : Parameters} (D : Data P) {p : ℕ} [Fact p.Prime]

/-- A place of E above a prime p ≠ N does not lie above N, and its conjugate does not divide π. -/
lemma natCast_notMem_and_star_notMem_piNPlaces_of_ne (hp : p ≠ D.N) {w : FinPlace D.E}
    (hw : ↑p ∈ w.asIdeal) :
    ↑D.N ∉ w.asIdeal ∧ star w ∉ D.piNPlaces := by
  -- A place of `piNPlaces` contains `N`, and `N` is fixed by conjugation.
  suffices hN : ↑D.N ∉ w.asIdeal from
    ⟨hN, fun h ↦ hN (by simpa using (isSplitLevel_placesDividingLevelGenerator (P := P) (s := D.towerExp) D.N_modEq_one D.piN_mul_star).natCast_level_mem _ h)⟩
  simp [w.natCast_mem_iff_dvd hw, Nat.prime_dvd_prime_iff_eq, Fact.out, hp]

end AwayFromLevel

section ReductionAtInducedPlaces

open NumberField Parameters Ideal Quotient QuadField

variable {P : Parameters} (D : Data P) [PadicPlace D.N]

open scoped Classical in
/-- Least nonnegative representative of beta at the induced prime. -/
noncomputable def inducedBetaRepresentative : ℕ :=
  let q : 𝓞 P.K →+* 𝓞 D.E ⧸ (inducedPlace (1 : D.Φ)).asIdeal := algebraMap _ _
  ∑ i ∈ Finset.range D.N, if (i : 𝓞 D.E ⧸ (inducedPlace (1 : D.Φ)).asIdeal) = q (betaK P.d) then i else 0

/-- Difference from the integer representative. -/
noncomputable def inducedBetaDifference : 𝓞 P.K := betaK P.d - D.inducedBetaRepresentative

/-- Let `K = ℚ(√(-d))` with `d = P.d`, let `E ⊇ K` be the CM field and `N` the level prime of the
admissible data `D` for `P`, and let `ιₚ : ℂ →+* ℂ_[N]` be the chosen embedding. There is an
integer `δ` of `K` with `1 ≤ ‖ιₚ (δ̄ d)‖` that lies in every prime `inducedPlace σ` of `E`, the
prime above `N` induced by `ιₚ` and the infinite place `σ : D.Φ` of `E`. -/
lemma inducedBetaDifference_spec :
    let δ := D.inducedBetaDifference
    1 ≤ ‖ιₚ (star ↑δ * P.d)‖ ∧
    ∀ σ : D.Φ, algebraMap (𝓞 P.K) (𝓞 D.E) δ ∈ (inducedPlace σ).asIdeal := by
  -- Let `q` be the reduction of the integers of `K` at the prime induced by `ιₚ`.
  -- It maps into the residue field of `E` at that prime.
  let q : 𝓞 P.K →+* 𝓞 D.E ⧸ (inducedPlace (1 : D.Φ)).asIdeal := algebraMap _ _
  have h_ker (x : 𝓞 P.K) : q x = 0 ↔ ‖ιₚ x‖ < 1 := by
    -- `q x` is by definition the class of `algebraMap x`, hence `erw`.
    erw [eq_zero_iff_mem, mem_placeOfEmb, ιₚ.comp_apply, phi_algebraMap]
  -- The residue field has prime order `N`, so the generator `betaK P.d` reduces to some `c : ℕ`.
  have h_card : Nat.card (𝓞 D.E ⧸ (inducedPlace (1 : D.Φ)).asIdeal) = D.N :=
    q_eq_of_modEq_one D.N_modEq_one (p_mem_inducedPlace ..)
  let R := 𝓞 D.E ⧸ (inducedPlace (1 : D.Φ)).asIdeal
  let c := D.inducedBetaRepresentative
  have hc : (c : R) = q (betaK P.d) := by
    classical
    let _ : Fintype R := Fintype.ofFinite _
    let e := ZMod.ringEquivOfPrime R (Fact.out : Nat.Prime D.N)
      (Fintype.card_eq_nat_card.trans h_card)
    let r := e.symm (q (betaK P.d))
    have hr : (r.val : R) = q (betaK P.d) := by
      rw [← map_natCast e, ZMod.natCast_zmod_val, RingEquiv.apply_symm_apply]
    have h_unique (i : ℕ) (hi : i < D.N) (h : (i : R) = q (betaK P.d)) : i = r.val := by
      have he : e (i : ZMod D.N) = e r := by simpa [r] using h
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hi] using congrArg ZMod.val (e.injective he)
    unfold c inducedBetaRepresentative
    rw [Finset.sum_eq_single r.val]
    · change ((if (r.val : R) = q (betaK P.d) then r.val else 0 : ℕ) : R) = q (betaK P.d)
      rwa [ite_eq_left hr]
    · intro i hi hne
      exact ite_eq_right fun h ↦ hne (h_unique i (Finset.mem_range.1 hi) h)
    · exact fun h ↦ (h (Finset.mem_range.2 r.val_lt)).elim
  let δ := D.inducedBetaDifference
  refine ⟨?_, fun σ ↦ ?_⟩
  · -- The conjugate `1 - betaK P.d - c` reduces to `1 - 2 q (betaK P.d)`, whose square is `-d`. As
    -- `N` does not divide `d`, neither this nor the image of `d` is zero.
    have h_ne : q (star δ * P.d) ≠ 0 := by
      suffices 1 - q (betaK P.d) - c ≠ 0 ∧ q P.d ≠ 0 by simpa [δ, inducedBetaDifference, c] using this
      have hd : (P.d : R) ≠ 0 := fun hz ↦
        not_dvd_q₁_mul_d_of_modEq_one D.N_modEq_one (dvd_mul_of_dvd_right
          (((FinPlace.charP_quotient _ (p_mem_inducedPlace (1 : D.Φ))).cast_eq_zero_iff _).1 hz) _)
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

end New.Data

end
