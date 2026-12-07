module

public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleCompletions
public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleTopology
public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleIdempotents
public import NumberTheory.NumberFields.Adelic.FiniteAdeles.FiniteAdeleMaps
public import NumberTheory.NumberFields.General.Groups.TameHilbert90

open Analysis MatrixAlgebra NumberFields

@[expose] public section

/-!
## Hilbert 90 for finite ideles

`NumberFields.hilbert90_finite_idele` is Hilbert's Theorem 90 for the finite adeles of `L` and an
automorphism `σ` of `L/K`, acting through `NumberFields.adeleMap`. It follows from Galois descent for the
semilinear map `x ↦ u * σ x`, together with the fact that two of its fixed points have a common
divisor that is again fixed.
-/

section IdeleHilbert90

open AlgEquiv Valued

namespace NumberFields

variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L] {σ : Gal(L/K)} {u : 𝔸f L}

/-- At each finite place take the component of larger valuation, taking `a` in a tie. -/
noncomputable def commonAdeleDivisor (a b : 𝔸f L) : 𝔸f L :=
  b + idem {w | v (b w) ≤ v (a w)} * (a - b)

/-- The common divisor of two fixed finite adeles is itself fixed. -/
lemma commonAdeleDivisor_spec {a b : 𝔸f L} (ha : u * adeleMap (σ : L →+* L) a = a)
    (hb : u * adeleMap (σ : L →+* L) b = b) :
    let c := commonAdeleDivisor a b
    c ∣ a ∧ c ∣ b ∧ u * adeleMap (σ : L →+* L) c = c := by
  let c := commonAdeleDivisor a b
  have c_apply (w : FinPlace L) : c w = if v (b w) ≤ v (a w) then a w else b w := by
    by_cases h : v (b w) ≤ v (a w) <;> simp [c, commonAdeleDivisor, h]
  have dvd_of_le {x : 𝔸f L} (hx : ∀ w : FinPlace L, v (x w) ≤ v (c w)) : c ∣ x := by
    obtain ⟨y, -, hy⟩ := exists_eq_mul_iff_v_le.mpr hx
    exact ⟨y, hy⟩
  have ha_le (w : FinPlace L) : v (a w) ≤ v (c w) := by grind
  have hb_le (w : FinPlace L) : v (b w) ≤ v (c w) := by simp [c_apply, apply_ite]
  refine ⟨dvd_of_le ha_le, dvd_of_le hb_le, DFunLike.ext _ _ fun w ↦ ?_⟩
  have haw : u w * adeleMap (σ : L →+* L) a w = a w := by rw [← finAdele_mul_apply, ha]
  have hbw : u w * adeleMap (σ : L →+* L) b w = b w := by rw [← finAdele_mul_apply, hb]
  change u w * adeleMap (σ : L →+* L) c w = c w
  by_cases hw : u w = 0
  · -- both `a` and `b`, hence `c`, vanish at a zero of `u`
    have ha_zero : a w = 0 := by rw [← haw, hw, zero_mul]
    simp [c_apply, hw, ha_zero, show b w = 0 by rw [← hbw, hw, zero_mul]]
  · rw [adeleMap_apply (σ : L →+* L) rfl] at haw hbw ⊢
    -- Since `σ` preserves valuations, the choice at `w` agrees with that at the pullback of `w`.
    have h_choice : v (b w) ≤ v (a w) ↔
        v (b (FinPlace.comap (σ : L →+* L) w)) ≤ v (a (FinPlace.comap (σ : L →+* L) w)) := by
      rw [← haw, ← hbw]
      simp [zero_lt_iff, hw, v_locMap_eq_of_surjective (σ : L →+* L) rfl σ.surjective]
    rw [c_apply, c_apply, if_congr h_choice rfl rfl]
    split_ifs
    exacts [haw, hbw]

/-- Hilbert's Theorem 90 for finite ideles. Let `σ ∈ Gal(L/K)` have order `n`, and let the finite
adele `u` of `L` have norm `∏_{i < n} σ ^ i u = 1`. Then `u * σ c = c` for some invertible finite
adele `c`. -/
lemma hilbert90_finite_idele [NumberField K]
    (hu : ∏ i ∈ Finset.range (orderOf σ), adeleMap (↑(σ ^ i) : L →+* L) u = 1) :
    ∃ c : 𝔸f L, IsUnit c ∧ u * adeleMap (σ : L →+* L) c = c := by
  -- By Galois descent `1` lies in the `L`-span of the solutions of `u * σ c = c`. Any two solutions
  -- have a common divisor that is a solution, so a single solution divides `1`.
  let τ : 𝔸f L →ₛₗ[(σ : L →+* L)] 𝔸f L :=
    { toFun x := u * adeleMap σ x
      map_add' x y := by rw [map_add, mul_add]
      map_smul' r x := by simp [Algebra.smul_def, mul_left_comm] }
  -- `τ^[n] x = (∏ i < n, σ ^ i u) * σ ^ n x`; for `n = orderOf σ` this is `x`, by `hu`.
  have τ_order (x : 𝔸f L) : τ^[orderOf σ] x = x := by
    simp [τ, iterate_mul_apply, adeleMap_gal_pow, aut_one, hu]
  -- Descent (`σ` is tame at level `1`) at the prime `⊥` of the field `L`.
  obtain ⟨r, hr, h_span⟩ :=
    (isTameAtLevel_gal σ).exists_smul_mem_span_fixedPoints τ τ_order ⊥ one_ne_zero
  -- Every element of the span of the solutions is divisible by a solution.
  have divisible (x : 𝔸f L) (hx : x ∈ Submodule.span L (Function.fixedPoints τ)) :
      ∃ c : 𝔸f L, c ∣ x ∧ u * adeleMap σ c = c := by
    induction hx using Submodule.span_induction with
    | mem c hc => exact ⟨c, dvd_rfl, hc⟩
    | zero => exact ⟨0, dvd_refl 0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha_dvd, ha⟩ := hx
      obtain ⟨b, hb_dvd, hb⟩ := hy
      obtain ⟨hca, hcb, hc⟩ := commonAdeleDivisor_spec ha hb
      exact ⟨commonAdeleDivisor a b, dvd_add (hca.trans ha_dvd) (hcb.trans hb_dvd), hc⟩
    | smul r x _ hx =>
      obtain ⟨c, hc_dvd, hc⟩ := hx
      exact ⟨c, dvd_smul_of_dvd r hc_dvd, hc⟩
  have one_mem : (1 : 𝔸f L) ∈ Submodule.span L (Function.fixedPoints τ) := by
    simpa [smul_smul, Ideal.mem_bot.not.mp hr] using h_span (r⁻¹ • 1)
  obtain ⟨c, hc_dvd, hc⟩ := divisible 1 one_mem
  exact ⟨c, isUnit_of_dvd_one hc_dvd, hc⟩

end NumberFields

end IdeleHilbert90
