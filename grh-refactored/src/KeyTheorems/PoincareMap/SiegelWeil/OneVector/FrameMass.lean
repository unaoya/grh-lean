module

public import Foundations.Analysis.General.Analysis.LogEstimates
public import KeyTheorems.PoincareMap.BesselSeriesData.FillingDataAndTerms
public import KeyTheorems.PoincareMap.RealPlace.Basic.VolumeBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import NumberTheory.NumberFields.General.NumberTheory.EmbeddingsAndDifferent
public import NumberTheory.CyclotomicTower.NumberTheory.Field.WeilData
public import KeyTheorems.PoincareMap.SiegelWeil.OneVector.SiegelClassSum

/-!
# The unit sphere and frame masses

## Relation to the literature

Source: undetermined. These local masses use the sphere-volume formula with the
measure normalized by the absolute different generator.
-/

open Analysis CyclotomicTower MatrixAlgebra NumberFields UnitaryGroups Weil

@[expose] public section

open Finset Fintype NumberField Real

namespace PoincareMap

variable {E : Type} [Field E]

/-- The mass of the unit sphere in `ℂ ^ l` at `v` for the measure normalized by the
different generator `δ`. -/
noncomputable def unitSphereMass (δ : 𝓞 E) (l : ℕ) (v : InfinitePlace E) : ℝ :=
  (2 * π) ^ l / (v (δ : E) ^ (l - 1 / 2 : ℝ) * (l - 1).factorial)

/-- The frame mass at `v` is the product of the sphere masses between ranks
`k + 1` and `r`, multiplied by the level factor `N ^ k`. -/
noncomputable def frameMass (δ : 𝓞 E) (N k r : ℕ) (v : InfinitePlace E) : ℝ :=
  N ^ k * ∏ i ∈ Ico k r, unitSphereMass δ (i + 1) v

variable {δ : 𝓞 E}

/-- The sphere mass for a nonzero generator is positive. -/
lemma unitSphereMass_pos (hδ : (δ : E) ≠ 0) (l : ℕ) (v : InfinitePlace E) :
    0 < unitSphereMass δ l v := by
  have h_abs : 0 < v (δ : E) := InfinitePlace.pos_iff.mpr hδ
  unfold unitSphereMass
  positivity

/-- The local frame mass is positive at a positive level. -/
lemma frameMass_pos (hδ : (δ : E) ≠ 0) {N : ℕ} (hN : 0 < N) (k r : ℕ) (v : InfinitePlace E) :
    0 < frameMass δ N k r v :=
  mul_pos (pow_pos (Nat.cast_pos.2 hN) _) (prod_pos fun _ _ ↦ unitSphereMass_pos hδ _ v)

/-- The sphere mass at one infinite place in logarithmic form. -/
lemma log_unitSphereMass_succ (hδ : (δ : E) ≠ 0) (i : ℕ) (v : InfinitePlace E) :
    log (unitSphereMass δ (i + 1) v) =
      (i + 1 : ℝ) * log (2 * π) - (i + 1 / 2 : ℝ) * log (v (δ : E)) -
        log i.factorial := by
  have h_abs : 0 < v (δ : E) := InfinitePlace.pos_iff.mpr hδ
  simp (disch := positivity) only [unitSphereMass, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    log_div, log_mul, log_rpow, log_pow]
  ring

variable [NumberField E]

/-- The product of the sphere masses over the infinite places is positive. -/
lemma prod_unitSphereMass_pos (hδ : (δ : E) ≠ 0) (l : ℕ) :
    0 < ∏ v : InfinitePlace E, unitSphereMass δ l v :=
  prod_pos fun v _ ↦ unitSphereMass_pos hδ l v

/-- The product of the sphere masses over the infinite places and the given range
of ranks is positive. -/
lemma prod_prod_unitSphereMass_pos (hδ : (δ : E) ≠ 0) (k r : ℕ) :
    0 < ∏ i ∈ Ico k r, ∏ v : InfinitePlace E, unitSphereMass δ (i + 1) v :=
  prod_pos fun i _ ↦ prod_unitSphereMass_pos hδ (i + 1)

/-- The product of the frame masses separates the level factor from the sphere masses. -/
lemma prod_frameMass_eq_mul_prod (δ : 𝓞 E) (N k r : ℕ) :
    ∏ v : InfinitePlace E, frameMass δ N k r v =
      ((N : ℝ) ^ k) ^ card (InfinitePlace E) *
        ∏ i ∈ Ico k r, ∏ v : InfinitePlace E, unitSphereMass δ (i + 1) v := by
  simp only [frameMass, prod_mul_distrib, prod_const, card_univ]
  rw [prod_comm]

/-- The logarithm of the product of the sphere masses `sph_{i+1}` over the `f` infinite places is
`-f ((i + 1/2) log rd + log i! - (i + 1) log 2π)`, with `rd` the root discriminant of `E`. -/
lemma log_prod_unitSphereMass (P : Parameters) (s i : ℕ) :
    log (∏ v : P.Φ s, unitSphereMass (P.deltaE s) (i + 1) v) =
      -(Core.numInfPlaces (P.E s) * ((i + 1 / 2) * log (rootDiscr (P.E s)) + log i.factorial - (i + 1) * log (2 * π))) := by
  have hδ : (P.deltaE s).val ≠ 0 :=
    RingOfIntegers.coe_ne_zero_iff.mpr
      (ne_zero_of_differentIdeal_eq_span (P.differentIdeal_eq_span_deltaE (s := s)))
  have h_log_different :
      ∑ v : P.Φ s, log (v (P.deltaE s).val) = Core.numInfPlaces (P.E s) * log (rootDiscr (P.E s)) := by
    rw [← log_prod (f := fun v : P.Φ s ↦ v (P.deltaE s).val)
      (fun v _ ↦ (InfinitePlace.pos_iff.mpr hδ :
        0 < v (P.deltaE s).val).ne'), P.prod_deltaE_eq_rootDiscr_pow, log_pow]
  have h_weight :
      ∑ v : P.Φ s, (i + 1 / 2 : ℝ) * log (v (P.deltaE s).val) =
        (i + 1 / 2 : ℝ) * (Core.numInfPlaces (P.E s) * log (rootDiscr (P.E s))) := by
    rw [← mul_sum, h_log_different]
  rw [log_prod fun v _ ↦ (unitSphereMass_pos (δ := P.deltaE s) hδ (i + 1) v).ne']
  simp_rw [log_unitSphereMass_succ (δ := P.deltaE s) hδ, sum_sub_distrib]
  simp only [h_weight, sum_const, card_univ, nsmul_eq_mul, Core.numInfPlaces]
  ring

/-- The product of the sphere masses `sph_{i+1}` over the infinite places is `mass_i / mass_{i+1}`
up to a factor close to one: the logarithms differ by at most `2 / 2 ^ ϱ` for `4 ϱ + 12 ≤ i` and `8 f ≤ 2 ^ ϱ`. -/
lemma abs_log_prod_unitSphereMass_sub_le (P : Parameters) (s i ϱ : ℕ)
    (h_places : 8 * Core.numInfPlaces (P.E s) ≤ 2 ^ ϱ) (h_rank : 4 * ϱ + 12 ≤ i) :
    |log (∏ v : P.Φ s, unitSphereMass (P.deltaE s) (i + 1) v) - (log (mass (P.E s) i) - log (mass (P.E s) (i + 1)))| ≤
      2 / 2 ^ ϱ := by
  rw [log_prod_unitSphereMass, ← neg_sub (log (mass (P.E s) (i + 1))), neg_sub_neg]
  exact abs_log_mass_ratio_sub_le (P.E s) i ϱ h_places h_rank

/-- The total error in the logarithmic mass ratios for the consecutive ranks in `[k, r)`. -/
lemma abs_sum_log_mass_ratio_sub_le (E : Type) [Field E] [CMType E] [WeilData E]
    (k r ϱ : ℕ) (h_places : 8 * Core.numInfPlaces E ≤ 2 ^ ϱ) (h_rank : 4 * ϱ + 12 ≤ k) :
    |∑ i ∈ Ico k r, (log (mass E (i + 1)) - log (mass E i) -
      Core.numInfPlaces E * ((i + 1 / 2) * log (rootDiscr E) +
        log i.factorial - (i + 1) * log (2 * π)))| ≤ (Ico k r).card * (2 / 2 ^ ϱ) := by
  have h_sum := sum_le_sum (s := Ico k r) fun i hi ↦
    abs_log_mass_ratio_sub_le E i ϱ h_places (h_rank.trans (mem_Ico.mp hi).1)
  rw [sum_const, nsmul_eq_mul] at h_sum
  exact (abs_sum_le_sum_abs _ _).trans h_sum

/-- The logarithm of the product of the `fr_v = N ^ k sph_{k+1} ⋯ sph_r` over the `f` infinite
places, as a linear form in the logarithms of `N`, `2`, `π`, the root discriminant and the `i!`. -/
lemma log_prod_frameMass (P : Parameters) (s : ℕ) (𝔰 : Shape) {N : ℕ}
    (hN : 0 < N) :
    log (∏ v : P.Φ s, frameMass (P.deltaE s) N 𝔰.k 𝔰.r v) =
      Core.numInfPlaces (P.E s) * (𝔰.k * log N - ∑ i ∈ Ico 𝔰.k 𝔰.r, log i.factorial + (2 * 𝔰.ϱ + 1) *
        ((𝔰.k + 𝔰.ϱ + 1) * (log 2 + log π) - (𝔰.k + 𝔰.ϱ + 1 / 2) * log (rootDiscr (P.E s)))) := by
  have hδ : (P.deltaE s).val ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr
    (ne_zero_of_differentIdeal_eq_span (P.differentIdeal_eq_span_deltaE (s := s)))
  have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [prod_frameMass_eq_mul_prod (P.deltaE s) N 𝔰.k 𝔰.r, log_mul (by positivity) (prod_prod_unitSphereMass_pos (δ := P.deltaE s) hδ 𝔰.k 𝔰.r).ne',
    log_prod fun i _ ↦ (prod_unitSphereMass_pos (δ := P.deltaE s) hδ (i + 1)).ne', log_pow, log_pow]
  simp only [log_prod_unitSphereMass, sum_neg_distrib, ← mul_sum]
  have h_rank := 𝔰.r_eq_k_add_two_mul_varrho_add_one
  have h_sum_ranks : ∑ i ∈ Ico 𝔰.k 𝔰.r, (i : ℝ) = (2 * 𝔰.ϱ + 1) * (𝔰.k + 𝔰.ϱ) := by
    rw [h_rank, sum_Ico_odd_length_cast]
  have h_card_ranks : ((Ico 𝔰.k 𝔰.r).card : ℝ) = 2 * 𝔰.ϱ + 1 := by
    simp [h_rank]
  have h_sum : ∑ i ∈ Ico 𝔰.k 𝔰.r,
      ((i + 1 / 2) * log (rootDiscr (P.E s)) + log i.factorial - (i + 1) * log (2 * π)) =
        ∑ i ∈ Ico 𝔰.k 𝔰.r, log i.factorial + (2 * 𝔰.ϱ + 1) *
          ((𝔰.k + 𝔰.ϱ + 1 / 2) * log (rootDiscr (P.E s)) - (𝔰.k + 𝔰.ϱ + 1) * log (2 * π)) := by
    simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul,
      h_sum_ranks, h_card_ranks]
    ring
  rw [h_sum, log_mul two_ne_zero pi_ne_zero]
  ring

namespace BesselSeriesData

section Products

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : BesselSeriesData E 𝔰)

/-- With `fr_v` the frame mass, and `d_v`, `deg_v` the dimension and the degree of the Bessel system
at `v`, the product of the `fr_v d_v ^ 2 / deg_v` is `(∏ fr_v) d ^ 2 / deg`, where `d` and `deg` are
the dimension and the degree of the tensor product of the Bessel systems. -/
lemma prod_frameMass_mul_div_eq :
    ∏ v : InfinitePlace E, frameMass S.deltaE S.N 𝔰.k 𝔰.r v * Fintype.card (S.besselSystem v).Index ^ 2 /
        (S.besselSystem v).deg =
      (∏ v : InfinitePlace E, frameMass S.deltaE S.N 𝔰.k 𝔰.r v) * Fintype.card S.BesselCoord ^ 2 /
        S.besselDegree := by
  rw [prod_div_distrib, prod_mul_distrib, prod_pow, Fintype.card_pi, Nat.cast_prod, besselDegree]

/-- At an infinite place `v`, let `fr_v` be the frame mass, `sph_k` the mass of the unit sphere in
the rank `k` of `X₀`, `d_v` and `deg_v` the number of coordinates and the degree of the Bessel
system, and `c_v = fr_v N ^ k d_v ^ 2 / (sph_k deg_v)`, with `N` the prime level. The product of
the `sph_k c_v` over the `f` infinite places is `N ^ (k f) (∏ fr_v) d ^ 2 / deg`, where
`d = ∏ d_v` and `deg = ∏ deg_v`: the masses `sph_k` cancel. -/
lemma prod_unitSphereMass_mul_div_eq :
    ∏ v : InfinitePlace E, unitSphereMass S.deltaE 𝔰.k v * (frameMass S.deltaE S.N 𝔰.k 𝔰.r v * S.N ^ 𝔰.k *
        Fintype.card (S.besselSystem v).Index ^ 2 /
          (unitSphereMass S.deltaE 𝔰.k v * (S.besselSystem v).deg)) =
      (S.N ^ 𝔰.k) ^ Core.numInfPlaces E * ((∏ v : InfinitePlace E, frameMass S.deltaE S.N 𝔰.k 𝔰.r v) * Fintype.card S.BesselCoord ^ 2 /
        S.besselDegree) := by
  have h_const : ((S.N : ℝ) ^ 𝔰.k) ^ Core.numInfPlaces E = ∏ _v : InfinitePlace E, (S.N : ℝ) ^ 𝔰.k := by simp
  rw [← S.prod_frameMass_mul_div_eq, h_const, ← prod_mul_distrib]
  congr! 1 with v
  field_simp [(unitSphereMass_pos (δ := S.deltaE) S.deltaE_ne_zero 𝔰.k v).ne']

end Products

/-- The product of the `fr_v = N ^ k sph_{k+1} ⋯ sph_r` over the `f` infinite places is at most
`(1 + b⁻⁹) (1 - N ^ (-k)) ^ (2 f) N ^ (k f) mass_k / mass_r`. The statement has `mass_r` and the
factor `(1 - N ^ (-k)) ^ (2 f)` moved to the left side. -/
lemma prod_frameMass_mul_le {P : Parameters} {s : ℕ} {𝔰 : Shape}
    (S : BesselSeriesData (P.E s) 𝔰) (hδ : S.deltaE = P.deltaE s)
    (h_places : 8 * Core.numInfPlaces (P.E s) ≤ 2 ^ 𝔰.ϱ) (h_rank : 4 * 𝔰.ϱ + 12 ≤ 𝔰.k)
    (h_budget : ((𝔰.r : ℝ) - 𝔰.k) * (2 / 2 ^ 𝔰.ϱ) + 2 * (Core.numInfPlaces (P.E s) * (2 / S.N)) ≤
      2 * S.b⁻¹ ^ 9 / (S.b⁻¹ ^ 9 + 2)) :
    (∏ v : P.Φ s, frameMass S.deltaE S.N 𝔰.k 𝔰.r v) * mass (P.E s) 𝔰.r * (S.N ^ 𝔰.k / (S.N ^ 𝔰.k - 1)) ^ (2 * (Core.numInfPlaces (P.E s))) ≤
      (1 + S.b⁻¹ ^ 9) * ((S.N ^ 𝔰.k) ^ (Core.numInfPlaces (P.E s)) * mass (P.E s) 𝔰.k) := by
  rw [hδ]
  have hδ_ne : (P.deltaE s).val ≠ 0 := by simpa only [hδ] using S.deltaE_ne_zero
  have hb : 0 < S.b := zero_lt_one.trans_le S.one_le_b
  have hk : 0 < 𝔰.k := Fintype.card_pos_iff.2 ⟨𝔰.k₀⟩
  have hkr : 𝔰.k ≤ 𝔰.r := by
    rw [𝔰.r_eq_k_add_two_mul_varrho_add_one]
    omega
  -- Take logarithms: the product of the `sph_{i+1}` is `mass_i / mass_{i+1}` up to a small error,
  -- and these ratios telescope.
  let sphereProd : ℝ := ∏ i ∈ Ico 𝔰.k 𝔰.r, ∏ v : P.Φ s, unitSphereMass (P.deltaE s) (i + 1) v
  have sphereProd_pos : 0 < sphereProd := prod_prod_unitSphereMass_pos (δ := P.deltaE s) hδ_ne 𝔰.k 𝔰.r
  have mass_k_pos : 0 < mass (P.E s) 𝔰.k := mass_pos (P.E s) 𝔰.k
  have mass_r_pos : 0 < mass (P.E s) 𝔰.r := mass_pos (P.E s) 𝔰.r
  have ratio_pos : (0 : ℝ) < S.N ^ 𝔰.k / (S.N ^ 𝔰.k - 1) := div_pos
    (mod_cast pow_pos S.N_prime.pos _)
    (natCast_pow_sub_one_pos_of_two_le S.N_prime.two_le hk)
  have log_sphereProd_add_le : log (mass (P.E s) 𝔰.r) - log (mass (P.E s) 𝔰.k) + log sphereProd ≤
      log (1 + S.b⁻¹ ^ 9) - 2 * ((Core.numInfPlaces (P.E s)) * (2 / S.N)) := by
    rw [log_prod fun i _ ↦ (prod_unitSphereMass_pos (δ := P.deltaE s) hδ_ne (i + 1)).ne',
      ← sum_Ico_sub (fun i : ℕ ↦ log (mass (P.E s) i)) hkr, ← sum_add_distrib]
    refine (sum_le_sum fun i hi ↦ ?_).trans
      (sum_Ico_const_le_log_one_add_sub hkr (by positivity) h_budget)
    have h_compare := abs_log_prod_unitSphereMass_sub_le P s i 𝔰.ϱ
      h_places (h_rank.trans (mem_Ico.mp hi).1)
    linarith [le_of_abs_le h_compare]
  have h_ratio : (Core.numInfPlaces (P.E s)) * log (S.N ^ 𝔰.k / (S.N ^ 𝔰.k - 1)) ≤ (Core.numInfPlaces (P.E s)) * (2 / S.N) :=
    mul_le_mul_of_nonneg_left (log_natCast_pow_div_pow_sub_one_le S.N_prime.two_le hk) (Nat.cast_nonneg _)
  have sphereProd_mul_mass_le :
      sphereProd * mass (P.E s) 𝔰.r * (S.N ^ 𝔰.k / (S.N ^ 𝔰.k - 1)) ^ (2 * (Core.numInfPlaces (P.E s))) ≤
        (1 + S.b⁻¹ ^ 9) * mass (P.E s) 𝔰.k := by
    rw [← log_le_log_iff (by positivity) (by positivity)]
    simp (disch := positivity) only [log_mul, log_pow, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  rw [prod_frameMass_eq_mul_prod (P.deltaE s) S.N 𝔰.k 𝔰.r]
  linear_combination ((S.N : ℝ) ^ 𝔰.k) ^ (Core.numInfPlaces (P.E s)) * sphereProd_mul_mass_le

/-- The product of the `fr_v = N ^ k sph_{k+1} ⋯ sph_r` over the `f` infinite places `v` of `E`
satisfies `(∏ fr_v) c_G ^ f |disc E| ^ (ϱ / 2) = c_S N ^ (2 k f) vol(Ô) ^ (ϱ + 1 + 2 ϱ (ϱ + k))`. -/
lemma prod_frameMass_mul_openCellConst_eq {P : Parameters} {s : ℕ} {𝔰 : Shape}
    (S : BesselSeriesData (P.E s) 𝔰) (hδ : S.deltaE = P.deltaE s) :
    (∏ v : P.Φ s, frameMass S.deltaE S.N 𝔰.k 𝔰.r v) *
        (𝔰.openCellConst ^ (Core.numInfPlaces (P.E s)) * (√√|NumberField.discr (P.E s)| ^ 𝔰.ϱ) ^ 2) =
      S.siegelConst * ((S.N ^ 𝔰.k) ^ (Core.numInfPlaces (P.E s))) ^ 2 *
        volÔ (P.E s) ^ (𝔰.ϱ + 1 + 2 * (𝔰.ϱ * (𝔰.ϱ + 𝔰.k))) := by
  -- Both sides are positive, and their logarithms are linear in those of `2`, `π`, `N`, the root
  -- discriminant and the factorials.
  have rd_pos : 0 < rootDiscr (P.E s) := rootDiscr_pos (P.E s)
  have N_pos : (0 : ℝ) < S.N := mod_cast S.N_prime.pos
  have frame_pos : 0 < ∏ v : P.Φ s, frameMass S.deltaE S.N 𝔰.k 𝔰.r v := by
    exact prod_pos fun v _ ↦ frameMass_pos (δ := S.deltaE) S.deltaE_ne_zero S.N_prime.pos 𝔰.k 𝔰.r v
  have cell_pos : 0 < 𝔰.openCellConst := 𝔰.openCellConst_pos
  have h_root : √√|(NumberField.discr (P.E s) : ℝ)| = √(rootDiscr (P.E s) ^ Core.numInfPlaces (P.E s)) := by
    rw [abs_discr_eq_rootDiscr_pow, sqrt_sq (by positivity)]
  have h_siegel : S.siegelConst = (π ^ 𝔰.k / (𝔰.k - 1).factorial / S.N ^ 𝔰.k) ^ (Core.numInfPlaces (P.E s)) *
      √(rootDiscr (P.E s) ^ Core.numInfPlaces (P.E s)) * ((rootDiscr (P.E s) / 2) ^ Core.numInfPlaces (P.E s))⁻¹ ^ 𝔰.k := by
    rw [siegelConst, volÔ_eq, h_root]
  rw [hδ] at frame_pos ⊢
  rw [h_siegel, volÔ_eq, h_root]
  refine log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) ?_
  simp (disch := positivity) only [log_mul, log_div, log_pow, log_inv, log_sqrt,
    log_prod_frameMass P s 𝔰 S.N_prime.pos, 𝔰.log_openCellConst]
  push_cast
  ring

end BesselSeriesData

end PoincareMap

end
