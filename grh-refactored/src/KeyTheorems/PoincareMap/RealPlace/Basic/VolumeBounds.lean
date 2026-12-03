module

public import Foundations.Analysis.General.Analysis.IntervalSums
public import KeyTheorems.PoincareMap.RealPlace.Basic.BesselBasic
public import Representations.DiscreteSeries.HarishChandra.Parameters

/-!
# Volume and formal degree bounds for real Bessel systems

## Relation to the literature

Source: undetermined. These estimates use the sphere-volume formula for the compact unitary
group and the product expression for Weyl's dimension polynomial.
-/

open DiscreteSeries MatrixAlgebra

@[expose] public section

open Finset Fintype

namespace DiscreteSeries

/-- The ratio of the volumes of the two compact unitary groups is bounded by a power of
any `b ≥ 1` that bounds the larger rank. -/
lemma volU_div_volU_le_pow {k r : ℕ} {b : ℝ} (hkr : k ≤ r) (hb : 1 ≤ b) (hr : (r : ℝ) ≤ b) :
    volU k / volU r ≤ (b ^ r) ^ r := by
  have h_factor (i : ℕ) (hi : i < r) : (sphereDensity (i + 1) 1)⁻¹ ≤ b ^ r := by
    have h_denom : (1 : ℝ) ≤ 2 * Real.pi ^ (i + 1) := by bound [Real.two_le_pi]
    calc (sphereDensity (i + 1) 1)⁻¹ = i.factorial / (2 * Real.pi ^ (i + 1)) := by
          simp [sphereDensity, div_eq_mul_inv]
      _ ≤ (r : ℝ) ^ r := by
          grw [← h_denom, div_one, Nat.factorial_le hi.le, Nat.factorial_le_pow, Nat.cast_pow]
      _ ≤ b ^ r := pow_le_pow_left₀ r.cast_nonneg hr _
  calc volU k / volU r = ∏ i ∈ Ico k r, (sphereDensity (i + 1) 1)⁻¹ := by
        rw [volU.eq_1 r, ← prod_range_mul_prod_Ico _ hkr, ← volU, prod_inv_distrib,
          div_mul_cancel_left₀ (volU_pos _).ne']
    _ ≤ ∏ _ ∈ Ico k r, b ^ r := by
        gcongr with i hi
        exact h_factor i (mem_Ico.1 hi).2
    _ ≤ (b ^ r) ^ r := by
        grw [prod_const, Nat.card_Ico, tsub_le_self]
        exact one_le_pow₀ hb

/-- Weyl's dimension polynomial of the doubled Harish-Chandra parameter is bounded by
`b ^ (2 r²)` when its entries are bounded by `b²`. -/
lemma weylDimensionPoly_le_pow {𝔰 : Shape} (u : 𝔰.BesselIndex → ℤ) {b : ℝ}
    (hb : 1 ≤ b) (h_abs : ∀ i, |(u i : ℝ)| ≤ b ^ 2) :
    weylDimensionPoly u ≤ b ^ (2 * 𝔰.r ^ 2) := by
  have hb_sq : 1 ≤ b ^ 2 := one_le_pow₀ hb
  have h_factor (i j : 𝔰.BesselIndex) : |(u i - u j : ℝ) / 2| ≤ b ^ 2 := by
    grw [abs_div, abs_sub, h_abs, h_abs, abs_two, add_self_div_two]
  have h_denom : (1 : ℝ) ≤ ∏ i ∈ Finset.range 𝔰.r, ↑i.factorial :=
    Finset.one_le_prod₀ fun i _ ↦ mod_cast i.factorial_pos
  calc weylDimensionPoly u ≤ ∏ i, ∏ j with u j < u i, |(u i - u j : ℝ) / 2| := by
        grw [weylDimensionPoly, le_abs_self (∏ _, _), ← h_denom, div_one]
        simp only [abs_prod, le_refl]
    _ ≤ ∏ _ : 𝔰.BesselIndex, (b ^ 2) ^ 𝔰.r := by
        gcongr with i
        grw [h_factor, prod_const, card_filter_le, card_univ]
    _ = b ^ (2 * 𝔰.r ^ 2) := by
        rw [prod_const, card_univ, ← pow_mul, ← pow_mul, ← sq]

end DiscreteSeries

namespace MatrixAlgebra.Shape

/-- The rank of the Bessel space is the smaller rank plus the number of added rows. -/
lemma r_eq_k_add_two_mul_varrho_add_one (𝔰 : Shape) : 𝔰.r = 𝔰.k + (2 * 𝔰.ϱ + 1) := by
  simpa only [Fintype.card_sum, Fintype.card_fin] using (Fintype.card_congr 𝔰.besselIndexEquiv).symm

/-- The scaled ratio of compact volumes is bounded by `b ^ (2 r²)` for a rank-`r` Bessel shape
when `b` bounds both `r` and `π`. -/
lemma scaledVolumeRatio_le_pow (𝔰 : Shape) {b : ℝ}
    (hb : 1 ≤ b) (hr : (𝔰.r : ℝ) ≤ b) (h_pi : Real.pi ≤ b) :
    𝔰.scaledVolumeRatio ≤ b ^ (2 * 𝔰.r ^ 2) := by
  have h_rank := 𝔰.r_eq_k_add_two_mul_varrho_add_one
  have hkr : 𝔰.k ≤ 𝔰.r := by omega
  have h_mul : (2 * 𝔰.ϱ + 1) * 𝔰.k ≤ 𝔰.r ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) hkr
  grw [scaledVolumeRatio, DiscreteSeries.volU_div_volU_le_pow hkr hb hr, h_pi, h_mul]
  exact le_of_eq (by ring)

/-- The product entering the real Bessel estimate is bounded by `b ^ (4 r²)`. -/
lemma weylDimensionPoly_mul_scaledVolumeRatio_le_pow (𝔰 : Shape) (u : 𝔰.BesselIndex → ℤ)
    {b : ℝ} (hb : 1 ≤ b) (hr : (𝔰.r : ℝ) ≤ b) (h_pi : Real.pi ≤ b)
    (h_abs : ∀ i, |(u i : ℝ)| ≤ b ^ 2) :
    weylDimensionPoly u * 𝔰.scaledVolumeRatio ≤ b ^ (4 * 𝔰.r ^ 2) := by
  have h_nonneg : 0 ≤ 𝔰.scaledVolumeRatio :=
    mul_nonneg (div_pos (volU_pos _) (volU_pos _)).le (by positivity)
  grw [DiscreteSeries.weylDimensionPoly_le_pow (𝔰 := 𝔰) u hb h_abs, 𝔰.scaledVolumeRatio_le_pow hb hr h_pi,
    ← pow_add]
  exact le_of_eq (by ring)

open Real in
/-- The logarithm of `c_G = vol U(k) (2 π ^ k / (k - 1)!) / vol U(r)`, the constant of the open
cell, as a linear form in the logarithms of `2`, `π` and the factorials. Here `vol U(j)` is the
volume of the compact unitary group. The shape `𝔰` records the number `ϱ` of hyperbolic planes
and an index set with `k` elements. -/
lemma log_openCellConst (𝔰 : Shape) :
    log 𝔰.openCellConst =
      log 2 + 𝔰.k * log π - log (𝔰.k - 1).factorial + ∑ i ∈ Ico 𝔰.k 𝔰.r, log i.factorial -
        (2 * 𝔰.ϱ + 1) * (log 2 + (𝔰.k + 𝔰.ϱ + 1) * log π) := by
  have h_rank := 𝔰.r_eq_k_add_two_mul_varrho_add_one
  have h_rank_le : 𝔰.k ≤ 𝔰.r := by omega
  have h_sum_ranks : ∑ i ∈ Ico 𝔰.k 𝔰.r, (i : ℝ) = (2 * 𝔰.ϱ + 1) * (𝔰.k + 𝔰.ϱ) := by
    rw [h_rank, sum_Ico_odd_length_cast]
  have h_card_ranks : ((Ico 𝔰.k 𝔰.r).card : ℝ) = 2 * 𝔰.ϱ + 1 := by
    simp [h_rank]
  have h_vol : volU 𝔰.r = volU 𝔰.k * ∏ i ∈ Ico 𝔰.k 𝔰.r, 2 * π ^ (i + 1) / i.factorial := by
    simp only [volU, sphereDensity, add_tsub_cancel_right, one_pow, mul_one,
      prod_range_mul_prod_Ico _ h_rank_le]
  have h_cell : 𝔰.openCellConst = (∏ i ∈ Ico 𝔰.k 𝔰.r, 2 * π ^ (i + 1) / i.factorial)⁻¹ *
      (2 * π ^ 𝔰.k / (𝔰.k - 1).factorial) := by
    rw [openCellConst, h_vol,
      div_mul_cancel_left₀ (volU_pos _).ne', sphereDensity, one_pow, mul_one]
  rw [h_cell, log_mul (by positivity) (by positivity), log_inv, log_prod fun i _ ↦ by positivity]
  simp (disch := positivity) only [log_div, log_mul, log_pow, sum_sub_distrib, sum_add_distrib,
    ← sum_mul, sum_const, nsmul_eq_mul, Nat.cast_succ, h_sum_ranks, h_card_ranks]
  ring

end MatrixAlgebra.Shape

end
