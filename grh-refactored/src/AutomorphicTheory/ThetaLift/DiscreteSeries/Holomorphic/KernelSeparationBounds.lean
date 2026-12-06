module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Bounds for separation of holomorphic kernels

## Relation to the literature

Source: undetermined.
-/

@[expose] public section

namespace ThetaLift

/-- The exponent parameter for kernel separation, where `f` is the number of infinite places
and `t` bounds the rank. Formerly `AdmissibleData.nStar` for the standard data. -/
def kernelSeparationExponent (f t : ℕ) : ℕ :=
  f * (2 * t ^ 3)

theorem kernelSeparationExponent_eq (f t : ℕ) :
    kernelSeparationExponent f t = f * (2 * t ^ 3) :=
  rfl

/-- The separation between the two sign blocks of the holomorphic weights.
Formerly `AdmissibleData.holomorphicKernelGap`. -/
abbrev holomorphicKernelGap (f t : ℕ) : ℕ :=
  300 * kernelSeparationExponent f t

theorem kernelSeparationExponent_pos {f t : ℕ} (hf : 0 < f) (ht : 0 < t) :
    0 < kernelSeparationExponent f t := by
  exact Nat.mul_pos hf (Nat.mul_pos (by decide) (pow_pos ht _))

theorem one_le_holomorphicKernelGap {f t : ℕ} (hf : 0 < f) (ht : 0 < t) :
    1 ≤ holomorphicKernelGap f t :=
  Nat.mul_pos (by decide) (kernelSeparationExponent_pos hf ht)

/-- A positive number of infinite places and a rank bounded by `t` suffice for the
rank-cube bound on the separation exponent. Formerly `AdmissibleData.two_mul_card_pow_three_le_nStar`. -/
theorem two_mul_cube_le_kernelSeparationExponent {f n t : ℕ} (hf : 0 < f) (hn : n ≤ t) :
    2 * n ^ 3 ≤ kernelSeparationExponent f t :=
  (by gcongr : 2 * n ^ 3 ≤ 2 * t ^ 3).trans (Nat.le_mul_of_pos_left _ hf)

/-- The separation exceeds the gap needed to identify the holomorphic discrete-series
coefficient with the quotient of principal minors. -/
theorem holomorphicKernelGap_exceeds_discreteSeriesThreshold {f n t : ℕ}
    (hf : 0 < f) (hn_pos : 0 < n) (hn : n ≤ t) :
    500 * n ^ 3 + 8 * kernelSeparationExponent f t + n + 1 < holomorphicKernelGap f t := by
  dsimp only [holomorphicKernelGap]
  linarith [two_mul_cube_le_kernelSeparationExponent hf hn, Nat.le_self_pow three_ne_zero n,
    hn_pos]

/-- The product of the uniform tail constants over the infinite places, times the
growth factor, is at most the size bound to the separation exponent.
Formerly `AdmissibleData.two_pow_mul_pow_f_le_b_pow_nStar`. -/
theorem two_pow_mul_tailConstant_pow_le {b : ℝ} {f t : ℕ}
    (hb_large : 2 ^ 25 ≤ b) (ht : 14 ≤ t) :
    2 ^ (6 * kernelSeparationExponent f t) * (2 ^ (13 * t ^ 3) * b ^ (14 * t ^ 2)) ^ f ≤
      b ^ kernelSeparationExponent f t := by
  have hb : 1 ≤ b := (show (1 : ℝ) ≤ 2 ^ 25 by norm_num).trans hb_large
  calc
    _ = (2 ^ 25) ^ (f * t ^ 3) * b ^ (f * (14 * t ^ 2)) := by
      rw [kernelSeparationExponent_eq, ← pow_mul]
      ring
    _ ≤ b ^ (f * t ^ 3) * b ^ (f * (t * t ^ 2)) := by gcongr
    _ = _ := by
      rw [kernelSeparationExponent_eq]
      ring

end ThetaLift
