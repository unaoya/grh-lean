module

public import Foundations.LinearAlgebra.InterlacingGeometry.PieriCone
public import Foundations.Analysis.General.Measure.IntegralOperators
public import Foundations.PowerSeries.General.Algebra.HomogeneousMonomials
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-!
# Volumes of degree slabs

The volume of a slab is bounded by slicing an orthant, and factorials bound monomial counts.
-/

open Analysis MatrixAlgebra SchurModule

@[expose] public section

namespace MatrixAlgebra

open Finset Module MeasureTheory Measure Real Nat Subgroup Set Matrix

variable {N : ℕ} [NeZero N]

/-- The slab of nonnegative vectors in `ℝ ^ (n + 1)` with sum in `[d - 1, d]`, where `d ≤ D`, has
volume at most `|Dⁿ / n!|`. -/
lemma volume_sum_mem_Icc_le {n : ℕ} {d D : ℝ} (hd : d ≤ D) :
    volume {y : Fin n.succ → ℝ | (∀ b : Fin n.succ, 0 ≤ y b) ∧ univ.sum y ∈ Set.Icc (d - 1) d} ≤
      ‖D ^ n / n !‖ₑ := by
  -- Slice along the first coordinate `x`. A nonempty slice has `0 ≤ x ≤ D` and lies in the slab
  -- for `d - x ≤ D - x`; integrating `(D - x) ^ n / n !` gives `D ^ (n + 1) / (n + 1)!`.
  induction n generalizing d D with
  | zero =>
    refine (measure_mono (t := Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (d - 1) d) fun y hy ↦ by
      simpa [Set.pi] using hy.right).trans ?_
    simp [volume_pi_pi, -Set.pi_univ_Icc]
  | succ n ih =>
    set S : Set (Fin (n + 1).succ → ℝ) :=
      {y | (∀ b, 0 ≤ y b) ∧ univ.sum y ∈ Icc (d - 1) d}
    let slice (x : ℝ) : Set (Fin n.succ → ℝ) := {y : Fin n.succ → ℝ | Fin.cons x y ∈ S}
    have mem_slice (x : ℝ) (y : Fin n.succ → ℝ) :
        y ∈ slice x ↔ 0 ≤ x ∧ (∀ b, 0 ≤ y b) ∧ univ.sum y ∈ Icc (d - x - 1) (d - x) := by
      simp [slice, S, Fin.sum_cons, Fin.forall_fin_succ (n := n.succ)]
      grind
    have h_support : (fun x ↦ volume (slice x)).support ⊆ .uIcc D 0 := fun x hx ↦ by
      obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero hx
      obtain ⟨hx_nonneg, hy_nonneg, -, h_sum_le⟩ := (mem_slice x y).1 hy
      exact Set.mem_uIcc.2 (.inr ⟨hx_nonneg, by linarith [univ.sum_nonneg fun b _ ↦ hy_nonneg b]⟩)
    calc
      volume S = ∫⁻ x, volume (slice x) := by
        rw [← (volume_preserving_piFinSuccAbove _ 0).symm.measure_preimage_equiv, volume_eq_prod,
          volume.prod_apply (by measurability)]
        simp [slice, Set.preimage, Fin.consEquiv]
      _ = ∫⁻ x in .uIoc D 0, volume (slice x) := by
        rw [setLIntegral_congr uIoc_ae_eq_interval, setLIntegral_eq_of_support_subset h_support]
      _ ≤ ∫⁻ x in .uIoc D 0, ‖(D - x) ^ n / n !‖ₑ := lintegral_mono fun x ↦
        (measure_mono fun y hy ↦ ((mem_slice x y).1 hy).right).trans (ih (sub_le_sub_right hd x))
      _ = ‖D ^ (n + 1) / (n + 1)!‖ₑ := by
        rw [← ofReal_integral_norm_eq_lintegral_enorm (Continuous.integrableOn_uIoc (by fun_prop))]
        simp [← ofReal_norm, integral_div, abs_sub_comm D, integral_pow_abs_sub_uIoc, factorial,
          abs_of_nonneg (show (0 : ℝ) ≤ n + 1 by positivity), div_div]

/-- If `D s ≤ B` for all `N` letters `s`, then the slab of nonnegative vectors with `k + 1` entries
in each letter and degree in `[D s - 1, D s]` has volume at most `|B ^ k / k !| ^ N`. -/
lemma volume_degreeSlab_le {k : ℕ} {D : ZMod N → ℝ} {B : ℝ} (h_deg : ∀ s : ZMod N, D s ≤ B) :
    volume (degreeSlab (k + 1) D) ≤ ‖B ^ k / k !‖ₑ ^ N := by
  let block (s : ZMod N) : Set (Fin k.succ → ℝ) :=
    {y | (∀ b, 0 ≤ y b) ∧ univ.sum y ∈ Icc (D s - 1) (D s)}
  calc
    volume (degreeSlab (k + 1) D) ≤ volume (Set.univ.pi block) := by
      have h_subset : degreeSlab (k + 1) D ⊆ (fun β s b ↦ β (b, s)) ⁻¹' Set.univ.pi block :=
        fun β ⟨hβ_nonneg, hβ_deg⟩ s _ ↦ ⟨fun b ↦ hβ_nonneg (b, s), hβ_deg s⟩
      exact (measure_mono h_subset).trans
        ((measurePreserving_flip.comp measurePreserving_curry).measure_preimage_le _)
    _ = ∏ s : ZMod N, volume (block s) := volume_pi_pi block
    _ ≤ ∏ _s : ZMod N, ‖B ^ k / k !‖ₑ :=
        prod_le_prod fun s _ ↦ volume_sum_mem_Icc_le (h_deg s)
    _ = ‖B ^ k / k !‖ₑ ^ N := by simp

/-- There are at least `n ^ k / k !` monomials of degree `n` in `k + 1` variables. -/
lemma pow_div_factorial_le_card_monomials (k n : ℕ) :
    (n ^ k / k ! : ℝ) ≤ Fintype.card (Monomials (Fin (k + 1)) n) := by
  calc (n ^ k / k ! : ℝ) ≤ ((n + k + 1 - k : ℕ) : ℝ) ^ k / k ! := by gcongr; lia
    _ ≤ ((n + k).choose k : ℝ) := pow_le_choose k (n + k)
    _ = Fintype.card (Monomials (Fin (k + 1)) n) := by
        simp [card_finsuppAntidiag_nat_eq_choose, ← choose_symm_add, add_comm]

end MatrixAlgebra

end
