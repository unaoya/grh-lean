module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Real

/-!
# Exponential bounds and nonnegative extended suprema

Pointwise bounds `u a ≤ exp B` implying `v b ≤ exp (B + C)` for all real `B` are equivalent
to a multiplicative inequality of the suprema of the nonnegative parts.
-/

@[expose] public section

namespace AutomorphicForm

open scoped ENNReal

/-- The pointwise implications `u a ≤ exp B → v b ≤ exp (B + C)`, with the input bound imposed
on every `a`, are equivalent to `sup v ≤ exp C * sup u` on taking suprema via `ENNReal.ofReal`.
The functions `u` and `v` may be unbounded or have empty domains. -/
lemma forall_le_exp_add_iff_iSup_ofReal_le {α β : Type*} (u : α → ℝ) (v : β → ℝ) (C : ℝ) :
    (∀ B : ℝ, (∀ a, u a ≤ Real.exp B) → ∀ b, v b ≤ Real.exp (B + C)) ↔
      (⨆ b, ENNReal.ofReal (v b)) ≤
        ENNReal.ofReal (Real.exp C) * (⨆ a, ENNReal.ofReal (u a)) := by
  have h_exp (B : ℝ) : ENNReal.ofReal (Real.exp (B + C)) =
      ENNReal.ofReal (Real.exp C) * ENNReal.ofReal (Real.exp B) := by
    rw [add_comm B C, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos C).le]
  set U := ⨆ a, ENNReal.ofReal (u a)
  have h_point (a : α) : ENNReal.ofReal (u a) ≤ U := le_iSup (fun a ↦ ENNReal.ofReal (u a)) a
  constructor
  · intro h
    by_cases ht : U = ∞
    · rw [ht, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos C)).ne']
      exact le_top
    by_cases hz : U = 0
    · rw [hz, mul_zero]
      refine iSup_le fun b ↦ (ENNReal.ofReal_eq_zero.2 ?_).le
      by_contra! hv
      have hu (a : α) : u a ≤ 0 :=
        ENNReal.ofReal_eq_zero.1 (le_antisymm ((h_point a).trans_eq hz) bot_le)
      have hb := h (Real.log (v b / 2) - C)
        (fun a ↦ (hu a).trans (Real.exp_pos _).le) b
      rw [sub_add_cancel, Real.exp_log (by positivity)] at hb
      linarith
    have h_pos : 0 < U.toReal := ENNReal.toReal_pos hz ht
    have h_eq : ENNReal.ofReal (Real.exp (Real.log U.toReal)) = U := by
      rw [Real.exp_log h_pos, ENNReal.ofReal_toReal ht]
    have hu (a : α) : u a ≤ Real.exp (Real.log U.toReal) :=
      (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 ((h_point a).trans_eq h_eq.symm)
    refine iSup_le fun b ↦ ?_
    calc
      ENNReal.ofReal (v b) ≤ ENNReal.ofReal (Real.exp (Real.log U.toReal + C)) :=
        ENNReal.ofReal_le_ofReal (h _ hu b)
      _ = _ := by rw [h_exp, h_eq]
  · intro h B hB b
    have h_bound : U ≤ ENNReal.ofReal (Real.exp B) :=
      iSup_le (f := fun a ↦ ENNReal.ofReal (u a)) fun a ↦ ENNReal.ofReal_le_ofReal (hB a)
    apply (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1
    rw [h_exp]
    exact (le_iSup (fun b ↦ ENNReal.ofReal (v b)) b).trans
      (h.trans (mul_le_mul_right h_bound _))

end AutomorphicForm

end
