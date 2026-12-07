module

public import NumberTheory.ClassField.NumberTheory.Twists.LValues.ModulusNormPowers
public import Foundations.LinearAlgebra.Base

section ModulusNormPowers

open MatrixAlgebra

@[expose] public section

namespace ClassField

open Finset

variable {I : Type*} {q : I → ℕ} {c c' : I → ℂ} {f f' : I → ℝ}

lemma HasAbsUpToSomeNormPower.const (q : I → ℕ) (a : ℂ) :
    HasAbsUpToSomeNormPower q (fun _ ↦ a) 1 :=
  ⟨0, ‖a‖ ^ 2, by simp⟩

/-- Taking reciprocals negates the exponent and inverts the real factor. -/
lemma HasAbsUpToSomeNormPower.inv (h : HasAbsUpToSomeNormPower q c f) :
    HasAbsUpToSomeNormPower q c⁻¹ f⁻¹ := by
  obtain ⟨k, C, hc⟩ := h
  exact ⟨-k, C⁻¹, fun i ↦ by simp [hc, zpow_neg, mul_comm]⟩

end ClassField
end

end ModulusNormPowers
