module

public import AutomorphicTheory.ThetaLift.Chains.LiftChains
public import AutomorphicTheory.ThetaLift.Kernels.KernelGauge

/-!
# p-adic gauge of a weighted chain of theta lifts

The free-level class expansion is a finite sum. The ultrametric inequality gives
the gauge bound by the product of the bounds for the kernels.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm MatrixAlgebra NumberFields SchurModule UnitaryGroups Weil

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift

open Finset Real

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n S : ℕ → Type} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
  [∀ j, AddCommGroup (S j)] [∀ j, Module ℂ (S j)]
  {κ : NumberField.InfinitePlace E → ℕ → ℕ}
  {e : ℕ → NumberField.InfinitePlace E → ℤ}
  {K : ∀ j, Subgroup (Gf E (n j))} [∀ j, IsLevel (K j)]
  (k : ∀ j, Kernel (n j) (n (j + 1)) κ (e j) (e (j + 1)) (K j) (S j))
  {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- At free levels, an integral and jointly invariant weighted sum of theta chains
has gauge at most `p ^ ∑ j < m, r j` at `d m` if each kernel raises the bound by
`p ^ r j` and the input form has gauge at most one at `d 0`. -/
lemma gaugeLe_weightedChainSum {X : Type*} {m : ℕ} {Ψ : X →₀ ℂ} {Φ : X → ∀ j, S j}
    (h_free : ∀ j < m, ∀ g : Gf E (n j), classAut stdRatPoints (K j) g = ⊥)
    (h_inv : IsJointlyInvariant k m Ψ.support (fun x ↦ Ψ x • LinearMap.id) Φ)
    (h_int : ∀ x ∈ Ψ.support, ‖ιₚ (Ψ x)‖ ≤ 1)
    (d : ∀ j, Gf E (n j)) {r : ℕ → ℝ}
    (h_raise : ∀ x ∈ Ψ.support, ∀ j < m,
      Φ x j ∈ (k j).raises (d j) (d (j + 1)) (p ^ r j))
    {φ : AlgForm (n 0) κ (e 0)} (h_level : φ ∈ levelSpace (algFormRep κ (e 0)) (K 0))
    (hφ : GaugeLe (d 0) 1 φ) :
    GaugeLe (d m) (p ^ ∑ j ∈ range m, r j) (weightedChainSum k Ψ Φ m φ) := by
  intro h
  obtain ⟨g, rfl⟩ : ∃ g : ∀ j, Gf E (n j), g m = h := ⟨Pi.mulSingle m h, by simp⟩
  have h_sum : (weightedChainSum k Ψ Φ m φ).val (g m) =
      ∑ c : ∀ j : Fin m, StdClasses (K j), ∑ x ∈ Ψ.support,
        Ψ x • kernelProduct k (Φ x) φ (classPoints c g) m := by
    simpa [weightedChainSum, Finsupp.sum] using h_inv.sum_chain_eq_sum_kernelProduct k h_free h_level g
  rw [h_sum]
  refine weylGauge_sum_le _ (by positivity) fun c _ ↦
    weylGauge_sum_le _ (by positivity) fun x hx ↦ ?_
  have h_term : weylGauge κ (e m) (g m * d m)
      (kernelProduct k (Φ x) φ (classPoints c g) m) ≤
      (∏ j ∈ range m, max ((p : ℝ) ^ r j) 0) * 1 := by
    simpa only [classPoints_of_le c g le_rfl] using apply_kernelProduct_le_prod_mul k
      (fun j g ↦ weylGauge κ (e j) (g * d j)) (by simp) (h_raise x hx) hφ (classPoints c g)
  grw [weylGauge_smul, h_term, h_int x hx]
  simp [rpow_nonneg, rpow_sum_of_pos, NeZero.pos]

end ThetaLift

end
