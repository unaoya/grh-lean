module

import AutomorphicTheory.AutomorphicForm.General.GaugeBounds
public import New.UpperBound.Divisibility.LevelPrime.LevelPrimeLiftValuation
import AutomorphicTheory.ThetaLift.Chains.ChainGauge
public import AutomorphicTheory.ThetaLift.Chains.EndomorphismTransport

/-!
# Divisibility of the composite lift at the level prime
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

namespace ThetaLift

open Finset Real

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n S : ℕ → Type} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
  [∀ j, AddCommGroup (S j)] [∀ j, Module ℂ (S j)]
  {κ : NumberField.InfinitePlace E → ℕ → ℕ}
  {e : ℕ → NumberField.InfinitePlace E → ℤ}
  {K : ∀ j, Subgroup (Gf E (n j))} [∀ j, IsLevel (K j)]
  (k : ∀ j, Kernel (n j) (n (j + 1)) κ (e j) (e (j + 1)) (K j) (S j))
  {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]

/-- Transfer a paired tensor sum to a chain with commuting changes of datum, then bound
its terminal gauge using the scalar and the bounds for individual lifts. -/
lemma gaugeLe_pairedTensorLift_sum_of_commuting {X : Type*} {m pairs : ℕ}
    (h_length : m = 2 * pairs) (Ψ : X →₀ ℂ)
    (z : X → TensorChain (fun i ↦ TensorProduct ℂ (S (2 * i)) (S (2 * i + 1))) pairs)
    (datum : X → ∀ j, S j) (op : ∀ j, Module.End ℂ (S j))
    (d : ∀ j, Gf E (n j)) {φ ψ : AlgForm (n 0) κ (e 0)}
    {c : ℂ} {cLoss : ℝ} {r : ℕ → ℝ}
    (h_term : ∀ x ∈ Ψ.support,
      pairedTensorLift k pairs φ (z x) = c • chain k (fun j ↦ op j (datum x j)) (2 * pairs) ψ)
    (h_free : ∀ j < m, ∀ g : Gf E (n j), classAut stdRatPoints (K j) g = ⊥)
    (h_inv : IsJointlyInvariant k m Ψ.support (fun x ↦ Ψ x • LinearMap.id) datum)
    (h_comm : ∀ j, ∀ x ∈ Ψ.support, ∀ (a : K j) (b : K (j + 1)),
      (k j).ω (a, b) (op j (datum x j)) = op j ((k j).ω (a, b) (datum x j)))
    (h_int : ∀ x ∈ Ψ.support, ‖ιₚ (Ψ x)‖ ≤ 1)
    (h_raise : ∀ x ∈ Ψ.support, ∀ j < m,
      op j (datum x j) ∈ (k j).raises (d j) (d (j + 1)) (p ^ r j))
    (h_level : ψ ∈ levelSpace (algFormRep κ (e 0)) (K 0))
    (hψ : GaugeLe (d 0) 1 ψ) (h_c : ‖ιₚ c‖ ≤ (p : ℝ) ^ cLoss) :
    GaugeLe (κ := κ) (e := e m) (d m) ((p : ℝ) ^ (cLoss + ∑ j ∈ range m, r j))
      (cast (congrArg (fun j : ℕ ↦ ↥(AlgForm (E := E) (n j) κ (e j))) h_length.symm)
        (pairedTensorLift k pairs φ (Ψ.sum fun x a ↦ a • z x))) := by
  subst m
  let transferred (x : X) (j : ℕ) := op j (datum x j)
  have h_sum : pairedTensorLift k pairs φ (Ψ.sum fun x a ↦ a • z x) =
      c • weightedChainSum k Ψ transferred (2 * pairs) ψ := by
    simp +contextual only [weightedChainSum, Finsupp.sum, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_comm c, h_term, transferred]
  have h_direct := gaugeLe_weightedChainSum k h_free
    (h_inv.map_commuting k op h_comm) h_int d h_raise h_level hψ
  rw [h_sum]
  intro g
  refine ((h_direct.smul c) g).trans ?_
  rw [rpow_add (Nat.cast_pos.2 hp.1.pos)]
  exact mul_le_mul_of_nonneg_right h_c (by positivity)

end ThetaLift

end
