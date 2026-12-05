module

public import AutomorphicTheory.AutomorphicForm.General.GaugeBounds
import AutomorphicTheory.ThetaLift.Chains.ChainGauge
import AutomorphicTheory.ThetaLift.Chains.EndomorphismTransport
public import New.ThetaLift.UpperRow.ChainValuation
public import New.UpperBound.Divisibility.StandardLiftValuation

/-!
# Gauge bounds for the restricted chain of lifts
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open Module Finset Submodule Real

namespace CyclotomicTower.Parameters

/-- A standard datum at scale `star δ * P.jetScale s) preserves the gauge bound when
the rational prime does not divide the quadratic prime parameter. -/
lemma mem_raises_one_of_standardData_of_prime_ne
    (P : Parameters) {s p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {κ : P.Φ s → ℕ → ℕ} {e ea eb : P.Φ s → ℤ}
    {K : Subgroup (Gf (P.E s) n)} {a b : AutChar (P.E s)}
    {χ χ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    {ha : a.HasWeight ea χ} {hb : b.HasWeight eb χ'} {hκ : IsLiftWeight n n' κ eb e}
    {v : ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')).finitePart}
    {δ : NumberField.RingOfIntegers P.K} (hδ : δ ≠ 0) (hd : p ≠ P.d)
    (hv : v.val ∈ standardData ((stdSpace (P.E s) n).hom (stdSpace (P.E s) n')) δ) :
    v ∈ (thetaKernel hκ (star (δ : ℂ) * P.jetScale s) ha hb K).raises 1 1 1 := by
  have h_norm_d : ‖(P.d : PadicComplex p)‖ = 1 :=
    ((p.coprime_primes hp.1 P.d_prime).2 hd).norm_natCast_eq_one _
  have h_ratio : ‖ιₚ (star (δ : ℂ))‖ / ‖ιₚ (star (δ : ℂ) * P.d)‖ = 1 := by
    simp [h_norm_d, hδ]
  simpa only [h_ratio, one_pow] using
    (P.mem_raises_of_standardData (ha := ha) (hb := hb) (hκ := hκ) (K := K)
      (c := star (δ : ℂ)) hδ hv)

end CyclotomicTower.Parameters

namespace ThetaLift

/-- With all height-one columns retained, the comparison of the diagrams bounds the
gauge of the chain by the collision and comparison losses less the gain. -/
lemma gaugeLe_weightedChainSum_of_empty_diagram_comparison
    {P : Parameters} {s p m k a : ℕ} [Fact p.Prime] [PadicPlace p]
    {n S : ℕ → Type} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
    [∀ j, AddCommGroup (S j)] [∀ j, Module ℂ (S j)]
    {columns : P.Φ s → ℕ → ℕ} {e : ℕ → P.Φ s → ℤ}
    {K : ∀ j, Subgroup (Gf (P.E s) (n j))} [∀ j, IsLevel (K j)]
    (ker : ∀ j, Kernel (n j) (n (j + 1)) columns (e j) (e (j + 1)) (K j) (S j))
    {X : Type*} {Ψ : X →₀ ℂ} {datum : X → ∀ j, S j}
    (rank : ℕ → ℕ) (W : P.Φ s → ℕ) (A : Finset (P.Φ s)) (x₁ ε : ℝ)
    (hm : (m : ℝ) ≠ 0) (hp_small : (p : ℝ) < x₁) (h_nonsplit : chiK P.d p ≠ 1) (hε : 0 ≤ ε)
    (h_diagram : ∀ j < m, DiagramWeightBounds columns W A (rank j) k a x₁ ε)
    (h_free : ∀ j < m, ∀ g : Gf (P.E s) (n j), classAut stdRatPoints (K j) g = ⊥)
    (h_inv : IsJointlyInvariant ker m Ψ.support (fun x ↦ Ψ x • LinearMap.id) datum)
    (h_int : ∀ x ∈ Ψ.support, ‖ιₚ (Ψ x)‖ ≤ 1)
    (h_raise : ∀ x ∈ Ψ.support, ∀ j < m, datum x j ∈ (ker j).raises 1 1
      ((p : ℝ) ^ (-diagramDivisibilityAt P.d p (P.partner s p) columns (rank j) ∅)))
    {v : AlgForm (n 0) columns (e 0)} (h_level : v ∈ levelSpace (algFormRep columns (e 0)) (K 0))
    (hv : GaugeLe 1 1 v) :
    let partner (i : ℕ) := P.placeOfInt s (-p ^ i)
    GaugeLe 1 ((p : ℝ) ^ (m * collisionSum P.d p a A ∅ partner +
      diagramComparisonLossSum P.d p m rank columns (fun i ↦ Equiv.mulLeft (partner i)) ∅ x₁ ε -
      gainAtPrime P.d p m k a A partner W)) (weightedChainSum ker Ψ datum m v) := by
  have h_chain := gaugeLe_weightedChainSum ker
    (r := fun j ↦ -diagramDivisibilityAt P.d p (P.partner s p) columns (rank j) ∅)
    h_free h_inv h_int (fun _ ↦ 1) h_raise h_level hv
  refine h_chain.rpow_mono ?_
  simpa only [inter_empty, card_empty, Nat.cast_zero, mul_zero, zero_mul, sub_zero] using!
    sum_neg_diagramDivisibilityAt_le_comparison P.d p m k a rank columns W
      (fun i ↦ P.placeOfInt s (-p ^ i)) A ∅ x₁ ε hm hp_small h_nonsplit hε h_diagram

end ThetaLift

end
