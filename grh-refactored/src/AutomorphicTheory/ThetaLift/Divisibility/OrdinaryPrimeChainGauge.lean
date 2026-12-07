module

public import AutomorphicTheory.ThetaLift.Chains.ChainGauge
public import AutomorphicTheory.ThetaLift.Divisibility.RestrictedChainValuation
public import AutomorphicTheory.ThetaLift.Divisibility.PrimeLossTotals
public import AutomorphicTheory.ThetaLift.Kernels.NormalizedThetaKernel

/-! # Integral weighted chains and gauge bounds -/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ThetaLift

open Exchange

open Module Finset Submodule Real Matrix GeneralLinearGroup

namespace ThetaLift

/-- A weighted chain with free levels, jointly invariant data, and p-integral coefficients. -/
structure IsIntegralWeightedChain
    {E : Type} [Field E] [CMType E] [WeilData E]
    {n S : ℕ → Type} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
    [∀ j, AddCommGroup (S j)] [∀ j, Module ℂ (S j)]
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : ℕ → NumberField.InfinitePlace E → ℤ}
    {K : ∀ j, Subgroup (Gf E (n j))} [∀ j, IsLevel (K j)]
    (ker : ∀ j, Kernel (n j) (n (j + 1)) κ (e j) (e (j + 1)) (K j) (S j))
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {X : Type}
    (m : ℕ) (Ψ : X →₀ ℂ) (datum : X → ∀ j, S j) : Prop where
  /-- Each nonterminal level has trivial class stabilizers. -/
  free : ∀ j < m, ∀ g : Gf E (n j), classAut stdRatPoints (K j) g = ⊥
  /-- The coefficients and data are jointly invariant under the intermediate levels. -/
  invariant : IsJointlyInvariant ker m Ψ.support (fun x ↦ Ψ x • LinearMap.id) datum
  /-- The p-adic norm of each coefficient in the support is at most one. -/
  coeffIntegral : ∀ x ∈ Ψ.support, ‖ιₚ (Ψ x)‖ ≤ 1

section StandardChain

variable {P : Parameters} {s p m : ℕ} [Fact p.Prime] [PadicPlace p]
  {n : ℕ → Type} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
  {κ : P.Φ s → ℕ → ℕ} {e η : ℕ → P.Φ s → ℤ}
  {K : ∀ j, Subgroup (Gf (P.E s) (n j))} [∀ j, IsLevel (K j)]
  {α β : ℕ → AutChar (P.E s)}
  {χ ψ : ℕ → (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
  (hκ : ∀ j, IsLiftWeight (n j) (n (j + 1)) κ (η j) (e j))
  (ha : ∀ j, (α j).HasWeight (e (j + 1)) (χ j))
  (hb : ∀ j, (β j).HasWeight (η j) (ψ j))
  {X : Type} {Ψ : X →₀ ℂ}
  {datum : X → ∀ j, ((stdSpace (P.E s) (n j)).hom
    (stdSpace (P.E s) (n (j + 1)))).finitePart}

local notation "kernels" =>
  fun c j ↦ P.normalizedThetaKernel (hκ j) c (ha j) (hb j) (K j)

/-- At `p ≠ d`, the weighted chain with standard data at `δ` and scale
`star δ * jetScale` preserves the gauge bound `1` at the identity. -/
lemma gaugeLe_weightedChainSum_of_standardData_of_prime_ne
    {δ : NumberField.RingOfIntegers P.K} (hδ : δ ≠ 0) (hd : p ≠ P.d)
    (h_chain : IsIntegralWeightedChain (p := p) (kernels (star (δ : ℂ))) m Ψ datum)
    (h_standard : ∀ x ∈ Ψ.support, ∀ j < m, (datum x j).val ∈
      Parameters.standardData ((stdSpace (P.E s) (n j)).hom
        (stdSpace (P.E s) (n (j + 1)))) δ)
    {v : AlgForm (n 0) κ (e 0)} (h_level : v ∈ levelSpace (algFormRep κ (e 0)) (K 0))
    (hv : GaugeLe (p := p) 1 1 v) :
    GaugeLe 1 1 (weightedChainSum (kernels (star (δ : ℂ))) Ψ datum m v) := by
  simpa only [sum_const_zero, rpow_zero] using
    (gaugeLe_weightedChainSum (kernels (star (δ : ℂ))) (r := fun _ ↦ 0)
      h_chain.free h_chain.invariant h_chain.coeffIntegral (fun _ ↦ 1)
      (fun x hx j hj ↦ by
        simpa only [rpow_zero] using
          P.mem_raises_one_of_standardData_of_prime_ne hδ hd (h_standard x hx j hj))
      h_level hv)

end StandardChain

section StandardChain

variable {P : Parameters} {s p m : ℕ} [Fact p.Prime] [PadicPlace p]
  {n : ℕ → Type} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
  {κ : P.Φ s → ℕ → ℕ} {e η : ℕ → P.Φ s → ℤ}
  {K : ∀ j, Subgroup (Gf (P.E s) (n j))} [∀ j, IsLevel (K j)]
  {α β : ℕ → AutChar (P.E s)}
  {χ ψ : ℕ → (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
  (hκ : ∀ j, IsLiftWeight (n j) (n (j + 1)) κ (η j) (e j))
  (ha : ∀ j, (α j).HasWeight (e (j + 1)) (χ j))
  (hb : ∀ j, (β j).HasWeight (η j) (ψ j))
  {X : Type} {Ψ : X →₀ ℂ}
  {datum : X → ∀ j, ((stdSpace (P.E s) (n j)).hom
    (stdSpace (P.E s) (n (j + 1)))).finitePart}

local notation "kernels" =>
  fun c j ↦ P.normalizedThetaKernel (hκ j) c (ha j) (hb j) (K j)

/-- At a small nonsplit prime, standard data at `1` give the gauge bound
`p ^ (collision loss + diagram comparison loss - gain)`. -/
lemma gaugeLe_weightedChainSum_of_standardData_of_nonsplit
    {k a : ℕ} (W : P.Φ s → ℕ) (A : Finset (P.Φ s)) {x₁ ε : ℝ}
    (hm : (m : ℝ) ≠ 0) (hp_small : IsSmallNonsplit P.d x₁ p)
    (hε : 0 ≤ ε)
    (h_diagram : ∀ j < m, DiagramWeightBounds κ W A (Fintype.card (n (j + 1))) k a x₁ ε)
    {c : ℂ} (hc : ‖ιₚ c‖ ≤ 1)
    (h_chain : IsIntegralWeightedChain (p := p) (kernels c) m Ψ datum)
    (h_standard : ∀ x ∈ Ψ.support, ∀ j < m, (datum x j).val ∈
      Parameters.standardData ((stdSpace (P.E s) (n j)).hom
        (stdSpace (P.E s) (n (j + 1)))) 1)
    {v : AlgForm (n 0) κ (e 0)} (h_level : v ∈ levelSpace (algFormRep κ (e 0)) (K 0))
    (hv : GaugeLe (p := p) 1 1 v) :
    let partner (i : ℕ) := P.placeOfInt s (-p ^ i)
    let loss := ThetaLift.ordinaryPrimeLoss P.d p m (fun j ↦ Fintype.card (n (j + 1))) κ
      (fun i ↦ Equiv.mulLeft (partner i)) x₁ ε (m * collisionSum P.d p a A ∅ partner)
    GaugeLe 1 ((p : ℝ) ^ (loss - gainAtPrime P.d p m k a A partner W))
      (weightedChainSum (kernels c) Ψ datum m v) := by
  exact gaugeLe_weightedChainSum_of_empty_diagram_comparison (kernels c)
    (fun j ↦ Fintype.card (n (j + 1))) W A x₁ ε hm hp_small hε h_diagram
    h_chain.free h_chain.invariant h_chain.coeffIntegral
    (fun x hx j hj ↦ by
      simpa only [diagramDivisibilityAt, eraseHeightOne_empty, sub_self, mul_zero, add_zero] using
        (CyclotomicTower.Parameters.mem_raises_predictedDivisibility_factorialLoss
          (ha := ha j) (hb := hb j) (hκ := hκ j) (K := K j) hp_small.2 hc (h_standard x hx j hj)))
    h_level hv

end StandardChain

end ThetaLift
