module

public import AutomorphicTheory.ThetaLift.Chains.LiftChains

/-!
# Class sums for two paired chains of theta lifts

Joint invariance in both sets of variables permits summation over double
cosets for each chain. The number of summands is the product of the two
sets of class counts.

## Relation to the literature

Source: undetermined.
-/

open AutomorphicForm Finset MatrixAlgebra NumberField NumberFields Pointwise SchurModule
  UnitaryGroups Weil

@[expose] public section


open Exchange

noncomputable section

namespace ThetaLift

open TensorChain

variable {E : Type} [Field E] [CMType E] [WeilData E]
  {n S : Bool → ℕ → Type} [∀ b j, Fintype (n b j)] [∀ b j, DecidableEq (n b j)]
  [∀ b j, AddCommGroup (S b j)] [∀ b j, Module ℂ (S b j)]
  {κ : Bool → InfinitePlace E → ℕ → ℕ}
  {e : Bool → ℕ → InfinitePlace E → ℤ}
  {K : (b : Bool) → (j : ℕ) → Subgroup (Gf E (n b j))} [∀ b j, IsLevel (K b j)]

/-- If the two chains are jointly invariant under moves on either half, summing
the pairings of their values multiplies the set of reached pairings by the
product of the class counts along the two chains. -/
theorem sum_pairing_chain_mem_nsmul {X : Type*} {w : Finset X} {m : ℕ}
    {k : (b : Bool) → (j : ℕ) →
      Kernel (n b j) (n b (j + 1)) (κ b) (e b j) (e b (j + 1)) (K b j) (S b j)}
    {Φ : (b : Bool) → X → (j : ℕ) → S b j}
    {φ : (b : Bool) → AlgForm (n b 0) (κ b) (e b 0)}
    {c : X → ℂ} {p : (b : Bool) → Gf E (n b m)}
    {pair : (WeylIndex (n false m) (κ false) → ℂ) →ₗ[ℂ]
      (WeylIndex (n true m) (κ true) → ℂ) →ₗ[ℂ] ℂ}
    (h_left : ∀ β : TensorChain (S true) m →ₗ[ℂ] WeylIndex (n true m) (κ true) → ℂ,
      IsJointlyInvariant (k false) m w
        (fun x ↦ c x • pair.flip (β (pure (Φ true x) m))) (Φ false))
    (h_right : ∀ β : TensorChain (S false) m →ₗ[ℂ] WeylIndex (n false m) (κ false) → ℂ,
      IsJointlyInvariant (k true) m w
        (fun x ↦ c x • pair (β (pure (Φ false x) m))) (Φ true))
    (h_free : ∀ b j, j < m → ∀ g : Gf E (n b j), classAut stdRatPoints (K b j) g = ⊥)
    (h_level : ∀ b, φ b ∈ levelSpace (algFormRep (κ b) (e b 0)) (K b 0))
    (reached : (b : Bool) → (j : ℕ) → Gf E (n b j) → (WeylIndex (n b j) (κ b) → ℂ) → Prop)
    (h_step : ∀ b x, x ∈ w → ∀ j < m, ∀ (g : Gf E (n b j)) (g' : Gf E (n b (j + 1)))
      (v : WeylIndex (n b j) (κ b) → ℂ),
      reached b j g v →
        reached b (j + 1) g' ((k b j).jetMap ((k b j).ω (g, g') (Φ b x j)) v))
    (h_start : ∀ b g, reached b 0 g ((φ b).val g))
    {A : Set ℂ}
    (h_sum : ∀ β : (b : Bool) → TensorChain (S b) m →ₗ[ℂ] WeylIndex (n b m) (κ b) → ℂ,
      (∀ b, ∀ x ∈ w, reached b m (p b) (β b (pure (Φ b x) m))) →
      ∑ x ∈ w, c x * pair (β false (pure (Φ false x) m)) (β true (pure (Φ true x) m)) ∈ A) :
    ∑ x ∈ w, c x * pair ((chain (k false) (Φ false x) m (φ false)).val (p false))
      ((chain (k true) (Φ true x) m (φ true)).val (p true)) ∈
      (∏ j ∈ range m, Nat.card (StdClasses (K false j))) •
        (∏ j ∈ range m, Nat.card (StdClasses (K true j))) • A := by
  let value (b : Bool) (x : X) := (chain (k b) (Φ b x) m (φ b)).val (p b)
  let βright := tensorChainEvaluation (k true) m (φ true) (p true)
  have h_eval (x : X) : value true x = βright (pure (Φ true x) m) :=
    tensorChainEvaluation_spec (k true) m (φ true) (p true) (Φ true x)
  have h_inv_left : IsJointlyInvariant (k false) m w
      (fun x ↦ c x • pair.flip (value true x)) (Φ false) := by
    simpa only [h_eval] using h_left βright
  refine h_inv_left.sum_chain_mem_nsmul (k false) (h_free false) (h_level false)
    (reached false) (h_step false) (h_start false) ?_
  intro βleft vleft hβleft
  refine (h_right βleft).sum_chain_mem_nsmul (k true) (h_free true) (h_level true)
    (reached true) (h_step true) (h_start true) (p := p true) (A := A) ?_
  intro β vright hβ
  refine h_sum (fun b ↦ b.rec βleft β) ?_
  intro b
  cases b
  · exact hβleft
  · exact hβ

end ThetaLift

end
