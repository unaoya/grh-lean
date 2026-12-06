module

public import AutomorphicTheory.ThetaLift.Chains.LiftChains

/-!
# Moving powers of an endomorphism through a theta chain

## Relation to the literature

Source: new.
-/

open AutomorphicForm MatrixAlgebra NumberFields SchurModule UnitaryGroups

@[expose] public section


open Exchange

namespace ThetaLift

open NumberField Finset

variable {E : Type} [Field E] [CMType E]
  {n S : ℕ → Type} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
  [∀ j, AddCommGroup (S j)] [∀ j, Module ℂ (S j)]
  {κ : InfinitePlace E → ℕ → ℕ} {e : ℕ → InfinitePlace E → ℤ}
  {K : (j : ℕ) → Subgroup (Gf E (n j))} [∀ j, IsLevel (K j)]
  (k : ∀ j, Kernel (n j) (n (j + 1)) κ (e j) (e (j + 1)) (K j) (S j))

/-- If each replacement datum moves one copy of `Y` to the input of the original chain,
replacing the first `j` data moves the power `Y ^ j` to that input. -/
theorem chain_eq_chain_endPow_of_step
    {R V : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    (Y : Module.End R V) (f : V → AlgForm (n 0) κ (e 0)) {Φ Φ' : ∀ j, S j}
    (h_move : ∀ j v, (k j).lift (Φ' j) (chain k Φ j (f v)) =
      chain k Φ (j + 1) (f (Y v))) (j : ℕ) (v : V) :
    chain k Φ' j (f v) = chain k Φ j (f ((Y ^ j) v)) := by
  induction j with
  | zero => simp [chain, compUpTo]
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ← h_move j, ← ih]
    rfl

omit [∀ j : ℕ, IsLevel (K j)] in
/-- AdmissibleData endomorphisms commuting with the level actions preserve joint invariance. -/
lemma IsJointlyInvariant.map_commuting {M : Type*} [AddCommGroup M] [Module ℂ M]
    {X : Type*} {m : ℕ} {s : Finset X}
    {L : X → (WeylIndex (n m) κ → ℂ) →ₗ[ℂ] M} {Φ : X → ∀ j, S j}
    (h_inv : IsJointlyInvariant k m s L Φ)
    (t : ∀ j, Module.End ℂ (S j))
    (h_comm : ∀ j, ∀ x ∈ s, ∀ (a : K j) (b : K (j + 1)),
      (k j).ω (a, b) (t j (Φ x j)) = t j ((k j).ω (a, b) (Φ x j))) :
    IsJointlyInvariant k m s L (fun x j ↦ t j (Φ x j)) := by
  intro a ha β
  simpa +contextual [*] using h_inv a ha (β ∘ₗ TensorChain.map t m)

end ThetaLift

end
