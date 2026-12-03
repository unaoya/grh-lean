module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Analysis.Complex.Basic

/-!
# Weighted sums of representatives for successive cuts

Each coordinate is summed over a finite set of representatives and weighted by
the inverse of its multiplicity. A permutation preserving the weights preserves the sum.

## Relation to the literature

Source: undetermined.
-/

@[expose] public section

noncomputable section

namespace ThetaLift.Seesaw

open Finset Function MulAction

variable {Q : ℕ → Type*} {M M' : Type*}
  [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']

/-- Sum over one coordinate, weighting each representative by its inverse multiplicity. -/
def weightedCutSumAt (k : ℕ) (points : Finset (Q k)) (multiplicity : Q k → ℕ)
    (S : (∀ i, Q i) → M) (q : ∀ i, Q i) : M :=
  ∑ x ∈ points, (multiplicity x : ℂ)⁻¹ • S (update q k x)

variable {m : ℕ} (base : ∀ i, Q i)
  (points : ∀ i, i < m → Finset (Q i)) (multiplicity : ∀ i, i < m → Q i → ℕ)

/-- Perform the weighted sums in the first `k` coordinates, with the other
coordinates fixed at their entries in `base`. -/
def weightedCutSum : (k : ℕ) → k ≤ m → ((∀ i, Q i) → M) → M
  | 0, _, S => S base
  | k + 1, hk, S => weightedCutSum k (Nat.le_of_succ_le hk)
      (weightedCutSumAt k (points k hk) (multiplicity k hk) S)

/-- A linear map commutes with the weighted sums of representatives. -/
theorem map_weightedCutSum (L : M →ₗ[ℂ] M') (k : ℕ) (hk : k ≤ m)
    (S : (∀ i, Q i) → M) :
    L (weightedCutSum base points multiplicity k hk S) =
      weightedCutSum base points multiplicity k hk (L ∘ S) := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    simp only [weightedCutSum, ih]
    congr 1
    funext q
    simp [weightedCutSumAt, map_sum, map_smul]

/-- A change of representatives in the summed coordinate preserves the sum if
it permutes the cut and preserves its multiplicities. -/
theorem weightedCutSumAt_comp_smul {G : ℕ → Type*} [∀ i, Group (G i)]
    [∀ i, MulAction (G i) (Q i)] (k : ℕ)
    (T : Finset (Q k)) (μ : Q k → ℕ) (S : (∀ i, Q i) → M) (g : ∀ i, G i)
    (h_mem : ∀ x, g k • x ∈ T ↔ x ∈ T) (h_mult : ∀ x ∈ T, μ (g k • x) = μ x)
    (q : ∀ i, Q i) :
    weightedCutSumAt k T μ (fun c ↦ S fun i ↦ g i • c i) q =
      weightedCutSumAt k T μ S (fun i ↦ update g k 1 i • q i) := by
  refine sum_equiv (toPerm (g k)) (fun x ↦ (h_mem x).symm) fun x hx ↦ ?_
  have h_update : (fun i ↦ g i • update q k x i) =
      update (fun i ↦ update g k 1 i • q i) k (g k • x) := by
    ext i
    obtain rfl | hi := eq_or_ne i k <;> simp [*]
  simp only [toPerm_apply, h_update, h_mult x hx]

/-- Translations in the first `k` coordinates leave the weighted sum invariant
if they preserve each finite cut and its multiplicities. -/
theorem weightedCutSum_comp_smul {G : ℕ → Type*} [∀ i, Group (G i)]
    [∀ i, MulAction (G i) (Q i)] (k : ℕ) (hk : k ≤ m)
    (S : (∀ i, Q i) → M) (g : ∀ i, G i)
    (h_mem : ∀ i (hi : i < k) x, g i • x ∈ points i (hi.trans_le hk) ↔
      x ∈ points i (hi.trans_le hk))
    (h_mult : ∀ i (hi : i < k) x, x ∈ points i (hi.trans_le hk) →
      multiplicity i (hi.trans_le hk) (g i • x) = multiplicity i (hi.trans_le hk) x)
    (h_high : ∀ i, k ≤ i → g i = 1) :
    weightedCutSum base points multiplicity k hk (fun c ↦ S fun i ↦ g i • c i) =
      weightedCutSum base points multiplicity k hk S := by
  induction k generalizing S g with
  | zero => simp [weightedCutSum, h_high]
  | succ k ih =>
    rw [weightedCutSum, weightedCutSum,
      funext (weightedCutSumAt_comp_smul k (points k hk) (multiplicity k hk) S g
        (h_mem k k.lt_succ_self) (h_mult k k.lt_succ_self))]
    have h_high' (i : ℕ) (hi : k ≤ i) : update g k 1 i = 1 := by
      obtain rfl | hi' := hi.eq_or_lt
      · simp
      · simpa [hi'.ne'] using h_high i hi'
    exact ih (Nat.le_of_succ_le hk) _ _ (fun i hi ↦ by simpa [hi.ne] using h_mem i (hi.trans k.lt_succ_self))
      (fun i hi ↦ by simpa [hi.ne] using h_mult i (hi.trans k.lt_succ_self)) h_high'

/-- A linear endomorphism fixes the weighted sum if its action on each summand
is an action on the coordinates that preserves the cuts and multiplicities. -/
theorem map_weightedCutSum_eq_of_equivariant {G : ℕ → Type*} [∀ i, Group (G i)]
    [∀ i, MulAction (G i) (Q i)] (k : ℕ) (hk : k ≤ m)
    (S : (∀ i, Q i) → M) (L : M →ₗ[ℂ] M) (g : ∀ i, G i)
    (hMem : ∀ i (hi : i < k) x, g i • x ∈ points i (hi.trans_le hk) ↔
      x ∈ points i (hi.trans_le hk))
    (hMult : ∀ i (hi : i < k) x, x ∈ points i (hi.trans_le hk) →
      multiplicity i (hi.trans_le hk) (g i • x) = multiplicity i (hi.trans_le hk) x)
    (hHigh : ∀ i, k ≤ i → g i = 1)
    (hAction : ∀ c, L (S c) = S (fun i ↦ g i • c i)) :
    L (weightedCutSum base points multiplicity k hk S) =
      weightedCutSum base points multiplicity k hk S := by
  rw [map_weightedCutSum]
  have action : L ∘ S = (fun c ↦ S fun i ↦ g i • c i) := funext hAction
  rw [action]
  exact weightedCutSum_comp_smul base points multiplicity k hk S g hMem hMult hHigh

end ThetaLift.Seesaw
