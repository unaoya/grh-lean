module

public import Foundations.PowerSeries.General.Algebra.AbsIntegrallyClosedLocalInstances
public import AutomorphicTheory.ThetaFunction.JetEstimates.Divisibility.CongruenceCover
public import Foundations.LinearAlgebra.NumberTheory.General.ValuationRingRowOperations

/-!
# The change of directions

This file gives matrices over the integers of `ℂ_p`, one for each place and height, that change
given directions. For a divisor `π` of `p`, the pairings `∑ β_a ^ p ^ e * β'_a` of new directions at
a place and at its partner become divisible by `π`, apart from the exempt pairs of heights, which
involve a marked place. The valuations of the determinants, one for each column, add up to at most
the deduction: `v(π)` times the sum of the numbers `ThetaFunction.columnBoxOverlapBound`.

## Main definitions and results

* `ThetaFunction.columnBoxOverlapBound`: the term of the deduction for a place, a partner and an exponent `e`.
* `ThetaFunction.CongruenceChoice`, `ThetaFunction.coveringCongruenceChoice`: which congruences are
  imposed for a place and a partner; a choice of cost `ThetaFunction.columnBoxOverlapBound` covers the pairs of
  heights that are not exempt (`ThetaFunction.IsExemptPair`).
* `ThetaFunction.directionRowCombination`, `ThetaFunction.exists_congruenceDirectionInputs`: integral changes of direction at each place
  and height that make the pairings that are not exempt divisible by `π`, and whose determinants
  cost at most the deduction.

Notions from other files:
* `PadicComplexInt p`: the integers of `ℂ_p`.
-/

/-!
## Changing the directions

Finitely many congruences on the rows of one matrix are met by elimination, at the price of the
product of the moduli.
-/

open FormalSeries MatrixAlgebra NumberFields ThetaFunction

@[expose] public section


section NullFrames

open Finset Matrix

/-- Coordinate `a` of the new direction `k` for the place `τ` and the height `h`: the combination
`∑ k' : Fin h, g τ h k k' * y τ a k'` of the given directions `y τ · k'`.
The former name `newDirection` emphasized that these are the directions obtained after changing rows. -/
def ThetaFunction.directionRowCombination {Φ n R : Type*} [CommRing R] (g : Φ → ∀ h : ℕ, Matrix (Fin h) (Fin h) R)
    (y : Φ → n → ℕ → R) (τ : Φ) (h : ℕ) (k : Fin h) (a : n) : R :=
  g τ h k ⬝ᵥ fun k' : Fin h ↦ y τ a k'

/-- The form for one congruence on the rows of height `h`. For `none`, pair with the
chosen roots of the partner's first direction on the source side, or with the
`p ^ e`-th powers of the source's first direction on the partner side. For `some l`,
use the coordinate vector `Pi.single l 1`. -/
noncomputable def ThetaFunction.directionCongruenceForm {p : ℕ} [Fact p.Prime] {Φ n : Type*} [Fintype n]
    (pr : ℕ → Φ → Φ) (S : Finset ℕ) (root : ℕ → PadicComplexInt p → PadicComplexInt p)
    (y : Φ → n → ℕ → PadicComplexInt p) (τ : Φ) (h : ℕ) :
    S × Φ × PairingSide × Option (Fin h) → Fin h → PadicComplexInt p
  | (e, σ, .source, none) => fun k ↦ ∑ a : n, root e (y (pr e σ) a 0) * y τ a k
  | (e, σ, .partner, none) => fun k ↦ ∑ a : n, y σ a 0 ^ p ^ (e : ℕ) * y τ a k
  | (_, _, _, some l) => Pi.single l 1

/-- Choose `p ^ e`-th roots and list each congruence index once at every height.
The row operations make the nonexempt pairings divisible by `π`. The product of the
determinant norms, each taken with multiplicity `κ τ h` for `h < N`, is at least
`‖π‖` raised to the sum of `columnBoxOverlapBound` over the exponents in `S` and the places. -/
lemma ThetaFunction.directionRowOperations_congruence_spec {p : ℕ} [Fact p.Prime] {Φ n : Type}
    [Fintype Φ] [DecidableEq Φ] [Fintype n] {π : PadicComplexInt p} (hπ : π ∣ p)
    (pr : ℕ → Φ → Φ) (S : Finset ℕ) (N : ℕ)
    (κ : Φ → ℕ → ℕ) (marked : Finset Φ) (y : Φ → n → ℕ → PadicComplexInt p)
    (root : ℕ → PadicComplexInt p → PadicComplexInt p) (h_root : ∀ e x, root e x ^ p ^ e = x)
    (indices : ∀ h : ℕ, List (S × Φ × PairingSide × Option (Fin h)))
    (h_nodup : ∀ h, (indices h).Nodup) (h_all : ∀ h, (indices h).toFinset = univ) :
    let c e τ := coveringCongruenceChoice p κ N marked τ (pr e τ) e
    let g (τ : Φ) (h : ℕ) := directionRowOperations (indices h)
      (directionCongruenceForm pr S root y τ h)
      (congruenceModulus pr S (fun e ↦ root e π) c τ h)
    (∀ e ∈ S, ∀ (τ : Φ) (h : ℕ) (k : Fin h) (h' : ℕ) (k' : Fin h'),
        ¬IsExemptPair marked τ (pr e τ) h h' →
          π ∣ ∑ a : n, directionRowCombination g y τ h k a ^ p ^ e * directionRowCombination g y (pr e τ) h' k' a) ∧
      ‖(π : ℂ_[p])‖ ^ ∑ e ∈ S, ∑ τ : Φ, columnBoxOverlapBound p κ N marked τ (pr e τ) e ≤
        ∏ τ : Φ, ∏ h : Fin N, ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h := by
  classical
  intro c g
  have cost_eq (e : ℕ) (σ : Φ) := (coveringCongruenceChoice_spec p κ N marked σ (pr e σ) e).1
  have cover (e : ℕ) (σ : Φ) := (coveringCongruenceChoice_spec p κ N marked σ (pr e σ) e).2
  let α (τ : Φ) (h : ℕ) : S × Φ × PairingSide × Option (Fin h) → PadicComplexInt p :=
    congruenceModulus pr S (fun e : ℕ ↦ root e π) c τ h
  let A (τ : Φ) (h : ℕ) := directionCongruenceForm pr S root y τ h
  have h_spec (τ : Φ) (h : ℕ) := directionRowOperations_spec (indices h) (A τ h) (α τ h)
  have det_dvd (τ : Φ) (h : ℕ) : (g τ h).det ∣ ∏ i, α τ h i := by
    classical
    rw [← h_all h, List.prod_toFinset _ (h_nodup h)]
    exact (h_spec τ h).1
  have row_dvd (τ : Φ) (h : ℕ) (i) (k : Fin h) : α τ h i ∣ (g τ h *ᵥ A τ h i) k :=
    (h_spec τ h).2 i (List.mem_toFinset.1 (by rw [h_all h]; exact mem_univ i)) k
  refine ⟨fun e he τ h k h' k' not_exempt ↦ ?_, ?_⟩
  · let β : n → PadicComplexInt p := directionRowCombination g y τ h k
    let β' : n → PadicComplexInt p := directionRowCombination g y (pr e τ) h' k'
    have source_dvd (form : Option (Fin h)) (h_imposed : (c e τ).imposes h .source form) :
        root e π ∣ g τ h k ⬝ᵥ A τ h (⟨e, he⟩, τ, .source, form) := by
      simpa [α, congruenceModulus, PairingSide.place, PairingSide.rootExponent, h_imposed,
        mulVec] using row_dvd τ h (⟨e, he⟩, τ, .source, form) k
    have partner_dvd (form : Option (Fin h')) (h_imposed : (c e τ).imposes h' .partner form) :
        π ∣ g (pr e τ) h' k' ⬝ᵥ A (pr e τ) h' (⟨e, he⟩, τ, .partner, form) := by
      have h_root_zero : root 0 π = π := by simpa using h_root 0 π
      simpa [α, congruenceModulus, PairingSide.place, PairingSide.rootExponent, h_imposed,
        h_root_zero, mulVec] using row_dvd (pr e τ) h' (⟨e, he⟩, τ, .partner, form) k'
    obtain ⟨h_imposed, rfl⟩ | h_imposed | ⟨h_imposed, rfl⟩ | h_imposed :=
      cover e τ h h' not_exempt
    · -- `β` is a multiple of the first direction at `τ`, and `π` divides its pairing with `β'`.
      have h_pair : π ∣ ∑ a, y τ a 0 ^ p ^ e * β' a := by
        simpa only [A, directionCongruenceForm, β', directionRowCombination, dotProduct_sum_mul] using partner_dvd none h_imposed
      have h_factor :
          (∑ a, directionRowCombination g y τ 1 k a ^ p ^ e * directionRowCombination g y (pr e τ) h' k' a) =
            g τ 1 k 0 ^ p ^ e * ∑ a, y τ a 0 ^ p ^ e * β' a := by
        simp [β', directionRowCombination, dotProduct, mul_pow, mul_sum, mul_assoc]
      rw [h_factor]
      exact h_pair.mul_left _
    · -- All entries of the row at the partner are divisible by `π`, hence so is `β'`.
      have h_entry (j : Fin h') : π ∣ g (pr e τ) h' k' j := by
        simpa [A, directionCongruenceForm] using partner_dvd (some j) h_imposed
      have h_direction (a : n) : π ∣ β' a := by
        simpa only [β', directionRowCombination, dotProduct] using dvd_sum fun j _ ↦ (h_entry j).mul_right _
      exact dvd_sum fun a _ ↦ (h_direction a).mul_left _
    · -- `β'` is a multiple of the first direction at the partner, and its pairing with `β` is
      -- divisible by `π` through one congruence modulo the root of `π`.
      have h_form : root e π ∣ ∑ a, root e (y (pr e τ) a 0) * β a := by
        simpa only [A, directionCongruenceForm, β, directionRowCombination, dotProduct_sum_mul] using source_dvd none h_imposed
      have h_pair : π ∣ ∑ a, β a ^ p ^ e * y (pr e τ) a 0 :=
        dvd_sum_pow_mul_of_root_dvd hπ (h_root e) h_form
      have h_factor :
          (∑ a, directionRowCombination g y τ h k a ^ p ^ e * directionRowCombination g y (pr e τ) 1 k' a) =
            g (pr e τ) 1 k' 0 * ∑ a, β a ^ p ^ e * y (pr e τ) a 0 := by
        simp [β, directionRowCombination, dotProduct, mul_sum, mul_left_comm]
      rw [h_factor]
      exact h_pair.mul_left _
    · -- All entries of the row at `τ` are divisible by the root of `π`, hence so is `β`.
      have h_entry (j : Fin h) : root e π ∣ g τ h k j := by
        simpa [A, directionCongruenceForm] using source_dvd (some j) h_imposed
      have h_direction (a : n) : root e π ∣ β a := by
        simpa only [β, directionRowCombination, dotProduct] using dvd_sum fun j _ ↦ (h_entry j).mul_right _
      have h_pow (a : n) : π ∣ β a ^ p ^ e := by
        simpa only [h_root] using pow_dvd_pow_of_dvd (h_direction a) (p ^ e)
      exact dvd_sum fun a _ ↦ (h_pow a).mul_right _
  · -- The cost: `det (g τ h)` divides the product of the moduli, whose norm is known.
    calc ‖π‖ ^ ∑ e ∈ S, ∑ τ : Φ, columnBoxOverlapBound p κ N marked τ (pr e τ) e
        = ∏ τ : Φ, ∏ h : Fin N, ‖∏ i, α τ h i‖ ^ κ τ h := by
          simp only [← cost_eq]
          exact norm_rpow_sum_cost_eq_prod_congruenceModulus pr S N κ (fun e : ℕ ↦ h_root e π) c
      _ ≤ ∏ τ : Φ, ∏ h : Fin N, ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h := by
        gcongr with τ _ h
        exact dvd_iff_norm_le.1 (det_dvd τ h)

/-- **Changing the directions.** Let `π` divide `p` in the integers `PadicComplexInt p` of `ℂ_p`, and let
`y τ a k'` be coordinate `a` of direction `k'` at the place `τ`. There are square matrices `g τ h`,
one for each place and height, such that the new directions `directionRowCombination g y τ h k a = ∑ k' : Fin
h, g τ h k k' * y τ a k'` have two properties. First, for `e ∈ S`, the pairing
`∑ a, β a ^ p ^ e * β' a` of a new direction `β` of height `h` at `τ` with a new direction `β'` of
height `h'` at the partner `pr e τ` is divisible by `π`, unless the pair of heights is exempt.
Second, the determinants of the `g τ h`, one for each of the `κ τ h` columns of height `h < N`, have
total valuation at most `v(π)` times the sum of `columnBoxOverlapBound` over `e ∈ S` and places `τ`. -/
lemma ThetaFunction.exists_congruenceDirectionInputs {p : ℕ} [Fact p.Prime] {Φ n : Type}
    [Fintype Φ] [DecidableEq Φ] [Fintype n] {π : PadicComplexInt p} (hπ : π ∣ p) (pr : ℕ → Φ → Φ) (S : Finset ℕ) (N : ℕ)
    (κ : Φ → ℕ → ℕ) (marked : Finset Φ) (y : Φ → n → ℕ → PadicComplexInt p) :
    ∃ g : (τ : Φ) → (h : ℕ) → Matrix (Fin h) (Fin h) (PadicComplexInt p),
      (∀ e ∈ S, ∀ (τ : Φ) (h : ℕ) (k : Fin h) (h' : ℕ) (k' : Fin h'),
        ¬IsExemptPair marked τ (pr e τ) h h' →
          π ∣ ∑ a : n, directionRowCombination g y τ h k a ^ p ^ e * directionRowCombination g y (pr e τ) h' k' a) ∧
      ‖(π : ℂ_[p])‖ ^ ∑ e ∈ S, ∑ τ : Φ, columnBoxOverlapBound p κ N marked τ (pr e τ) e ≤
        ∏ τ : Φ, ∏ h : Fin N, ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h := by
  classical
  have exists_root (e : ℕ) (x : PadicComplexInt p) : ∃ r : PadicComplexInt p, r ^ p ^ e = x :=
    (Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn ℂ_[p]).exists_pow_eq (p ^ e) x
  choose root h_root using exists_root
  let indices (h : ℕ) := (univ : Finset (S × Φ × PairingSide × Option (Fin h))).toList
  obtain ⟨h_pair, h_det⟩ := directionRowOperations_congruence_spec hπ pr S N κ marked y
    root h_root indices (fun _ ↦ univ.nodup_toList) (fun _ ↦ by simp [indices])
  exact ⟨_, h_pair, h_det⟩

end NullFrames
