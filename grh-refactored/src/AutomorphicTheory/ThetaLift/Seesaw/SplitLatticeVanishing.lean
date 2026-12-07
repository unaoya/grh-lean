module

public import AutomorphicTheory.ThetaLift.Seesaw.UnfoldingVanishing
public import AutomorphicTheory.ThetaLift.Seesaw.UnfoldingStages

open AutomorphicForm ClassField Function Matrix NumberField NumberFields SchurModule ThetaLift UnitaryGroups Weil
open scoped BigOperators NumberField TensorProduct

/-!
# Vanishing of a seesaw stage at a split lattice

At one finite place, the congruence from a split lattice makes the central
translation fix the shifted finite datum. The central sum then forces the
coefficient form, and hence the stage, to vanish.
-/

@[expose] public section

namespace ThetaLift.Seesaw

/-- A split lattice at a finite place forces the odd unfolded stage to vanish
when the shifted coefficient is killed by the central character sum. -/
theorem unfoldBesselStageFromForm_eq_zero_of_latticeSplitsAt
    {E : Type} [Field E] [CMType E] [WeilData E]
    {I X S : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)]
    {ε : ∀ i, I i → ℤˣ} {V : ∀ i, Space E (I i) (ε i)} {N : E} {m : ℕ}
    {κ : InfinitePlace E → ℕ → ℕ} {e : ℕ → InfinitePlace E → ℤ}
    (Y : ∀ i, i ≤ m → Grading (V i) N (X i) (m - i))
    (α : ℕ → AutChar E) (datum : ∀ i, 𝒮 ((V i).hom (V (i + 1))))
    (t : (WeylIndex (X 0) κ → ℂ) →ₗ[ℂ] ℂ)
    {J : Subgroup (Gf E (X 0))} {χ : J →* ℂ}
    (φ : levelSpace (algFormRep κ (e 0)) J χ)
    (ξ : ∀ i, GInf E (ε i)) (y : ∀ i, Gf E (I i))
    {K : ∀ i, Subgroup (Gf E (X i))} [∀ i, IsLevel (K i)]
    (kernels : ∀ i, Kernel (X i) (X (i + 1)) κ (e i) (e (i + 1)) (K i) (S i))
    (τ : (∀ i, Gf E (I i)) → ∀ i, S (2 * i) ⊗[ℂ] S (2 * i + 1))
    {j : ℕ} (hj : 2 * j + 1 + 1 ≤ m)
    (a : GInf E (ε (2 * j + 1 + 1))) (x r : Gf E (I (2 * j + 1 + 1)))
    (hr : r ∈ (Y (2 * j + 1 + 1) hj).besselFin)
    (w : FinPlace E) (z : unitary (𝔸f E))
    (L : Subgroup (Gf E (I (2 * j + 1 + 1))))
    (hz : ∀ i, (kernels i).ω (scalarFin (X i) z, scalarFin (X (i + 1)) z) = 1)
    (h_cong : (Y (2 * j + 1 + 1) hj).LatticeSplitsAt w (r * x) →
      (r * x)⁻¹ * ((Y (2 * j + 1 + 1) hj).inclXFin (scalarFin _ z) * (r * x)) ∈ L)
    (h_fix : (r * x)⁻¹ * ((Y (2 * j + 1 + 1) hj).inclXFin (scalarFin _ z) * (r * x)) ∈ L →
      TensorProduct.map LinearMap.id ((kernels (2 * j + 1)).ω (1, scalarFin _ z))
        (τ (update y (2 * j + 1 + 1) (r * x)) j) = τ (update y (2 * j + 1 + 1) (r * x)) j)
    {period : ℕ} (h_period_ne : (period : ℂ) ≠ 0)
    (h_period : (algFormCentralRep (κ := κ) (e := e 0) (J := J) (χ := χ) z) ^ period = 1)
    (h_sum : (∑ l ∈ Finset.range period, (algFormCentralRep z) ^ l) φ = 0)
    (h_coeff : ∃ l : (WeylIndex (X (2 * j + 1 + 1)) κ → ℂ) →ₗ[ℂ] ℂ,
      unfoldBesselChainFromForm Y α datum t φ.val
        (fun i ↦ (update ξ (2 * j + 1 + 1) a i, update y (2 * j + 1 + 1) (r * x) i))
        (2 * j + 1 + 1) hj = (Y (2 * j + 1 + 1) hj).sourceFn l
          (doubleLiftChain kernels (τ (update y (2 * j + 1 + 1) (r * x))) (j + 1) φ.val)) :
    (Y (2 * j + 1 + 1) hj).LatticeSplitsAt w (r * x) →
      unfoldBesselStageFromForm Y α datum t φ.val (fun i ↦ (ξ i, y i)) (2 * j + 1)
        (Nat.le_of_succ_le hj) (Y (2 * j + 1 + 1) hj) (a, x) = 0 := by
  intro h_split
  have h_zero := doubleLiftChain_eq_zero_of_centralRep_sum_eq_zero kernels z hz j.lt_succ_self
    (h_fix (h_cong h_split)) φ h_period_ne h_period h_sum
  obtain ⟨l, hl⟩ := h_coeff
  exact unfoldBesselStageFromForm_eq_zero_of_shifted_sourceFn Y α datum t φ.val ξ y hj a x r hr l hl h_zero

end ThetaLift.Seesaw
