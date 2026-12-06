module

public import AutomorphicTheory.ThetaLift.Chains.ConjugateNorm
public import AutomorphicTheory.ThetaLift.LowerRow.GoodProjectionLifts
public import AutomorphicTheory.ThetaLift.UpperRow.ChainDatumExpansion
public import AutomorphicTheory.ThetaLift.Weil.BranchingRestrictionNorm

/-!
# Class count and coefficient bound for the projected Poincaré lift

The class count for the terminal level and the norm sum of the projection coefficients
give the factor used in the squared-norm estimate.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section


noncomputable section

open Real

/-- The terminal class count multiplied by the fourth power of the order of
the chosen residue group. -/
def _root_.UnitaryGroups.Space.projectedPoincareClassFactor
    {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    (K : Subgroup (Gf E n)) (order : ℕ) : ℝ :=
  (Nat.card (StdClasses K) : ℝ) * (order : ℝ) ^ 4

open Finset Real Matrix NumberField in
/-- The restricted weighted chain has squared norm at most
`exp (B + ∑ row + chainCombinationLogError … (log C) … + L - (∑ β) log N)`,
where `C` bounds the conjugated coefficient sum. -/
private theorem _root_.ThetaLift.weylNormSq_restrictedWeightedChainSum_le
    {E : Type} [Field E] [CMType E] [WeilData E]
    {n S : ℕ → Type} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
    [∀ j, AddCommGroup (S j)] [∀ j, Module ℂ (S j)]
    {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : ℕ → NumberField.InfinitePlace E → ℤ}
    {K : ∀ j, Subgroup (Gf E (n j))} [∀ j, IsLevel (K j)]
    (kernels : ∀ j, Kernel (n j) (n (j + 1)) κ (e j) (e (j + 1)) (K j) (S j))
    {X : Type*} {m : ℕ} {Ψ : X →₀ ℂ} {datum : X → ∀ j, S j}
    (hInv : IsJointlyInvariant kernels m Ψ.support (fun t ↦ Ψ t • LinearMap.id) datum)
    (hFree : ∀ j < m, ∀ g : Gf E (n j), classAut stdRatPoints (K j) g = ⊥)
    (σ : ℂ ≃+* ℂ) (jet row : ℕ → ℝ) {B C : ℝ}
    (hGrowth : ∀ t ∈ Ψ.support, ∀ j < m, datum t j ∈ (kernels j).conjGrowth σ (exp (jet j)))
    (hC : 0 < C) (hCoeff : ∑ t ∈ Ψ.support, ‖σ (Ψ t)‖ ≤ C)
    {φ : AlgForm (n 0) κ (e 0)} (hφ : φ ∈ levelSpace (algFormRep κ (e 0)) (K 0))
    (hB : ∀ g, weylNormSq (σ ∘ φ.val g) ≤ exp B)
    (g : ∀ j, Gf E (n j))
    {r : Type} [Fintype r] [DecidableEq r] {κ' : NumberField.InfinitePlace E → ℕ → ℕ}
    (z : E) (N : ℕ) [NeZero N] (hz : z * star z = N) (β : NumberField.InfinitePlace E → ℤ)
    (br : Matrix (WeylIndex r κ') (WeylIndex (n m) κ) ℤ)
    (L : ℝ) (hbr : ∀ ξ, weylNormSq (br.map (↑) *ᵥ ξ) ≤ exp L * weylNormSq ξ) :
    let v := (ThetaLift.weightedChainSum kernels Ψ datum m φ).val (g m)
    let scale : ℂ := ∏ τ : NumberField.InfinitePlace E, Φ τ (star z) ^ (-β τ)
    weylNormSq (σ ∘ (scale • (br.map (↑) *ᵥ v))) ≤
      exp (B + (∑ j ∈ range m, row j) + ThetaLift.chainCombinationLogError K m (log C) jet row +
        (L - (∑ τ : NumberField.InfinitePlace E, β τ : ℝ) * log N)) := by
  intro v scale
  have hChain : ThetaLift.ChainConjugateNormBound σ
      (Fintype.card (∀ j : Fin m, StdClasses (K j))) m Ψ
      (fun j ↦ exp (jet j)) (√(exp B)) v := by
    simpa [v, Finsupp.sum] using
      ThetaLift.chainConjugateNormBound_of_jointInvariance kernels
        hInv hFree (fun _ ↦ exp_nonneg _) hGrowth hφ (fun x ↦ sqrt_le_sqrt (hB x)) g
  have hJet : 2 * (ThetaLift.chainLogClassCount K m + log C + ∑ j ∈ range m, jet j) =
      (∑ j ∈ range m, row j) + ThetaLift.chainCombinationLogError K m (log C) jet row := by
    rw [ThetaLift.chainCombinationLogError, sum_sub_distrib, ← sum_div]
    ring
  have hSquare : weylNormSq (σ ∘ v) ≤
      exp (B + 2 * (ThetaLift.chainLogClassCount K m + log C + ∑ j ∈ range m, jet j)) :=
    hChain.weylNormSq_le_exp Fintype.card_pos (by rwa [exp_log hC])
  rw [hJet, ← add_assoc] at hSquare
  calc
    _ ≤ exp (L - (∑ τ : NumberField.InfinitePlace E, β τ : ℝ) * log N) *
        weylNormSq (σ ∘ v) :=
      ThetaLift.weylNormSq_smul_mulVec_le_of_mul_star (σ : ℂ →+* ℂ) z N hz β br L hbr v
    _ ≤ exp (L - (∑ τ : NumberField.InfinitePlace E, β τ : ℝ) * log N) *
        exp (B + (∑ j ∈ range m, row j) + ThetaLift.chainCombinationLogError K m (log C) jet row) :=
      mul_le_mul_of_nonneg_left hSquare (exp_nonneg _)
    _ = _ := by
      rw [← exp_add]
      congr 1
      ring

open Finset Real Matrix NumberField ThetaLift.Seesaw in
open scoped Classical in
/-- The squared norm of the restricted glued lift is bounded by the initial norm,
the sum of the row costs, the logarithmic chain error with the gluing coefficient
factor `N^(|S| r m)`, and the cost of restriction. -/
theorem _root_.ThetaLift.Seesaw.weylNormSq_restrictedGluedChain_le
    {E : Type} [Field E] [CMType E] [WeilData E]
    {I : ℕ → Type} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    {κ : InfinitePlace E → ℕ → ℕ} {e : ℕ → InfinitePlace E → ℤ}
    {K : ∀ j, Subgroup (Gf E (I j ⊕ Unit))} [∀ j, IsLevel (K j)]
    (k : ∀ j, Kernel (I j ⊕ Unit) (I (j + 1) ⊕ Unit) κ (e j) (e (j + 1)) (K j)
      ((stdSpace E (I j ⊕ Unit)).hom (stdSpace E (I (j + 1) ⊕ Unit))).finitePart)
    {S : Finset (FinPlace E)} {N : ℕ} [hN : Fact N.Prime] (hS : IsSplitLevel S N)
    {pairs length q M r : ℕ} {z : ℂ} {d : 𝔸f E} {condition : Prop} {bound : ℝ}
    {Ψ : (∀ j, (I (j + 1) ⊕ Unit) × (I j ⊕ Unit) → 𝔸f E) →₀ ℂ}
    (h_length : 2 * pairs = length)
    (h_rank : ∀ i : Fin pairs, Fintype.card (I (2 * (i : ℕ) + 1) ⊕ Unit) ≤ r)
    (h_M : ∀ w : FinPlace E, ↑N ∈ w.asIdeal → ↑M ∉ w.asIdeal) (h_q : N.Coprime q)
    (h_coeff : IsAdmissibleCoeffs
      (weightedChainTranslations (fun j ↦ I j ⊕ Unit) q d ∩
        translationsSupportedOn (fun j ↦ I j ⊕ Unit) {w : FinPlace E | ↑(M * q) ∈ w.asIdeal})
      q 1 condition bound Ψ)
    (h_inv : IsPairedTensorInvariant k pairs
      (gluedScaledVacuumTensorSum (fun j ↦ stdSpace E (I j ⊕ Unit)) (doubleLiftGluingAt I S N) z pairs Ψ))
    (h_condition : condition) (h_bound : 0 < bound)
    (h_free : ∀ j < length, ∀ g, classAut stdRatPoints (K j) g = ⊥)
    (σ : ℂ ≃+* ℂ) (jet row : ℕ → ℝ)
    (h_growth : ∀ (t : ∀ j, (I (j + 1) ⊕ Unit) × (I j ⊕ Unit) → 𝔸f E) j, j < length →
      translatedScaledVacuum (fun i ↦ stdSpace E (I i ⊕ Unit)) z j (t j) ∈
        (k j).conjGrowth σ (exp (jet j)))
    {B : ℝ} {φ : AlgForm (I 0 ⊕ Unit) κ (e 0)}
    (h_φ : φ ∈ levelSpace (algFormRep κ (e 0)) (K 0))
    (h_short : ∀ g, weylNormSq (σ ∘ φ.val g) ≤ exp B)
    (g : ∀ j, Gf E (I j ⊕ Unit))
    {r' : Type} [Fintype r'] [DecidableEq r'] {κ' : InfinitePlace E → ℕ → ℕ}
    (zLevel : E) (h_π : zLevel * star zLevel = N) (β : InfinitePlace E → ℤ)
    (br : Matrix (WeylIndex r' κ') (WeylIndex (I length ⊕ Unit) κ) ℤ)
    (L : ℝ) (h_br : ∀ ξ, weylNormSq (br.map (↑) *ᵥ ξ) ≤ exp L * weylNormSq ξ) :
    let v := LinearEquiv.cast (R := ℂ) (M := fun j ↦ AlgForm (I j ⊕ Unit) κ (e j)) h_length
      (pairedTensorLift k pairs φ
        (gluedScaledVacuumTensorSum (fun j ↦ stdSpace E (I j ⊕ Unit)) (doubleLiftGluingAt I S N) z pairs Ψ))
    let scalar : ℂ := ∏ τ : InfinitePlace E, Φ τ (star zLevel) ^ (-β τ)
    let C := bound * (N : ℝ) ^ (S.card * r * pairs)
    weylNormSq (σ ∘ (scalar • (br.map (↑) *ᵥ v.val (g length)))) ≤
      exp (B + (∑ j ∈ range length, row j) + ThetaLift.chainCombinationLogError K length (log C) jet row +
        (L - (∑ τ : InfinitePlace E, β τ : ℝ) * log N)) := by
  subst length
  obtain ⟨h_sum, h_joint, h_lift⟩ :=
    expandGluedChainDatum_spec_of_support_and_rank k hS h_rank h_M h_q h_coeff h_inv
  dsimp only
  rw [h_lift]
  have h_pos : 0 < (N : ℝ) := by exact_mod_cast hN.out.pos
  exact ThetaLift.weylNormSq_restrictedWeightedChainSum_le
    k h_joint h_free σ jet row (fun t _ j hj ↦ h_growth t j hj) (mul_pos h_bound (pow_pos h_pos _))
    (h_sum.sum_norm_le h_condition σ) h_φ h_short g zLevel N h_π β br L h_br

open Finset in
/-- For a central projection `ε` in `ℂ[G]`, scaling each coefficient by `|G|` gives
`C (∑ g, ‖σ (|G| ε_g)‖)^2 ≤ C |G|^4` for a nonnegative class count `C`. -/
lemma _root_.MatrixAlgebra.IsCentralProj.mul_sq_sum_norm_map_card_mul_coeff_le
    {G : Type*} [Group G] [Fintype G] {ε : MonoidAlgebra ℂ G}
    (hε : MatrixAlgebra.IsCentralProj ε) (σ : ℂ ≃+* ℂ) {C : ℝ} (hC : 0 ≤ C) :
    C * (∑ g : G, ‖σ (Nat.card G * ε.coeff g)‖) ^ 2 ≤ C * (Nat.card G : ℝ) ^ 4 := by
  simp only [map_mul, map_natCast, norm_mul, Complex.norm_natCast, ← mul_sum]
  calc
    _ ≤ C * ((Nat.card G : ℝ) * Nat.card G) ^ 2 := by
      gcongr
      exact hε.sum_norm_map_coeff_le_card σ univ
    _ = _ := by ring

end
