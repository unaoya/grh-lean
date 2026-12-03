module

public import AutomorphicTheory.AutomorphicForm.General.ShortForms
public import AutomorphicTheory.ThetaLift.Chains.LiftChains
public import AutomorphicTheory.ThetaLift.Kernels.KernelConjugateGrowth

/-!
# Seesaw, norm, and spanning signatures

The two chains, their coefficient data and terminal restriction enter the seesaw equation
as separate maps. The other relations express the conjugate norm after composing kernels
and restricting, the sum of jet costs by rows, and spanning by short ramified forms.

## Relation to the literature

Source: undetermined.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

namespace New.UpperBound

open Finset Matrix NumberField Real

/-- One complex unit works for every twist if each twist admits integral, invariant
coefficients realizing the equality of the two compositions. -/
def SeesawScale {Twist Translation Source LowerStart UpperEnd LowerEnd : Type*}
    [AddCommMonoid Source] [Module ℂ Source] [AddCommMonoid LowerStart] [Module ℂ LowerStart]
    [AddCommMonoid UpperEnd] [Module ℂ UpperEnd] [AddCommMonoid LowerEnd] [Module ℂ LowerEnd]
    (poincare : Source →ₗ[ℂ] LowerStart) (lower : Twist → LowerStart →ₗ[ℂ] LowerEnd)
    (upper : Twist → (Translation →₀ ℂ) → Source → UpperEnd)
    (restrict : UpperEnd →ₗ[ℂ] LowerEnd)
    (isChainDatum : Twist → (Translation →₀ ℂ) → Prop) (scale : ℂˣ) : Prop :=
  ∀ ϑ, ∃ Ψ, isChainDatum ϑ Ψ ∧
    ∀ φ, lower ϑ (poincare φ) = (scale : ℂ) • restrict (upper ϑ Ψ φ)

/-- For a fixed point of the terminal stage the bound is the class count, times the
coefficient norm sum, times the product of the kernel bounds, times the source bound. -/
def ChainConjugateNormBound {E : Type} [Field E] [CMType E] {n : Type} [Fintype n] [DecidableEq n]
    {κ : InfinitePlace E → ℕ → ℕ} {Translation : Type*}
    (σ : ℂ ≃+* ℂ) (classes m : ℕ) (Ψ : Translation →₀ ℂ) (c : ℕ → ℝ)
    (B : ℝ) (value : WeylIndex n κ → ℂ) : Prop :=
  √(weylNormSq (σ ∘ value)) ≤ (classes : ℝ) *
    ((∑ t ∈ Ψ.support, ‖σ (Ψ t)‖) * ((∏ j ∈ range m, c j) * B))

/-- At free levels, a jointly invariant combination is bounded by the product of the kernel
growth factors, the sum of the conjugated coefficient norms, and the number of classes. -/
theorem chainConjugateNormBound_of_jointInvariance {E : Type} [Field E] [CMType E] [WeilData E]
    {n S : ℕ → Type} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
    [∀ j, AddCommGroup (S j)] [∀ j, Module ℂ (S j)]
    {κ : InfinitePlace E → ℕ → ℕ} {e : ℕ → InfinitePlace E → ℤ}
    {K : (j : ℕ) → Subgroup (Gf E (n j))} [∀ j, IsLevel (K j)]
    (kernels : ∀ j, Kernel (n j) (n (j + 1)) κ (e j) (e (j + 1)) (K j) (S j))
    {Translation : Type*} {m : ℕ} {Ψ : Translation →₀ ℂ}
    {Φ : Translation → ∀ j, S j}
    (hInv : IsJointlyInvariant kernels m Ψ.support (fun t ↦ Ψ t • LinearMap.id) Φ)
    (hFree : ∀ j < m, ∀ g : Gf E (n j), classAut stdRatPoints (K j) g = ⊥)
    {σ : ℂ ≃+* ℂ} {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j)
    (hGrowth : ∀ t ∈ Ψ.support, ∀ j < m, Φ t j ∈ (kernels j).conjGrowth σ (c j))
    {φ : AlgForm (n 0) κ (e 0)} (hφ : φ ∈ levelSpace (algFormRep κ (e 0)) (K 0))
    {B : ℝ} (hB : ∀ g, √(weylNormSq (σ ∘ φ.val g)) ≤ B) (g : ∀ j, Gf E (n j)) :
    ChainConjugateNormBound σ (Fintype.card (∀ j : Fin m, StdClasses (K j))) m Ψ c B
      (∑ t ∈ Ψ.support, Ψ t • (chain kernels (Φ t) m φ).val (g m)) := by
  have h_term (t : Translation) (ht : t ∈ Ψ.support) (p : ∀ j, Gf E (n j)) :
      √(weylNormSq (σ ∘ kernelProduct kernels (Φ t) φ p m)) ≤ (∏ j ∈ range m, c j) * B :=
    apply_kernelProduct_le_prod_mul kernels (fun _ _ v ↦ √(weylNormSq (σ ∘ v)))
      hc (hGrowth t ht) hB p
  have h_sum := hInv.sum_chain_eq_sum_kernelProduct kernels hFree hφ g
  simp only [LinearMap.smul_apply, LinearMap.id_apply] at h_sum
  unfold ChainConjugateNormBound
  rw [h_sum]
  calc
    _ ≤ ∑ a : ∀ j : Fin m, StdClasses (K j), ∑ t ∈ Ψ.support, ‖σ (Ψ t)‖ *
        √(weylNormSq (σ ∘ kernelProduct kernels (Φ t) φ (classPoints a g) m)) := by
      grw [sqrt_weylNormSq_sum_le, sqrt_weylNormSq_sum_le]
      simp
    _ ≤ _ := by
      refine (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun t ht ↦
        mul_le_mul_of_nonneg_left (h_term t ht (classPoints a g)) (norm_nonneg _)).trans_eq ?_
      simp only [← sum_mul, sum_const, card_univ, nsmul_eq_mul, mul_assoc]

/-- The restriction bound after substituting the branch matrix and the level norm. -/
def BranchingRestrictionBound {E : Type} [Field E] [CMType E] {n n' : Type}
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {κ κ' : InfinitePlace E → ℕ → ℕ} (σ : ℂ →+* ℂ)
    (N : ℕ) (β : InfinitePlace E → ℤ) (L : ℝ)
    (source : WeylIndex n κ → ℂ) (target : WeylIndex n' κ' → ℂ) : Prop :=
  weylNormSq (σ ∘ target) ≤
    exp (L - (∑ τ : InfinitePlace E, β τ : ℝ) * log N) * weylNormSq (σ ∘ source)

/-- The `i`th row counts all columns of height greater than `i` and less than the rank. -/
def diagramRowLength (columns : ℕ → ℕ) (rank i : ℕ) : ℕ :=
  ∑ h ∈ Ioo i rank, columns h

/-- Raising the rank can add only columns with heights in the newly admitted interval. -/
theorem diagramRowLength_le_add_band (columns : ℕ → ℕ) {n n' i : ℕ} :
    diagramRowLength columns n' i ≤ diagramRowLength columns n i +
      ∑ h ∈ Ico n n', columns h := by
  unfold diagramRowLength
  rw [← sum_union]
  · apply sum_le_sum_of_subset
    intro j hj
    have hj := mem_Ioo.mp hj
    exact mem_union.mpr (if h : j < n then .inl (mem_Ioo.mpr ⟨hj.1, h⟩)
      else .inr (mem_Ico.mpr ⟨le_of_not_gt h, hj.2⟩))
  · rw [disjoint_left]
    intro j hj hband
    exact (not_lt_of_ge (mem_Ico.mp hband).1) (mem_Ioo.mp hj).2

/-- Jet cost of one row of length `r`, at a specified ratio of the two period scales. -/
def jetRowSize (periodRatio : ℝ) (r : ℕ) : ℝ :=
  log r.factorial + r * log periodRatio

/-- The sum of the jet costs of the retained rows over stages and places. -/
def rowJetSizeSum {Place : Type*} [Fintype Place] (periodRatio : ℝ)
    (columns : Place → ℕ → ℕ) (rank : ℕ → ℕ) (m : ℕ) : ℝ :=
  ∑ j ∈ range m, ∑ τ : Place, ∑ i ∈ range (rank j),
    jetRowSize periodRatio (diagramRowLength (columns τ) (rank (j + 1)) i)

/-- The total jet cost is bounded by one long and `k` short rows per place and stage,
plus the stated cost of the extra boxes. -/
def RowJetSizeBound {Place : Type*} [Fintype Place] (periodRatio : ℝ)
    (columns : Place → ℕ → ℕ) (rank : ℕ → ℕ) (long short : Place → ℕ)
    (k m : ℕ) (extra : ℝ) : Prop :=
  rowJetSizeSum periodRatio columns rank m ≤
    m * ((∑ τ : Place, jetRowSize periodRatio (long τ)) +
      k * ∑ τ : Place, jetRowSize periodRatio (short τ)) + extra

/-- An integral short family spans the chosen ramified subspace of a level space. -/
def ShortFormsSpan {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    {K : Subgroup (Gf E n)} (W : Submodule ℂ (levelSpace (algFormRep κ e) K))
    (B : ℝ) : Prop :=
  Submodule.span ℂ {φ : W | IsIntegralAndWeylNormSqLe B φ.val.val} = ⊤

end New.UpperBound
