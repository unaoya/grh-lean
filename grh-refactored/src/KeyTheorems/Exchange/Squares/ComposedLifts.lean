module

public import AutomorphicTheory.ThetaLift.Weil.Seesaw
public import KeyTheorems.Exchange.Squares.SquareLaw
public import KeyTheorems.Exchange.ExchangeIdentity
public import Representations.UnitaryGroups.Adelic.Reduction.LatticeTransference

/-!
# Point data and kernels for the square of theta lifts

## Relation to the literature

Source: new. Point data and kernels for the square of theta lifts, shown for this proof.
-/

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

namespace Exchange
open Weil
open ThetaLift
open Exchange
end Exchange
namespace Weil.Exchange.IsTameFor
end Weil.Exchange.IsTameFor

@[expose] public section

open Exchange Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange ThetaLift.Exchange UnitaryGroups.Exchange Weil.Exchange

noncomputable section

namespace Exchange
open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange ThetaLift.Exchange UnitaryGroups.Exchange Weil.Exchange

open MeasureTheory Matrix Fintype Fock Space WeilData Rows NumberField

variable {E n n' n₁ n₂ : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n]
  [Fintype n'] [DecidableEq n'] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
  {s : n → ℤˣ} {s' : n' → ℤˣ} {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ}

/-! ### Point data and characters -/

/-- Let `k = liftMod g` be the chosen integral finite adelic point of `U(T)` with residue `g` modulo
`𝔪`. In the Weil representation `pairWeil S T α β` of `U(S) × U(T)`, twisted by the characters `α`,
`β`, let `k⁻¹` act in the finite part of `U(T)`, all other components being `1`. It sends the point
datum at `g x` to `(α (det k))⁻¹` times the point datum at `x`. -/
lemma pairWeil_modDatum_single_mul_left (S : Space E n s) (T : Space E n' s') {𝔪 : Modulus E}
    (α β : AutChar E) (g : GL n' 𝔪.ResidueRing) (x : Matrix n' n 𝔪.ResidueRing)
    (v : PairFock E s s') :
    pairWeil S T α β ((1, 1), 1, (liftMod g).val⁻¹) (modDatum S T 𝔪 (Pi.single (g.val * x) 1) v) =
      (α⁻¹.val (detFin s' (liftMod g).val) : ℂ) • modDatum S T 𝔪 (Pi.single x 1) v := by
  have h_coe (z : Circle) : Circle.coeHom z = (z : ℂ) := rfl
  simpa [pairChar, h_coe, Prod.mk_one_one, ← map_inv] using pairWeil_modDatum_single
    (a := α) (b := β) (v := v) (x := g.val * x) (y := x) 1 (liftMod g)⁻¹ (by simp)

/-- Let `k = liftMod g` be the chosen integral finite adelic point of `U(S)` with residue `g` modulo
`𝔪`. In the Weil representation `pairWeil S T α β` of `U(S) × U(T)`, twisted by the characters `α`,
`β`, let `k` act in the finite part of `U(S)`, all other components being `1`. It sends the point
datum at `y g` to `(β (det k))⁻¹` times the point datum at `y`. -/
lemma pairWeil_modDatum_single_mul_right (S : Space E n s) (T : Space E n' s') {𝔪 : Modulus E}
    (α β : AutChar E) (g : GL n 𝔪.ResidueRing) (y : Matrix n' n 𝔪.ResidueRing)
    (v : PairFock E s s') :
    pairWeil S T α β ((1, (liftMod g).val), 1, 1) (modDatum S T 𝔪 (Pi.single (y * g.val) 1) v) =
      (β⁻¹.val (detFin s (liftMod g).val) : ℂ) • modDatum S T 𝔪 (Pi.single y 1) v := by
  have h_coe (z : Circle) : Circle.coeHom z = (z : ℂ) := rfl
  simpa [pairChar, h_coe, Prod.mk_one_one] using pairWeil_modDatum_single
    (a := α) (b := β) (v := v) (x := y * g.val) (y := y) (liftMod g) 1 (by simp)

omit [WeilData E] [Fintype n] [DecidableEq n] [Fintype n'] in
/-- Let `Ψ`, `Ψ'` be matched for the character `χ` over the whole residue ring (`⊤`), the indices
being split by `σ`; in particular `Ψ` vanishes off the blocks of rows `n'` of invertible matrices.
Then `Ψ` vanishes off the onto matrices, those whose transpose has a left inverse. -/
lemma hasLeftInv_transpose_of_areMatched {𝔪 : Modulus E} {σ : n ⊕ n' ≃ n₁ ⊕ n₂}
    {χ : MulChar 𝔪.ResidueRing ℂ} {Ψ : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing → ℂ}
    {Ψ' : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing → ℂ} (h_matched : AreMatched ⊤ σ χ Ψ Ψ')
    {x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing} (hx : Ψ x ≠ 0) : HasLeftInv xᵀ := by
  obtain ⟨k, -, rfl⟩ := h_matched.supp_left x hx
  exact hasLeftInv_invLastRows_transpose σ k

omit [WeilData E] [Fintype n] [Fintype n'] [DecidableEq n'] in
/-- Let `Ψ`, `Ψ'` be matched for the character `χ` over the whole residue ring (`⊤`), the indices
being split by `σ`; in particular `Ψ'` vanishes off the blocks of columns `n` of invertible
matrices. Then `Ψ'` vanishes off the left invertible matrices. -/
lemma hasLeftInv_of_areMatched {𝔪 : Modulus E} {σ : n ⊕ n' ≃ n₁ ⊕ n₂}
    {χ : MulChar 𝔪.ResidueRing ℂ} {Ψ : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing → ℂ}
    {Ψ' : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing → ℂ} (h_matched : AreMatched ⊤ σ χ Ψ Ψ')
    {y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing} (hy : Ψ' y ≠ 0) : HasLeftInv y := by
  obtain ⟨k, -, rfl⟩ := h_matched.supp_right y hy
  exact ⟨_, invFirstRows_mul_firstCols σ k⟩

open Analysis.Exchange DiscreteSeries.Exchange MatrixAlgebra.Exchange NumberFields.Exchange ThetaLift.Exchange UnitaryGroups.Exchange Weil.Exchange Exchange Weil.Exchange.IsTameFor in
/-- Let the character `ν` of `[U(1)]` be tame of weight `μ` for `(𝔪, χ)`: `𝔪 ≠ 1`, `ν` has weight
`μ` at the infinite places, its tame part is nontrivial exactly at the places dividing `𝔪`, and `χ`
is the character of the residue ring that the tame part defines. Then the inverse of
`rankTwist ν⁻¹ N = ν⁻¹ * upsilonU1 ^ (card N / 2)` is tame for `(𝔪, χ)`, of weight `μ - ⌊N / 2⌋`. -/
lemma _root_.Weil.Exchange.IsTameFor.inv_rankTwist_inv {𝔪 : Modulus E} {ν : AutChar E} {μ : InfinitePlace E → ℤ}
    {χ : MulChar 𝔪.ResidueRing ℂ} (h_tame : IsTameFor 𝔪 ν μ χ) (N : Type) [Fintype N] :
    IsTameFor 𝔪 (rankTwist ν⁻¹ N)⁻¹ (-rankTwistInverseWeight (card N) μ) χ := by
  -- inverting turns `χ` into `χ⁻¹`; a power of `upsilonU1` changes only the weight
  have h_twist : IsTameFor 𝔪 (rankTwist ν⁻¹ N) (rankTwistInverseWeight (card N) μ) χ⁻¹ := by
    have h_weight : -μ + (fun _ ↦ (↑(card N / 2) : ℤ)) = rankTwistInverseWeight (card N) μ := by
      funext τ
      change -(μ τ) + _ = _ - μ τ
      ring
    rw [← h_weight]
    exact h_tame.inv.mul (hasWeight_upsilonU1_pow _)
  simpa only [inv_inv] using h_twist.inv

/-- Fubini and linearity for a finite sum, requiring integrability only at nonzero weights. -/
private lemma integral_integral_weightedSum_eq {α β ι : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [Fintype ι]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {c r : ι → ℂ} {F : ι → α × β → ℂ}
    (hF_int : ∀ i : ι, c i ≠ 0 → Integrable (F i) (μ.prod ν))
    (hF_val : ∀ i : ι, c i ≠ 0 → ∫ q, F i q ∂μ.prod ν = r i) :
    ∫ g, ∫ h, ∑ i : ι, c i • F i (g, h) ∂ν ∂μ = ∑ i : ι, c i • r i := by
  have h_int (i : ι) : Integrable (fun q ↦ c i • F i q) (μ.prod ν) := by
    by_cases hc : c i = 0
    · simp [hc]
    · exact (hF_int i hc).const_mul (c i)
  rw [integral_integral (integrable_finsetSum _ fun i _ ↦ h_int i),
    integral_finsetSum _ fun i _ ↦ h_int i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hc : c i = 0
  · simp [hc]
  · simp [integral_const_mul, hF_val i hc]

omit [WeilData E] in
/-- The iterated theta integral over `(U₁ × U₂) × A` of a finite weighted sum is the weighted sum of
its integrals. Only terms with nonzero coefficients need to be integrable. -/
lemma integral_integral_sum_eq {A : Space E n' s'} {U₁ : Space E n₁ s₁} {U₂ : Space E n₂ s₂}
    {ι : Type*} [Fintype ι] {c r : ι → ℂ} {F : ι → (G E s₁ × G E s₂) × G E s' → ℂ}
    (hF_int : ∀ i : ι, c i ≠ 0 →
      Integrable (F i) ((U₁.quotMeasure.prod U₂.quotMeasure).prod A.quotMeasure))
    (hF_val : ∀ i : ι, c i ≠ 0 → ∫ q : (G E s₁ × G E s₂) × G E s', F i q
      ∂(U₁.quotMeasure.prod U₂.quotMeasure).prod A.quotMeasure = r i) :
    ∫ g : G E s₁ × G E s₂, ∫ h : G E s', ∑ i : ι, c i • F i (g, h) ∂A.quotMeasure
        ∂U₁.quotMeasure.prod U₂.quotMeasure = ∑ i : ι, c i • r i :=
  integral_integral_weightedSum_eq hF_int hF_val

/-- The real value of a finite weighted Fock moment. Finiteness is stated in the estimates
that use it, since the extended-real moment also represents divergence. -/
noncomputable abbrev realFockMoment {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : ι → ℤˣ} (N : ℕ) (v : fockSpace ε) : ℝ :=
  (fockMoment N v).toReal

omit [WeilData E] in
/-- The product bound is `|C| * |D| * D'` for kernel growth `C` and weighted norms `D`, `D'`. -/
noncomputable def integrableKernelBound (C D D' : ℝ) : ℝ :=
  |C| * |D| * D'

omit [WeilData E] in
/-- Supplied growth and decay bounds give an integrable kernel with the product bound. -/
lemma integrableKernelBound_spec {A : Space E n' s'} {U₁ : Space E n₁ s₁}
    {U₂ : Space E n₂ s₂} {φ₁ : G E s₁ → ℂ} {φ₂ : G E s₂ → ℂ} (hφ₁_cont : Continuous φ₁)
    (hφ₂_cont : Continuous φ₂) (ν₀ : AutChar E)
    {K : fockSpace s → G E (s₁ ⊕ᵥ s₂) → G E s' → ℂ}
    {B N : ℕ} {C D D' : ℝ}
    (hD : ∀ g : G E s₁, ‖φ₁ g‖ * U₁.height g ^ B ≤ D)
    (hD' : ∀ g : G E s₂, ‖φ₂ g‖ * U₂.height g ^ B ≤ D')
    (hK_le : ∀ (v : fockSpace s) (g : G E (s₁ ⊕ᵥ s₂)) (z : G E s'),
      fockMoment N v ≠ ⊤ → ‖K v g z‖ ≤ C * realFockMoment N v * (U₁.sum U₂).height g ^ B)
    (hK_cont : ∀ v : fockSpace s, Continuous ↿(K v)) :
    ∀ v : fockSpace s, fockMoment N v ≠ ⊤ →
      let F : (G E s₁ × G E s₂) × G E s' → ℂ := fun ((g₁, g₂), z) ↦
        φ₁ g₁ * φ₂ g₂ * (ν₀.val g₂.det * K v (G.sum (g₁, g₂)) z)
      Integrable F ((U₁.quotMeasure.prod U₂.quotMeasure).prod A.quotMeasure) ∧
      ∀ q : (G E s₁ × G E s₂) × G E s', ‖F q‖ ≤ integrableKernelBound C D D' * realFockMoment N v := by
  intro v hv F
  set m : ℝ := realFockMoment N v
  have h_bound : ∀ q : (G E s₁ × G E s₂) × G E s', ‖F q‖ ≤ |C| * |D| * D' * m := by
    rintro ⟨⟨g₁, g₂⟩, z⟩
    have h_height₂ : 0 ≤ U₂.height g₂ := by simp [le_of_lt]
    have h_height : 0 ≤ (U₁.sum U₂).height (G.sum (g₁, g₂)) := by simp [le_of_lt]
    have h_K : ‖K v (G.sum (g₁, g₂)) z‖ ≤ |C| * m * (U₁.height g₁ * U₂.height g₂) ^ B := by
      grw [hK_le v _ z hv, le_abs_self C, height_sum_le]
    simp only [F, norm_mul, Circle.norm_coe, one_mul]
    calc
      _ ≤ ‖φ₁ g₁‖ * ‖φ₂ g₂‖ * (|C| * m * (U₁.height g₁ * U₂.height g₂) ^ B) := by gcongr
      _ = |C| * (‖φ₁ g₁‖ * U₁.height g₁ ^ B) * (‖φ₂ g₂‖ * U₂.height g₂ ^ B) * m := by ring
      _ ≤ |C| * |D| * D' * m := by grw [(hD g₁).trans (le_abs_self D), hD' g₂]
  have h_cont : Continuous F := by fun_prop
  exact ⟨.of_bound h_cont.aestronglyMeasurable _ (.of_forall h_bound), h_bound⟩

/-- Let `s` be a sign vector on a finite index type `n`, so that a polynomial `P` in variables
indexed by `n` has a Fock vector `polyVector s P`. Let numbers `Λ j v` depend on a Fock vector `v`,
each being Lipschitz for one moment `fockMoment N v = ∫ (1 + ‖z‖) ^ N * |v z| dz`. If, for every
polynomial `P`, the numbers `Λ j (polyVector s P)` are one multiple of given numbers `ρ j`, the same
holds for every vector `x` whose moments are all finite. -/
lemma mem_span_of_forall_polyVector {J : Type*} {Λ : J → fockSpace s → ℂ} {ρ : J → ℂ}
    (h_lipschitz : ∀ j : J, ∃ (N : ℕ) (D : ℝ), ∀ v w : fockSpace s,
      fockMoment N v ≠ ⊤ → fockMoment N w ≠ ⊤ → fockMoment N (w - v) ≠ ⊤ →
      ‖Λ j v - Λ j w‖ ≤ D * realFockMoment N (w - v))
    (h_poly : ∀ P : MvPolynomial n ℂ, ∃ r : ℂ, ∀ j : J, Λ j (polyVector s P) = r * ρ j)
    {x : fockSpace s} (hx : IsSchwartzVector x) : (fun j : J ↦ Λ j x) ∈ Submodule.span ℂ {ρ} := by
  -- The functions `j ↦ Λ j (polyVector s (P m))` lie on the line through `ρ`, which is closed.
  let P := fockMomentPolynomial (x)
  have hP := tendsto_fockMomentPolynomial hx
  have h_tendsto (j : J) :
      Filter.Tendsto (fun m : ℕ ↦ Λ j (polyVector s (P m))) .atTop (nhds (Λ j x)) := by
    obtain ⟨N, D, h_le⟩ := h_lipschitz j
    have h_error : Filter.Tendsto
        (fun m : ℕ ↦ D * (fockMoment N (x - polyVector s (P m))).toReal) .atTop (nhds 0) := by
      simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hP N)).const_mul D
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ?_ h_error)
    filter_upwards [(hP N).eventually_ne ENNReal.zero_ne_top] with m hm
    exact h_le _ _ (fockMoment_polyVector_ne_top N (P m)) (hx N) hm
  have h_span (v : fockSpace s) :
      (fun j : J ↦ Λ j v) ∈ Submodule.span ℂ {ρ} ↔ ∃ r : ℂ, ∀ j : J, Λ j v = r * ρ j := by
    simp [Submodule.mem_span_singleton, funext_iff, eq_comm]
  exact (Submodule.closed_of_finiteDimensional _).isSeqClosed
    (fun m ↦ (h_span _).2 (h_poly (P m))) (tendsto_pi_nhds.2 h_tendsto)

/-! ### The kernels multiply -/

section Kernels

variable (A' : Space E n s) (A : Space E n' s') (U₁ : Space E n₁ s₁) (U₂ : Space E n₂ s₂)
  {𝔪 : Modulus E} (ν₀ γ b : AutChar E) {f₁ : G E s₁ → ℂ} {f₂ : G E s₂ → ℂ}

/-- Let `U₁`, `U₂`, `A` be hermitian spaces, `ν₀` and `aᵢ`, `bᵢ` characters of `[U(1)]` with
`b₂ * ν₀ = b₁`. Take the indicator function of `x` and the product of `P₁` and `P₂`, read by
`renameRowsCols` in the variables of the two column blocks. Then the kernel of `(U₁ ⊕ U₂, A)` at
`g₁ ⊕ g₂`, for the characters `a₁ a₂` and `b₁`, is the product of the kernels of `(U₁, A)` and
`(U₂, A)`, for the column blocks of `x`, divided by `ν₀ (det g₂)`. -/
lemma modKernel_single_sum_left {a₁ a₂ b₁ b₂ : AutChar E} (hb : b₂ * ν₀ = b₁)
    (x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing) (P₁ : MvPolynomial (InfinitePlace E × n' × n₁) ℂ)
    (P₂ : MvPolynomial (InfinitePlace E × n' × n₂) ℂ) (g₁ : G E s₁) (g₂ : G E s₂) (h : G E s') :
    ν₀.val g₂.det * modKernel (U₁.sum U₂) A (a₁ * a₂) b₁ 𝔪 (Pi.single x 1)
        (renameRowsCols id Sum.inl P₁ * renameRowsCols id Sum.inr P₂) (G.sum (g₁, g₂)) h =
      modKernel U₁ A a₁ b₁ 𝔪 (Pi.single x.toCols₁ 1) P₁ g₁ h *
        modKernel U₂ A a₂ b₂ 𝔪 (Pi.single x.toCols₂ 1) P₂ g₂ h := by
  have h_single : Pi.single x 1 = fun z : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing ↦
      (Pi.single x.toCols₁ 1 : Matrix n' n₁ 𝔪.ResidueRing → ℂ) z.toCols₁ *
        (Pi.single x.toCols₂ 1 : Matrix n' n₂ 𝔪.ResidueRing → ℂ) z.toCols₂ := by
    funext z
    simp [Pi.single_apply, ← ite_and, and_comm, ← fromCols_ext_iff]
  have h_twist : modKernel U₂ A a₂ b₁ 𝔪 (Pi.single x.toCols₂ 1) P₂ g₂ h =
      1 / ν₀.val g₂.det * modKernel U₂ A a₂ b₂ 𝔪 (Pi.single x.toCols₂ 1) P₂ g₂ h := by
    simpa [hb] using modKernel_twist U₂ A a₂ b₂ 𝔪 1 ν₀ _ P₂ g₂ h
  rw [h_single, modKernel_sum_left, h_twist]
  field_simp [Circle.coe_ne_zero]

/-- Let `A'`, `U₁`, `U₂` be hermitian spaces, `ν₀` and `aᵢ`, `bᵢ` characters of `[U(1)]` with
`b₁ * ν₀ = b₂`. Take the indicator function of `y` and the product of `P₁` and `P₂`, read by
`renameRowsCols` in the variables of the two row blocks. Then the kernel of `(A', U₁ ⊕ U₂)` at
`g₁ ⊕ g₂`, for the characters `b₁` and `a₁ a₂`, is the product of the kernels of `(A', U₁)` and
`(A', U₂)`, for the row blocks of `y`, divided by `ν₀ (det g₂)`. -/
lemma modKernel_single_sum_right {a₁ a₂ b₁ b₂ : AutChar E} (hb : b₁ * ν₀ = b₂)
    (y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing) (P₁ : MvPolynomial (InfinitePlace E × n₁ × n) ℂ)
    (P₂ : MvPolynomial (InfinitePlace E × n₂ × n) ℂ) (h : G E s) (g₁ : G E s₁) (g₂ : G E s₂) :
    ν₀.val g₂.det * modKernel A' (U₁.sum U₂) b₁ (a₁ * a₂) 𝔪 (Pi.single y 1)
        (renameRowsCols Sum.inl id P₁ * renameRowsCols Sum.inr id P₂) h (G.sum (g₁, g₂)) =
      modKernel A' U₁ b₁ a₁ 𝔪 (Pi.single y.toRows₁ 1) P₁ h g₁ *
        modKernel A' U₂ b₂ a₂ 𝔪 (Pi.single y.toRows₂ 1) P₂ h g₂ := by
  have h_single : Pi.single y 1 = fun z : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing ↦
      (Pi.single y.toRows₁ 1 : Matrix n₁ n 𝔪.ResidueRing → ℂ) z.toRows₁ *
        (Pi.single y.toRows₂ 1 : Matrix n₂ n 𝔪.ResidueRing → ℂ) z.toRows₂ := by
    funext z
    simp [Pi.single_apply, ← ite_and, and_comm, ← fromRows_ext_iff]
  have h_twist : modKernel A' U₂ b₂ a₂ 𝔪 (Pi.single y.toRows₂ 1) P₂ h g₂ =
      ν₀.val g₂.det * modKernel A' U₂ b₁ a₂ 𝔪 (Pi.single y.toRows₂ 1) P₂ h g₂ := by
    simpa [hb] using modKernel_twist A' U₂ b₁ a₂ 𝔪 ν₀ 1 _ P₂ h g₂
  rw [h_single, modKernel_sum_right, h_twist, mul_left_comm]

/-- The theta kernel of `(U₁ ⊕ U₂, A)` for the point datum at `x` with real part `w`, at
`(g₁ ⊕ g₂, h)`, times `f₁ g₁ * f₂ g₂ * ν₀ (det g₂)`. The characters `γ`, `b` of `[U(1)]` twist the
Weil representation in the kernel by `γ (det h) * (b (det (g₁ ⊕ g₂)))⁻¹`.
Formerly `upIntegrand`. -/
def sourceSumThetaIntegrand (f₁ : G E s₁ → ℂ) (f₂ : G E s₂ → ℂ) (x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing)
    (w : PairFock E (s₁ ⊕ᵥ s₂) s') (q : (G E s₁ × G E s₂) × G E s') : ℂ :=
  f₁ q.1.1 * f₂ q.1.2 * (ν₀.val q.1.2.det *
    pairTheta (U₁.sum U₂) A γ b (modDatum (U₁.sum U₂) A 𝔪 (Pi.single x 1) w) (G.sum q.1, q.2))

/-- The theta kernel of `(A', U₁ ⊕ U₂)` for the point datum at `y` with real part `w`, at
`(h, g₁ ⊕ g₂)`, times `f₁ g₁ * f₂ g₂ * ν₀ (det g₂)`. The characters `γ`, `b` of `[U(1)]` twist the
Weil representation in the kernel by `(γ (det h))⁻¹ * b (det (g₁ ⊕ g₂))`.
Formerly `downIntegrand`. -/
def targetSumThetaIntegrand (f₁ : G E s₁ → ℂ) (f₂ : G E s₂ → ℂ) (y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing)
    (w : PairFock E s (s₁ ⊕ᵥ s₂)) (q : (G E s₁ × G E s₂) × G E s) : ℂ :=
  f₁ q.1.1 * f₂ q.1.2 * (ν₀.val q.1.2.det *
    pairTheta A' (U₁.sum U₂) b γ (modDatum A' (U₁.sum U₂) 𝔪 (Pi.single y 1) w) (q.2, G.sum q.1))

/-- The function `sourceSumThetaIntegrand` is additive in its real datum, the Fock vector in
`PairFock E (s₁ ⊕ᵥ s₂) s'`: its value at `v + w` is the sum of its values at `v` and at `w`.
Formerly `upIntegrand_add`. -/
lemma sourceSumThetaIntegrand_add (f₁ : G E s₁ → ℂ) (f₂ : G E s₂ → ℂ) (x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing)
    (v w : PairFock E (s₁ ⊕ᵥ s₂) s') : sourceSumThetaIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x (v + w) =
      sourceSumThetaIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x v + sourceSumThetaIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x w := by
  ext q
  simp [sourceSumThetaIntegrand, pairTheta, modDatum, mul_add]

/-- The function `sourceSumThetaIntegrand` respects differences in its real datum, the Fock vector in
`PairFock E (s₁ ⊕ᵥ s₂) s'`: its value at `v - w` is its value at `v` minus its value at `w`.
Formerly `upIntegrand_sub`. -/
lemma sourceSumThetaIntegrand_sub (f₁ : G E s₁ → ℂ) (f₂ : G E s₂ → ℂ) (x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing)
    (v w : PairFock E (s₁ ⊕ᵥ s₂) s') : sourceSumThetaIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x (v - w) =
      sourceSumThetaIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x v - sourceSumThetaIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x w := by
  rw [eq_sub_iff_add_eq, ← sourceSumThetaIntegrand_add, sub_add_cancel]

/-- The supremum of `‖f g‖ * U.height g ^ B` over the adelic unitary group of `U`.
Rapid decay ensures that these values are bounded above.
Formerly `rapidDecayBound`. -/
noncomputable def weightedHeightSupNorm (U : Space E n s) (f : G E s → ℂ) (B : ℕ) : ℝ :=
  sSup (Set.range fun g : G E s ↦ ‖f g‖ * U.height g ^ B)

omit [WeilData E] in
/-- The weighted norms lie below the specified least upper bound.
Formerly `rapidDecayBound_spec`. -/
lemma weightedHeightSupNorm_spec (U : Space E n s) {f : G E s → ℂ}
    (hf : f ∈ U.RapidAutomorphicForm) (B : ℕ) (g : G E s) :
    ‖f g‖ * U.height g ^ B ≤ weightedHeightSupNorm U f B := by
  obtain ⟨D, hD⟩ := hf.2 B
  unfold weightedHeightSupNorm
  have h_bdd : BddAbove (Set.range fun z : G E s ↦ ‖f z‖ * U.height z ^ B) := by
    refine ⟨D, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hD z
  exact le_csSup h_bdd ⟨g, rfl⟩

/-- The moment required by the upper kernel bound.
Formerly `upIntegrandMoment`. -/
def sourceSumThetaMoment : ℕ :=
  pairThetaTargetDecayMoment (U₁.sum U₂) A γ b 0

/-- The product of the point-datum bound and the two weighted norms.
Formerly `upIntegrandBound`. -/
noncomputable def sourceSumThetaBound (f₁ : G E s₁ → ℂ) (f₂ : G E s₂ → ℂ)
    (x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing) : ℝ :=
  let B := pairThetaTargetDecayHeightExponent (U₁.sum U₂) A γ b 0
  integrableKernelBound (modDatumTargetDecayBound (U₁.sum U₂) A γ b (Pi.single x 1) 0)
    (weightedHeightSupNorm U₁ f₁ B) (weightedHeightSupNorm U₂ f₂ B)

/-- The upper integrand is integrable with pointwise bound `sourceSumThetaBound * realFockMoment N w`,
where `N = sourceSumThetaMoment A U₁ U₂ γ b`.
Formerly `upIntegrandBound_spec`. -/
lemma sourceSumThetaBound_spec (h𝔪 : Nonempty 𝔪.places) (hf₁ : f₁ ∈ U₁.RapidAutomorphicForm)
    (hf₂ : f₂ ∈ U₂.RapidAutomorphicForm) {x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing} (hx : HasLeftInv xᵀ) :
    ∀ w : PairFock E (s₁ ⊕ᵥ s₂) s', fockMoment (sourceSumThetaMoment A U₁ U₂ γ b) w ≠ ⊤ →
      Integrable (sourceSumThetaIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x w)
        ((U₁.quotMeasure.prod U₂.quotMeasure).prod A.quotMeasure) ∧
      ∀ q : (G E s₁ × G E s₂) × G E s',
        ‖sourceSumThetaIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x w q‖ ≤
          sourceSumThetaBound A U₁ U₂ γ b f₁ f₂ x * realFockMoment (sourceSumThetaMoment A U₁ U₂ γ b) w := by
  let K (w : PairFock E (s₁ ⊕ᵥ s₂) s') (g : G E (s₁ ⊕ᵥ s₂)) (h : G E s') : ℂ :=
    pairTheta (U₁.sum U₂) A γ b (modDatum (U₁.sum U₂) A 𝔪 (Pi.single x 1) w) (g, h)
  let B := pairThetaTargetDecayHeightExponent (U₁.sum U₂) A γ b 0
  have h_le : ∀ w g h, fockMoment (sourceSumThetaMoment A U₁ U₂ γ b) w ≠ ⊤ →
      ‖K w g h‖ ≤ modDatumTargetDecayBound (U₁.sum U₂) A γ b (Pi.single x 1) 0 *
        realFockMoment (sourceSumThetaMoment A U₁ U₂ γ b) w * (U₁.sum U₂).height g ^ B := by
    simpa only [pow_zero, mul_one, sourceSumThetaMoment, K, B] using
      modDatumTargetDecay_spec (U₁.sum U₂) A γ b
      (Ψ := Pi.single x 1) h𝔪 (by simpa using hx) 0
  exact integrableKernelBound_spec (A := A) hf₁.1.1 hf₂.1.1 ν₀
    (weightedHeightSupNorm_spec U₁ hf₁ B) (weightedHeightSupNorm_spec U₂ hf₂ B) h_le fun w ↦ by fun_prop

/-- Let `𝔪` have at least one prime divisor (`𝔪.places` nonempty), and let `x` be a matrix modulo
`𝔪` whose transpose `xᵀ` has a left inverse. Let `f₁`, `f₂` be automorphic functions of rapid decay
for `U₁`, `U₂`. Let all moments `fockMoment N w` of the Fock vector `w` be finite. Then
`sourceSumThetaIntegrand` at `x` and `w`, for any characters `ν₀`, `γ`, `b` of `[U(1)]`, is integrable for the
product of the quotient measures of `U₁`, `U₂`, `A`.
Formerly `integrable_upIntegrand`. -/
lemma integrable_sourceSumThetaIntegrand (h𝔪 : Nonempty 𝔪.places) (hf₁ : f₁ ∈ U₁.RapidAutomorphicForm)
    (hf₂ : f₂ ∈ U₂.RapidAutomorphicForm) {x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing} (hx : HasLeftInv xᵀ)
    {w : PairFock E (s₁ ⊕ᵥ s₂) s'} (hw : IsSchwartzVector w) :
    Integrable (sourceSumThetaIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x w)
      ((U₁.quotMeasure.prod U₂.quotMeasure).prod A.quotMeasure) := by
  exact (sourceSumThetaBound_spec A U₁ U₂ ν₀ γ b h𝔪 hf₁ hf₂ hx w (hw _)).1

/-- The bound for the difference of the upper integrals is `sourceSumThetaBound` times the volume
of the product of the three automorphic quotients.
Formerly `upIntegrandIntegralBound`. -/
noncomputable def sourceSumThetaIntegralBound (f₁ : G E s₁ → ℂ) (f₂ : G E s₂ → ℂ)
    (x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing) : ℝ :=
  sourceSumThetaBound A U₁ U₂ γ b f₁ f₂ x *
    ((U₁.quotMeasure.prod U₂.quotMeasure).prod A.quotMeasure).real .univ

/-- The change in the upper integral is bounded by the moment of the difference of the data.
Formerly `norm_integral_upIntegrand_sub_le`. -/
lemma norm_integral_sourceSumThetaIntegrand_sub_le (h𝔪 : Nonempty 𝔪.places)
    (hf₁ : f₁ ∈ U₁.RapidAutomorphicForm) (hf₂ : f₂ ∈ U₂.RapidAutomorphicForm)
    {x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing} (hx : HasLeftInv xᵀ) :
    let μA : Measure ((G E s₁ × G E s₂) × G E s') :=
      (U₁.quotMeasure.prod U₂.quotMeasure).prod A.quotMeasure
    let N := sourceSumThetaMoment A U₁ U₂ γ b
    ∀ w w' : PairFock E (s₁ ⊕ᵥ s₂) s',
      fockMoment N w ≠ ⊤ → fockMoment N w' ≠ ⊤ → fockMoment N (w' - w) ≠ ⊤ →
      ‖∫ q : (G E s₁ × G E s₂) × G E s', sourceSumThetaIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x w q ∂μA -
          ∫ q : (G E s₁ × G E s₂) × G E s', sourceSumThetaIntegrand A U₁ U₂ ν₀ γ b f₁ f₂ x w' q ∂μA‖ ≤
        sourceSumThetaIntegralBound A U₁ U₂ γ b f₁ f₂ x * realFockMoment N (w' - w) := by
  intro μA N v v' hv hv' hvv'
  have h_bound := sourceSumThetaBound_spec A U₁ U₂ ν₀ γ b h𝔪 hf₁ hf₂ hx
  unfold sourceSumThetaIntegralBound
  rw [norm_sub_rev, ← integral_sub (h_bound v' hv').left (h_bound v hv).left, mul_right_comm]
  refine norm_integral_le_of_norm_le_const (.of_forall fun q ↦ ?_)
  simpa only [sourceSumThetaIntegrand_sub, Pi.sub_apply] using (h_bound (v' - v) hvv').right q

/-- Let `y` be left invertible modulo `𝔪 ≠ 1`, let `f₁`, `f₂` be automorphic functions of rapid
decay for `U₁`, `U₂`, and let `ν₀`, `γ`, `b` be any characters of `[U(1)]`. At `((g₁, g₂), h)`,
`targetSumThetaIntegrand` is `f₁ g₁ * f₂ g₂ * ν₀ (det g₂)` times the theta kernel of `(A', U₁ ⊕ U₂)`, twisted
by `(γ (det h))⁻¹ * b (det (g₁ ⊕ g₂))`, for the point datum at `y` with real part the Fock vector
`w`. If all moments `fockMoment N w = ∫ (1 + ‖z‖) ^ N * |w z| dz` are finite, it is integrable for
the product of the quotient measures of `U₁`, `U₂`, `A'`.
Formerly `integrable_downIntegrand`. -/
lemma integrable_targetSumThetaIntegrand (h𝔪 : Nonempty 𝔪.places) (hf₁ : f₁ ∈ U₁.RapidAutomorphicForm)
    (hf₂ : f₂ ∈ U₂.RapidAutomorphicForm) {y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing} (hy : HasLeftInv y)
    {w : PairFock E s (s₁ ⊕ᵥ s₂)} (hw : IsSchwartzVector w) :
    Integrable (targetSumThetaIntegrand A' U₁ U₂ ν₀ γ b f₁ f₂ y w)
      ((U₁.quotMeasure.prod U₂.quotMeasure).prod A'.quotMeasure) := by
  let K (v : PairFock E s (s₁ ⊕ᵥ s₂)) (g : G E (s₁ ⊕ᵥ s₂)) (h : G E s) : ℂ :=
    pairTheta A' (U₁.sum U₂) b γ (modDatum A' (U₁.sum U₂) 𝔪 (Pi.single y 1) v) (h, g)
  have h_le : ∃ (B N : ℕ) (C : ℝ), ∀ v g h, fockMoment N v ≠ ⊤ →
      ‖K v g h‖ ≤ C * realFockMoment N v * (U₁.sum U₂).height g ^ B := by
    simpa only [pow_zero, mul_one] using pairTheta_modDatum_decay A' (U₁.sum U₂) b γ
      (Ψ := Pi.single y 1) h𝔪 (by simpa using hy) 0
  obtain ⟨B, N, C, h_decay⟩ := h_le
  exact (integrableKernelBound_spec (A := A') hf₁.1.1 hf₂.1.1 ν₀
    (weightedHeightSupNorm_spec U₁ hf₁ B) (weightedHeightSupNorm_spec U₂ hf₂ B)
    h_decay (fun v ↦ by fun_prop) w (hw N)).1

/-- Let `b₂ * ν₀ = b₁`, let `x` be a matrix modulo `𝔪` and let `P₁`, `P₂` be polynomials on the
pairs `(U₁, A)`, `(U₂, A)`. `sourceSumThetaIntegrand` is `f₁ g₁ * f₂ g₂ * ν₀ (det g₂)` times the theta kernel of
`(U₁ ⊕ U₂, A)`. Here it is taken for the point datum at `x`, the Fock vector of `P₁ P₂` and the
characters `a₁ a₂`, `b₁`. If it is integrable, its integral is the integral over `A` of the product
of the theta lifts of `f₁`, `f₂`.
Formerly `integral_upIntegrand`. -/
lemma integral_sourceSumThetaIntegrand {a₁ a₂ b₁ b₂ : AutChar E} (hb : b₂ * ν₀ = b₁)
    {x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing} {P₁ : MvPolynomial (InfinitePlace E × n' × n₁) ℂ}
    {P₂ : MvPolynomial (InfinitePlace E × n' × n₂) ℂ}
    (h_int : Integrable (sourceSumThetaIntegrand A U₁ U₂ ν₀ (a₁ * a₂) b₁ f₁ f₂ x
        (polyVector (realSigns E (homSigns (s₁ ⊕ᵥ s₂) s'))
          (renameRowsCols id Sum.inl P₁ * renameRowsCols id Sum.inr P₂)))
      ((U₁.quotMeasure.prod U₂.quotMeasure).prod A.quotMeasure)) :
    ∫ q : (G E s₁ × G E s₂) × G E s', sourceSumThetaIntegrand A U₁ U₂ ν₀ (a₁ * a₂) b₁ f₁ f₂ x
        (polyVector (realSigns E (homSigns (s₁ ⊕ᵥ s₂) s'))
          (renameRowsCols id Sum.inl P₁ * renameRowsCols id Sum.inr P₂)) q
        ∂(U₁.quotMeasure.prod U₂.quotMeasure).prod A.quotMeasure =
      ∫ h : G E s', lift (pairThetaKer U₁ A a₁ b₁)
          (modDatum U₁ A 𝔪 (Pi.single x.toCols₁ 1) (polyVector (realSigns E (homSigns s₁ s')) P₁))
          f₁ h *
        lift (pairThetaKer U₂ A a₂ b₂)
          (modDatum U₂ A 𝔪 (Pi.single x.toCols₂ 1) (polyVector (realSigns E (homSigns s₂ s')) P₂))
          f₂ h ∂A.quotMeasure := by
  simp_rw [integral_prod_symm _ h_int, lift, ← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun h ↦ integral_congr_ae (.of_forall fun g ↦ ?_))
  let K₁ := modKernel U₁ A a₁ b₁ 𝔪 (Pi.single x.toCols₁ 1) P₁ g.1 h
  let K₂ := modKernel U₂ A a₂ b₂ 𝔪 (Pi.single x.toCols₂ 1) P₂ g.2 h
  calc
    _ = f₁ g.1 * f₂ g.2 * (ν₀.val g.2.det *
          modKernel (U₁.sum U₂) A (a₁ * a₂) b₁ 𝔪 (Pi.single x 1)
            (renameRowsCols id Sum.inl P₁ * renameRowsCols id Sum.inr P₂) (G.sum g) h) := rfl
    _ = f₁ g.1 * f₂ g.2 * (K₁ * K₂) := by
          rw [modKernel_single_sum_left A U₁ U₂ ν₀ hb x P₁ P₂ g.1 g.2 h]
    _ = (K₁ * f₁ g.1) * (K₂ * f₂ g.2) := by ring
    _ = _ := rfl

/-- Let `b₂ = b₁ ν₀`, let `y` be a matrix modulo `𝔪` and let `P₁`, `P₂` be polynomials on the pairs
`(A', U₁)`, `(A', U₂)` of spaces. Suppose `targetSumThetaIntegrand` is integrable for `y` and the Fock vector
`polyVector` of `P₁ P₂`, with the characters `a₁ a₂` and `b₁`. Then its integral is the integral
over `A'` of a product of two transposed lifts (`swap`). These are the lifts of `f₁` and `f₂` for
the theta kernels `pairThetaKer A' Uᵢ bᵢ aᵢ`.
Formerly `integral_downIntegrand`. -/
lemma integral_targetSumThetaIntegrand {a₁ a₂ b₁ b₂ : AutChar E} (hb : b₁ * ν₀ = b₂)
    {y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing} {P₁ : MvPolynomial (InfinitePlace E × n₁ × n) ℂ}
    {P₂ : MvPolynomial (InfinitePlace E × n₂ × n) ℂ}
    (h_int : Integrable (targetSumThetaIntegrand A' U₁ U₂ ν₀ (a₁ * a₂) b₁ f₁ f₂ y
        (polyVector (realSigns E (homSigns s (s₁ ⊕ᵥ s₂)))
          (renameRowsCols Sum.inl id P₁ * renameRowsCols Sum.inr id P₂)))
      ((U₁.quotMeasure.prod U₂.quotMeasure).prod A'.quotMeasure)) :
    ∫ q : (G E s₁ × G E s₂) × G E s, targetSumThetaIntegrand A' U₁ U₂ ν₀ (a₁ * a₂) b₁ f₁ f₂ y
        (polyVector (realSigns E (homSigns s (s₁ ⊕ᵥ s₂)))
          (renameRowsCols Sum.inl id P₁ * renameRowsCols Sum.inr id P₂)) q
        ∂(U₁.quotMeasure.prod U₂.quotMeasure).prod A'.quotMeasure =
      ∫ h : G E s, lift (pairThetaKer A' U₁ b₁ a₁).swap
          (modDatum A' U₁ 𝔪 (Pi.single y.toRows₁ 1) (polyVector (realSigns E (homSigns s s₁)) P₁))
          f₁ h *
        lift (pairThetaKer A' U₂ b₂ a₂).swap
          (modDatum A' U₂ 𝔪 (Pi.single y.toRows₂ 1) (polyVector (realSigns E (homSigns s s₂)) P₂))
          f₂ h ∂A'.quotMeasure := by
  simp_rw [integral_prod_symm _ h_int, lift, ← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun h ↦ integral_congr_ae (.of_forall fun g ↦ ?_))
  let K₁ := modKernel A' U₁ b₁ a₁ 𝔪 (Pi.single y.toRows₁ 1) P₁ h g.1
  let K₂ := modKernel A' U₂ b₂ a₂ 𝔪 (Pi.single y.toRows₂ 1) P₂ h g.2
  calc
    _ = f₁ g.1 * f₂ g.2 * (ν₀.val g.2.det *
          modKernel A' (U₁.sum U₂) b₁ (a₁ * a₂) 𝔪 (Pi.single y 1)
            (renameRowsCols Sum.inl id P₁ * renameRowsCols Sum.inr id P₂) h (G.sum g)) := rfl
    _ = f₁ g.1 * f₂ g.2 * (K₁ * K₂) := by
          rw [modKernel_single_sum_right A' U₁ U₂ ν₀ hb y P₁ P₂ h g.1 g.2]
    _ = (K₁ * f₁ g.1) * (K₂ * f₂ g.2) := by ring
    _ = _ := rfl

/-- Suppose that at `g = (g₁, g₂)` the theta integral `thetaIntegral` of `(U₁ ⊕ U₂, A)` with the
datum `modDatum` of `Ψ` and `w` is `c` times the integral over `A'` of the theta kernel `pairTheta`
of `(A', U₁ ⊕ U₂)` with the datum of `Ψ'` and `v`. Then the integral over `A` in `k` of
`∑ x, Ψ x • sourceSumThetaIntegrand … x w (g, k)` is `c` times the integral over `A'` in `k` of
`∑ y, Ψ' y • targetSumThetaIntegrand … y v (g, k)`.
Formerly `integral_sum_upIntegrand_eq_mul`. -/
lemma integral_sum_sourceSumThetaIntegrand_eq_mul {a b₀ b₀' : AutChar E} {w : PairFock E (s₁ ⊕ᵥ s₂) s'}
    {v : PairFock E s (s₁ ⊕ᵥ s₂)} {Ψ : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing → ℂ}
    {Ψ' : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing → ℂ} {c : ℂ} {g : G E s₁ × G E s₂}
    (h_theta : thetaIntegral (U₁.sum U₂) A a b₀ (modDatum (U₁.sum U₂) A 𝔪 Ψ w) (G.sum g) =
      c * ∫ k : G E s, pairTheta A' (U₁.sum U₂) b₀' a
        (modDatum A' (U₁.sum U₂) 𝔪 Ψ' v) (k, G.sum g) ∂A'.quotMeasure) :
    ∫ k : G E s', ∑ x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing,
        Ψ x • sourceSumThetaIntegrand A U₁ U₂ ν₀ a b₀ f₁ f₂ x w (g, k) ∂A.quotMeasure =
      c * ∫ k : G E s, ∑ y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing,
        Ψ' y • targetSumThetaIntegrand A' U₁ U₂ ν₀ a b₀' f₁ f₂ y v (g, k) ∂A'.quotMeasure := by
  -- expand both data in point data; the factors that depend on `g` alone leave the integrals
  simp only [thetaIntegral, pairTheta, modDatum_eq_sum _ _ Ψ, modDatum_eq_sum _ _ Ψ', map_sum,
    map_smul] at h_theta
  simp only [sourceSumThetaIntegrand, targetSumThetaIntegrand, pairTheta, ← mul_smul_comm, ← Finset.mul_sum,
    integral_const_mul, h_theta, mul_left_comm c]

end Kernels

section Edges

variable (A' : Space E n s) (A : Space E n' s') (U₁ : Space E n₁ s₁) (U₂ : Space E n₂ s₂)
  {I : Type*} {e : GInf E s' → ℂ} {e' : GInf E s → ℂ} {e₁ : GInf E s₁ → ℂ}
  {e₂ : GInf E s₂ → ℂ} {a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' : I → AutChar E}
  {P₁ : MvPolynomial (InfinitePlace E × n' × n₁) ℂ}
  {P₂ : MvPolynomial (InfinitePlace E × n' × n₂) ℂ}
  {P₁' : MvPolynomial (InfinitePlace E × n₁ × n) ℂ}
  {P₂' : MvPolynomial (InfinitePlace E × n₂ × n) ℂ}

/-- Let `(U₁, A)` and `(U₂, A)` be edges `e₁ → e` and `ē₂ → ē`: with the real data of the
polynomials `P₁`, `P₂`, the theta integrals lift forms of type `e₁`, `ē₂` to forms of type `e`, `ē`
on `A`. Let `w` be a real datum with finite moments, and let `b₂ i * ν₀ i = b₁ i` and `𝔪 i ≠ 1` for
all `i`. There is one number `κ` such that for every member `i` of the family, every `x` onto modulo
`𝔪 i` and all forms `f₁`, `f₂`, the integral of `sourceSumThetaIntegrand` is `κ` times the pairing of `f₂` with
the lift of `f₁` to `A` followed by the transposed lift to `U₂`.
Formerly `exists_integral_upIntegrand_eq_mul_integral_lift`. -/
lemma exists_integral_sourceSumThetaIntegrand_eq_mul_integral_lift {ν₀ : I → AutChar E} {𝔪 : I → Modulus E}
    (h₁ : IsPairEdge a₁ b₁ e₁ e P₁) (h₂ : IsPairEdge a₂ b₂ (star e₂) (star e) P₂)
    (hb : ∀ i : I, b₂ i * ν₀ i = b₁ i) (h𝔪 : ∀ i : I, Nonempty (𝔪 i).places)
    {w : PairFock E (s₁ ⊕ᵥ s₂) s'} (hw : IsSchwartzVector w) :
    ∃ κ : ℂ, ∀ (i : I) (x : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing), HasLeftInv xᵀ →
      ∀ (f₁ : U₁.Form e₁) (f₂ : U₂.Form (star e₂)),
      ∫ q : (G E s₁ × G E s₂) × G E s', sourceSumThetaIntegrand A U₁ U₂ (ν₀ i) (a₁ i * a₂ i) (b₁ i) f₁ f₂ x w q
          ∂(U₁.quotMeasure.prod U₂.quotMeasure).prod A.quotMeasure =
        κ * ∫ g : G E s₂, f₂ g * pairTransposedLift U₂ A (a₂ i) (b₂ i) P₂ (Pi.single x.toCols₂ 1)
          e e₂ (pairLift U₁ A (a₁ i) (b₁ i) P₁ (Pi.single x.toCols₁ 1) e₁ e f₁) g
          ∂U₂.quotMeasure := by
  -- A case is a member of the family, an onto matrix and a form on each `Uᵢ`.
  let Case : Type _ := Σ i : I, {x : Matrix n' (n₁ ⊕ n₂) (𝔪 i).ResidueRing // HasLeftInv xᵀ} ×
    U₁.Form e₁ × U₂.Form (star e₂)
  let μA : Measure ((G E s₁ × G E s₂) × G E s') :=
    (U₁.quotMeasure.prod U₂.quotMeasure).prod A.quotMeasure
  let F : Case → PairFock E (s₁ ⊕ᵥ s₂) s' → (G E s₁ × G E s₂) × G E s' → ℂ :=
    fun ⟨i, x, f₁, f₂⟩ ↦ sourceSumThetaIntegrand A U₁ U₂ (ν₀ i) (a₁ i * a₂ i) (b₁ i) f₁ f₂ x.val
  let path : Case → ℂ := fun ⟨i, x, f₁, f₂⟩ ↦
    ∫ h, pairLift U₁ A (a₁ i) (b₁ i) P₁ (Pi.single x.val.toCols₁ 1) e₁ e f₁ h *
      pairLift U₂ A (a₂ i) (b₂ i) P₂ (Pi.single x.val.toCols₂ 1) (star e₂) (star e) f₂ h
      ∂A.quotMeasure
  have hf₁ (f : U₁.Form e₁) : f.val ∈ U₁.RapidAutomorphicForm := f.prop.mem_rapidAutomorphicForm h₁.isCuspKernel
  have hf₂ (f : U₂.Form (star e₂)) : f.val ∈ U₂.RapidAutomorphicForm :=
    f.prop.mem_rapidAutomorphicForm h₂.isCuspKernel
  have h_int : ∀ (j : Case) (P : MvPolynomial (InfinitePlace E × n' × (n₁ ⊕ n₂)) ℂ),
      Integrable (F j (polyVector _ P)) μA := fun ⟨i, x, f₁, f₂⟩ P ↦
    integrable_sourceSumThetaIntegrand A U₁ U₂ _ _ _ (h𝔪 i) (hf₁ f₁) (hf₂ f₂) x.prop
      fun N ↦ fockMoment_polyVector_ne_top N P
  -- A polynomial is a sum of products `Q₁ Q₂` of polynomials on `(U₁, A)` and `(U₂, A)`.
  have h_poly (Q : MvPolynomial (InfinitePlace E × n' × (n₁ ⊕ n₂)) ℂ) :
      ∃ r : ℂ, ∀ j : Case, ∫ q, F j (polyVector _ Q) q ∂μA = r * path j := by
    refine Submodule.mul_induction_on (mem_rename_range_mul (Prod.map id (Prod.map id Sum.inl))
      (Prod.map id (Prod.map id Sum.inr)) (by simp) Q) ?_ ?_
    · rintro _ ⟨Q₁, rfl⟩ _ ⟨Q₂, rfl⟩
      -- The lifts with `Q₁`, `Q₂` are real averages of the lifts along the edges, and averaging
      -- multiplies the pairing on `A` by a number fixed by the real data.
      obtain ⟨α₁, h_lift₁⟩ := h₁.exists_lift_eq_realConv Q₁
      obtain ⟨α₂, h_lift₂⟩ := h₂.exists_lift_eq_realConv Q₂
      let h_avg := integral_realConv_mul_realConv A h₁.isCuspKernel_star α₁ α₂
      let r := realConvPairingCoeff e α₁ α₂
      refine ⟨r, fun ⟨i, x, f₁, f₂⟩ ↦ ?_⟩
      refine (integral_sourceSumThetaIntegrand A U₁ U₂ (ν₀ i) (hb i) (h_int ⟨i, x, f₁, f₂⟩ _)).trans ?_
      rw [h_lift₁, h_lift₂, h_avg]
    · rintro Q Q' ⟨r, hr⟩ ⟨r', hr'⟩
      refine ⟨r + r', fun j ↦ ?_⟩
      rw [map_add, add_mul, ← hr j, ← hr' j, ← integral_add (h_int j Q) (h_int j Q')]
      obtain ⟨i, x, f₁, f₂⟩ := j
      simp only [F, sourceSumThetaIntegrand_add, Pi.add_apply]
  -- The integral is Lipschitz in the real datum, so the relation passes from polynomials to `w`.
  let value (j : Case) : ℂ := ∫ q, F j w q ∂μA
  have h_span : value ∈ Submodule.span ℂ {path} := by
    refine mem_span_of_forall_polyVector (Λ := fun j v ↦ ∫ q, F j v q ∂μA)
      (fun ⟨i, x, f₁, f₂⟩ ↦ ?_) h_poly hw
    exact ⟨sourceSumThetaMoment A U₁ U₂ _ _, sourceSumThetaIntegralBound A U₁ U₂ _ _ f₁ f₂ x.val,
      norm_integral_sourceSumThetaIntegrand_sub_le A U₁ U₂ _ _ _ (h𝔪 i) (hf₁ f₁) (hf₂ f₂) x.prop⟩
  have h_coeff : ∃ κ : ℂ, ∀ j : Case, value j = κ * path j := by
    by_cases h : ∃ j : Case, path j ≠ 0
    · obtain ⟨j₀, hj₀⟩ := h
      exact ⟨proportionalityCoeff value path j₀, proportionalityCoeff_spec hj₀ h_span⟩
    · have h_zero : path = 0 := funext fun j ↦ not_ne_iff.mp (fun hj ↦ h ⟨j, hj⟩)
      have hv_zero : value = 0 := by simpa [h_zero] using h_span
      exact ⟨0, fun j ↦ by simp [hv_zero]⟩
  obtain ⟨κ, hκ⟩ := h_coeff
  refine ⟨κ, fun i x hx f₁ f₂ ↦ (hκ ⟨i, ⟨x, hx⟩, f₁, f₂⟩).trans (congrArg (κ * ·) ?_)⟩
  -- the lift from `U₂` to `A` is adjoint to the transposed lift
  obtain ⟨h_arrow, -⟩ := h₂.isArrow (S := U₂) (T := A) (Ψ := Pi.single x.toCols₂ 1) i
  exact h_arrow.integral_mul_formLift_swap (h₂.isArrow_swap i) f₂ _

/-- Let `U₁`, `U₂`, `A` be hermitian spaces, `I` a set and, for `i` in `I`, let `(a₁ i, b₁ i)`,
`(a₂ i, b₂ i)` be the characters of `[U(1)]` on the pairs `(U₁, A)`, `(U₂, A)`. Let these pairs be
edges `e₁ → e` and `ē₂ → ē` (`IsPairEdge`): with the real data of the polynomials `P₁`, `P₂`, theta
integrals lift forms of the first type to forms of the second, a bar being complex conjugation. Take
the lift from `U₁` to `A` followed by the transposed lift to `U₂`, the data modulo `𝔪` being the
indicator functions of the two column blocks of a matrix `x` with rows `n'`, the index set of `A`.
Replacing `x` by `g x` multiplies this map by `χ (det g)`, if `(a₁ i * a₂ i)⁻¹` is tame for
`(𝔪, χ)`: it has some weight `μ` at the infinite places, and its tame part is nontrivial exactly at
the places dividing `𝔪 ≠ 1` and defines `χ` on the residue ring. -/
lemma pairTransposedLift_comp_pairLift_mul (h₁ : IsPairEdge a₁ b₁ e₁ e P₁)
    (h₂ : IsPairEdge a₂ b₂ (star e₂) (star e) P₂) (i : I) {𝔪 : Modulus E} {μ : InfinitePlace E → ℤ}
    {χ : MulChar 𝔪.ResidueRing ℂ} (h_tame : IsTameFor 𝔪 (a₁ i * a₂ i)⁻¹ μ χ)
    (g : GL n' 𝔪.ResidueRing) (x : Matrix n' (n₁ ⊕ n₂) 𝔪.ResidueRing) :
    pairTransposedLift U₂ A (a₂ i) (b₂ i) P₂ (Pi.single (g.val * x).toCols₂ 1) e e₂ ∘ₗ
        pairLift U₁ A (a₁ i) (b₁ i) P₁ (Pi.single (g.val * x).toCols₁ 1) e₁ e =
      χ g.val.det • (pairTransposedLift U₂ A (a₂ i) (b₂ i) P₂ (Pi.single x.toCols₂ 1) e e₂ ∘ₗ
        pairLift U₁ A (a₁ i) (b₁ i) P₁ (Pi.single x.toCols₁ 1) e₁ e) := by
  -- Translate the lifted form by the inverse of an integral point `k` of `U(A)` with residue `g`.
  ext1 f
  let k : Gf E n' := liftMod g
  let lifted : A.Form e := pairLift U₁ A (a₁ i) (b₁ i) P₁ (Pi.single (g.val * x.toCols₁) 1) e₁ e f
  have h_char : χ g.val.det = (a₂ i)⁻¹.val (detFin s' k) * (a₁ i)⁻¹.val (detFin s' k) := by
    simpa [mul_comm] using (h_tame.apply_det (s := s') (liftMod g)).symm
  have h_first : A.formRep e k⁻¹ lifted = ((a₁ i)⁻¹.val (detFin s' k) : ℂ) •
      pairLift U₁ A (a₁ i) (b₁ i) P₁ (Pi.single x.toCols₁ 1) e₁ e f := by
    simpa only [map_one, Module.End.one_apply] using (h₁.isArrow i).left.formRep_formLift_of_eq_smul
      (pairWeil_modDatum_single_mul_left U₁ A (a₁ i) (b₁ i) g x.toCols₁ _) f
  have h_second :
      pairTransposedLift U₂ A (a₂ i) (b₂ i) P₂ (Pi.single (g.val * x.toCols₂) 1) e e₂ lifted =
        ((a₂ i)⁻¹.val (detFin s' k) : ℂ) •
          pairTransposedLift U₂ A (a₂ i) (b₂ i) P₂ (Pi.single x.toCols₂ 1) e e₂
            (A.formRep e k⁻¹ lifted) := by
    simpa only [map_one, Module.End.one_apply] using (h₂.isArrow_swap i).formRep_formLift_of_eq_smul
      (pairWeil_modDatum_single_mul_left U₂ A (a₂ i) (b₂ i) g x.toCols₂ _) lifted
  rw [h_first, map_smul, smul_smul, ← h_char] at h_second
  -- the column blocks of `g * x` are by definition `g` times those of `x`
  exact h_second

/-- Let `A'`, `U₁`, `U₂` be hermitian spaces, `I` a set and, for `i` in `I`, let `(b₁' i, a₁' i)`,
`(b₂' i, a₂' i)` be the characters of `[U(1)]` on the pairs `(A', U₁)`, `(A', U₂)`. Let these pairs
be edges `ē' → ē₁` and `e' → e₂` (`IsPairEdge`): with the real data of the polynomials `P₁'`, `P₂'`,
theta integrals lift forms of the first type to forms of the second, a bar being complex
conjugation. Take the transposed lift from `U₁` to `A'` followed by the lift to `U₂`, the data
modulo `𝔪` being the indicator functions of the two row blocks of a matrix `y` with columns `n`,
the index set of `A'`. Replacing `y` by `y g` multiplies this map by `χ (det g)`, if
`(a₁' i * a₂' i)⁻¹` is tame for `(𝔪, χ)`: it has some weight `μ` at the infinite places, and its
tame part is nontrivial exactly at the places dividing `𝔪 ≠ 1` and defines `χ` on the residue
ring. -/
lemma pairLift_comp_pairTransposedLift_mul (h₁ : IsPairEdge b₁' a₁' (star e') (star e₁) P₁')
    (h₂ : IsPairEdge b₂' a₂' e' e₂ P₂') (i : I) {𝔪 : Modulus E} {μ : InfinitePlace E → ℤ}
    {χ : MulChar 𝔪.ResidueRing ℂ} (h_tame : IsTameFor 𝔪 (a₁' i * a₂' i)⁻¹ μ χ)
    (g : GL n 𝔪.ResidueRing) (y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing) :
    pairLift A' U₂ (b₂' i) (a₂' i) P₂' (Pi.single (y * g.val).toRows₂ 1) e' e₂ ∘ₗ
        pairTransposedLift A' U₁ (b₁' i) (a₁' i) P₁' (Pi.single (y * g.val).toRows₁ 1) e₁ e' =
      χ g.val.det • (pairLift A' U₂ (b₂' i) (a₂' i) P₂' (Pi.single y.toRows₂ 1) e' e₂ ∘ₗ
        pairTransposedLift A' U₁ (b₁' i) (a₁' i) P₁' (Pi.single y.toRows₁ 1) e₁ e') := by
  -- Translate the transposed lift of `f` by an integral point `k` of `U(A')` with residue `g`.
  ext1 f
  let k : Gf E n := liftMod g
  let lifted : A'.Form e' :=
    pairTransposedLift A' U₁ (b₁' i) (a₁' i) P₁' (Pi.single (y.toRows₁ * g.val) 1) e₁ e' f
  have h_char : χ g.val.det = (a₂' i)⁻¹.val (detFin s k) * (a₁' i)⁻¹.val (detFin s k) := by
    simpa [mul_comm] using (h_tame.apply_det (s := s) (liftMod g)).symm
  have h_first : A'.formRep e' k lifted = ((a₁' i)⁻¹.val (detFin s k) : ℂ) •
      pairTransposedLift A' U₁ (b₁' i) (a₁' i) P₁' (Pi.single y.toRows₁ 1) e₁ e' f := by
    simpa only [map_one, Module.End.one_apply] using (h₁.isArrow_swap i).formRep_formLift_of_eq_smul
      (pairWeil_modDatum_single_mul_right A' U₁ (b₁' i) (a₁' i) g y.toRows₁ _) f
  have h_second :
      pairLift A' U₂ (b₂' i) (a₂' i) P₂' (Pi.single (y.toRows₂ * g.val) 1) e' e₂ lifted =
        ((a₂' i)⁻¹.val (detFin s k) : ℂ) • pairLift A' U₂ (b₂' i) (a₂' i) P₂'
          (Pi.single y.toRows₂ 1) e' e₂ (A'.formRep e' k lifted) := by
    simpa only [map_one, Module.End.one_apply] using (h₂.isArrow i).left.formRep_formLift_of_eq_smul
      (pairWeil_modDatum_single_mul_right A' U₂ (b₂' i) (a₂' i) g y.toRows₂ _) lifted
  rw [h_first, map_smul, smul_smul, ← h_char] at h_second
  -- the row blocks of `y * g` are by definition those of `y` times `g`
  exact h_second

/-- Let `A'`, `U₁`, `U₂` be hermitian spaces with signs `s`, `s₁`, `s₂`, let the characters
`(b₁' i, a₁' i)`, `(b₂' i, a₂' i)` of `[U(1)]` be attached to the pairs `(A', U₁)`, `(A', U₂)`, and
let these be edges `ē' → ē₁` and `e' → e₂` (`IsPairEdge`): with the real data of `P₁'`, `P₂'`, theta
integrals lift forms of the first type to forms of the second. For forms `f₁`, `f₂` on `U₁`, `U₂` of
types `e₁`, `ē₂`, the integral over the adelic unitary group of `A'`, for its quotient measure
`quotMeasure`, of the product of the transposed lifts of `f₁` and `f₂` is the pairing on `U₂` of
`f₂` with the transposed lift of `f₁` to `A'` followed by the lift to `U₂`. -/
lemma integral_transposedLift_mul_transposedLift (h₁ : IsPairEdge b₁' a₁' (star e') (star e₁) P₁')
    (h₂ : IsPairEdge b₂' a₂' e' e₂ P₂') (i : I) {𝔪 : Modulus E} (Ψ₁ : Matrix n₁ n 𝔪.ResidueRing → ℂ)
    (Ψ₂ : Matrix n₂ n 𝔪.ResidueRing → ℂ) (f₁ : U₁.Form e₁) (f₂ : U₂.Form (star e₂)) :
    ∫ h : G E s, lift (pairThetaKer A' U₁ (b₁' i) (a₁' i)).swap
          (modDatum A' U₁ 𝔪 Ψ₁ (polyVector (realSigns E (homSigns s s₁)) P₁')) f₁ h *
        lift (pairThetaKer A' U₂ (b₂' i) (a₂' i)).swap
          (modDatum A' U₂ 𝔪 Ψ₂ (polyVector (realSigns E (homSigns s s₂)) P₂')) f₂ h
        ∂A'.quotMeasure =
      ∫ g : G E s₂, f₂ g * pairLift A' U₂ (b₂' i) (a₂' i) P₂' Ψ₂ e' e₂
        (pairTransposedLift A' U₁ (b₁' i) (a₁' i) P₁' Ψ₁ e₁ e' f₁) g ∂U₂.quotMeasure := by
  obtain ⟨h_lift, h_descent⟩ := h₂.isArrow (S := A') (T := U₂) (Ψ := Ψ₂) i
  rw [h_lift.integral_mul_formLift_swap h_descent, (h₁.isArrow_swap i).coe_formLift,
    h_descent.coe_formLift]

/-- Let `A'`, `U₁`, `U₂` be hermitian spaces with pairs `(A', U₁)`, `(A', U₂)` that are edges
`star e' → star e₁`, `e' → e₂` for the characters `(b₁' i, a₁' i)`, `(b₂' i, a₂' i)` of `[U(1)]`.
Let `b₁' i * ν₀ = b₂' i`, let `𝔪 ≠ 1`, let `Ψ'` vanish off the left invertible matrices, and let the
forms `f₁`, `f₂` of types `e₁`, `star e₂` be rapidly decreasing (`RapidAutomorphicForm`). Here
`targetSumThetaIntegrand` at `y` is the theta kernel of `(A', U₁ ⊕ U₂)` for the point datum at `y` with real
part the Fock vector of `P₁' P₂'`, the variables renamed to the two row blocks by `renameRowsCols`,
times `f₁`, `f₂` and `ν₀ ∘ det`. The integral over `U₁ × U₂` and `A'` (quotient measures) of its sum
over `y`, weighted by `Ψ'`, is the sum, weighted by `Ψ'`, of the pairings of `f₂` with the
transposed lift of `f₁` to `A'` followed by the lift to `U₂`.
Formerly `integral_integral_sum_downIntegrand`. -/
lemma integral_integral_sum_targetSumThetaIntegrand (h₁ : IsPairEdge b₁' a₁' (star e') (star e₁) P₁')
    (h₂ : IsPairEdge b₂' a₂' e' e₂ P₂') (i : I) {ν₀ : AutChar E} (hb : b₁' i * ν₀ = b₂' i)
    {𝔪 : Modulus E} (h𝔪 : Nonempty 𝔪.places) {Ψ' : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing → ℂ}
    (hΨ' : ∀ y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing, Ψ' y ≠ 0 → HasLeftInv y) {f₁ : U₁.Form e₁}
    {f₂ : U₂.Form (star e₂)} (hf₁ : f₁.val ∈ U₁.RapidAutomorphicForm) (hf₂ : f₂.val ∈ U₂.RapidAutomorphicForm) :
    ∫ g : G E s₁ × G E s₂, ∫ h : G E s, ∑ y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing,
        Ψ' y • targetSumThetaIntegrand A' U₁ U₂ ν₀ (a₁' i * a₂' i) (b₁' i) f₁ f₂ y
          (polyVector (realSigns E (homSigns s (s₁ ⊕ᵥ s₂)))
            (renameRowsCols Sum.inl id P₁' * renameRowsCols Sum.inr id P₂')) (g, h)
        ∂A'.quotMeasure ∂U₁.quotMeasure.prod U₂.quotMeasure =
      ∑ y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing, Ψ' y • ∫ g : G E s₂, f₂ g *
        pairLift A' U₂ (b₂' i) (a₂' i) P₂' (Pi.single y.toRows₂ 1) e' e₂
          (pairTransposedLift A' U₁ (b₁' i) (a₁' i) P₁' (Pi.single y.toRows₁ 1) e₁ e' f₁) g
        ∂U₂.quotMeasure := by
  let v : PairFock E s (s₁ ⊕ᵥ s₂) :=
    polyVector _ (renameRowsCols Sum.inl id P₁' * renameRowsCols Sum.inr id P₂')
  have hv : IsSchwartzVector v := fun N ↦ fockMoment_polyVector_ne_top N _
  have h_int (y : Matrix (n₁ ⊕ n₂) n 𝔪.ResidueRing) (hy : Ψ' y ≠ 0) :
      Integrable (targetSumThetaIntegrand A' U₁ U₂ ν₀ (a₁' i * a₂' i) (b₁' i) f₁ f₂ y v)
        ((U₁.quotMeasure.prod U₂.quotMeasure).prod A'.quotMeasure) :=
    integrable_targetSumThetaIntegrand A' U₁ U₂ ν₀ (a₁' i * a₂' i) (b₁' i) h𝔪 hf₁ hf₂ (hΨ' y hy) hv
  refine integral_integral_sum_eq h_int fun y hy ↦ ?_
  rw [integral_targetSumThetaIntegrand A' U₁ U₂ ν₀ hb (h_int y hy),
    integral_transposedLift_mul_transposedLift _ _ _ h₁ h₂]

variable (e e' e₁ e₂ a₁ a₂ b₁ b₂ a₁' a₂' b₁' b₂' P₁ P₂ P₁' P₂') in
/-- A family of squares with the same real data. The corners are spaces `U₁`, `U₂`, `A`, `A'` with
signs `s₁`, `s₂`, `s'`, `s`, and `W = U₁ ⊕ U₂`. The pairs `(U₁, A)`, `(U₂, A)`, `(A', U₁)`,
`(A', U₂)` carry the characters `(a₁, b₁)`, `(a₂, b₂)`, `(b₁', a₁')`, `(b₂', a₂')`, which depend on
the member `i` of the family, and the polynomials `P₁`, `P₂`, `P₁'`, `P₂'`. For a character `α` of
`[U(1)]`, `α.baseChange` is the Hecke character `x ↦ α (x / x̄)`, and the splitting character of a
space of rank `m` that carries `α` is `α.spaceChar m = α.baseChange * υ⁻¹ ^ m`. -/
structure IsSquare (gap : ℕ) (μ : InfinitePlace E → ℤ) (𝔪 : I → Modulus E) (ν : I → AutChar E)
    (χ : ∀ i : I, MulChar (𝔪 i).ResidueRing ℂ) : Prop where
  /-- `W` has as many negative signs as `A` and `A'` together. -/
  negCount_eq : negCount (s₁ ⊕ᵥ s₂) = negCount s' + negCount s
  /-- The ranks of `A` and `A'` differ by `2 gap`. -/
  card_eq : card n' = card n + 2 * gap
  /-- The common space and weights satisfy the exchange inequalities. -/
  exchangeRange : RankBoundsFromWeightAndSignature (s₁ ⊕ᵥ s₂) μ
  /-- The character `ν i` of `[U(1)]` is tame of weight `μ` for `(𝔪 i, χ i)`. -/
  tame (i : I) : IsTameFor (𝔪 i) (ν i) μ (χ i)
  /-- The pair `(U₁, A)` is an edge `e₁ → e`. -/
  edge₁ : IsPairEdge a₁ b₁ e₁ e P₁
  /-- The pair `(U₂, A)` is an edge `ē₂ → ē`. -/
  edge₂ : IsPairEdge a₂ b₂ (star e₂) (star e) P₂
  /-- The pair `(A', U₁)` is an edge `ē' → ē₁`. -/
  edge₁' : IsPairEdge b₁' a₁' (star e') (star e₁) P₁'
  /-- The pair `(A', U₂)` is an edge `e' → e₂`. -/
  edge₂' : IsPairEdge b₂' a₂' e' e₂ P₂'
  /-- On the side of `A`, the splitting characters of `U₁`, `U₂` multiply to `ν̃⁻¹`, the inverse
  base change of `ν`. -/
  spaceChar_mul_up (i : I) : (a₁ i).spaceChar (card n₁) * (a₂ i).spaceChar (card n₂) =
    (ν i).baseChange⁻¹
  /-- The product of the splitting characters for `a₁'`, `a₂'` on the side of `A'` is `ν̃⁻¹`. -/
  spaceChar_mul_down (i : I) :
    (a₁' i).spaceChar (card n₁) * (a₂' i).spaceChar (card n₂) = (ν i).baseChange⁻¹
  /-- At `U₁`, the splitting characters of `A`, `A'` multiply to `ν̃⁻¹`. -/
  spaceChar_mul_first (i : I) : (b₁ i).spaceChar (card n') * (b₁' i).spaceChar (card n) =
    (ν i).baseChange⁻¹
  /-- The product of the splitting characters for `b₂`, `b₂'` at `U₂` is `ν̃⁻¹`. -/
  spaceChar_mul_second (i : I) :
    (b₂ i).spaceChar (card n') * (b₂' i).spaceChar (card n) = (ν i).baseChange⁻¹

end Edges

end Exchange

end
