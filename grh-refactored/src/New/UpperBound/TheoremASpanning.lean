module

public import New.AutomorphicForm.SourceForms.Integrality
public import New.AutomorphicForm.SourceForms.RamifiedShortSpanning
public import New.UpperBound.ProjectedPoincareNorm
public import AutomorphicTheory.ThetaLift.Chains.ProjectedLiftSpanning
public import AutomorphicTheory.ThetaLift.Chains.ConjugateNorm
public import AutomorphicTheory.ThetaLift.Kernels.JetRowCosts

/-!
# Integral ramified forms with bounded projected lifts

The ramified source is spanned by integral forms whose projected lifts satisfy
the archimedean bound for every translate.
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

noncomputable section

open Finset Real Matrix NumberField in
/-- The restricted weighted chain has squared norm at most
`exp (B + ∑ row + chainCombinationLogError … (log C) … + L - (∑ β) log N)`,
where `C` bounds the conjugated coefficient sum. -/
theorem _root_.ThetaLift.weylNormSq_restrictedWeightedChainSum_le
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

open Finset Real in
/-- For a single translate the coefficient bound is one. The Schur term of
the jet size bound then splits into the weighted row lengths and the row costs. -/
private theorem jetSizeBound_eq_exp_jetMapConjugateExponentAt
    (P : Parameters) (s : ℕ) (n n' : Type) [Fintype n] [Fintype n']
    (κ : P.Φ s → ℕ → ℕ) (L : ℕ) (q : ℝ) :
    P.jetSizeBound s n n' 1 (L + 1) (schurGrowthExponent n n' κ (L + 1) (log q)) =
      exp (ThetaLift.jetMapConjugateExponentAt
        (P.vacuumConjugateExponent s (Fintype.card n' * Fintype.card n))
        (Fintype.card n) (Fintype.card n') L (rankAt fun _ : P.Φ s ↦ n') κ (jetRowSize q)) := by
  rw [Parameters.jetSizeBound, schurGrowthExponent, Fintype.card_prod (P.Φ s), Fintype.card_prod]
  have h_rank : rankAt (fun _ : P.Φ s ↦ n') = fun _ ↦ Fintype.card n' := rfl
  rw [jetMapConjugateExponentAt, h_rank]
  simp [rowSizeSumAt, jetRowSize, add_assoc, sum_add_distrib]

open Finset Matrix Real UnitaryGroups.Space in
/-- The conjugate growth exponent of a Schur jet of a translated integral
vacuum is the sum of the vacuum term, the variable count, and the row costs. -/
private theorem sqrt_weylNormSq_schurJet_finHeisenbergOp_le_exp
    (P : Parameters) (s : ℕ) {n n' : Type} [Fintype n] [DecidableEq n]
    [Fintype n'] [DecidableEq n']
    {ea eb e : P.Φ s → ℤ} {a b : AutChar (P.E s)}
    {ψ ψ' : (w : FinPlace (P.E s)) → MulChar (ResField w) ℂ}
    [AutChar.HasWeight a ea ψ] [AutChar.HasWeight b eb ψ']
    {κ : P.Φ s → ℕ → ℕ} (hκ : IsLiftWeight n n' κ eb e)
    (σ : ℂ ≃+* ℂ) (c : ℂ) (q : ℝ) (hq : ‖σ c‖ ^ 2 = q) (L : ℕ)
    (x : n' × n → 𝔸f (P.E s)) (g : Gf (P.E s) n) (h : Gf (P.E s) n')
    (ξ : WeylIndex n κ → ℂ) :
    let V := (stdSpace (P.E s) n).hom (stdSpace (P.E s) n')
    let exponent := ThetaLift.jetMapConjugateExponentAt
      (P.vacuumConjugateExponent s (Fintype.card n' * Fintype.card n))
      (Fintype.card n) (Fintype.card n') L (rankAt fun _ : P.Φ s ↦ n') κ
      (ThetaLift.jetRowSize (q / P.bigOmega s))
    √(weylNormSq (σ ∘ (schurJet κ (jetSeries V (c * P.jetScale s)
      (pairWeil (stdSpace (P.E s) n) (stdSpace (P.E s) n') a b ((1, g), 1, h)
        (V.finHeisenbergOp x (P.intVacuum V)))) *ᵥ ξ))) ≤
      exp exponent * √(weylNormSq (σ ∘ ξ)) := by
  intro V exponent
  refine (P.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination
    (a := a) (b := b) (c := c) (σ := σ)
    (P.isVacuumCombination_finHeisenbergOp V x) g h L.succPNat hκ ξ).trans_eq ?_
  rw [hq]
  exact congrArg (· * √(weylNormSq (σ ∘ ξ)))
    (jetSizeBound_eq_exp_jetMapConjugateExponentAt P s n n' κ L (q / P.bigOmega s))

/-- Each class has `classAut stdRatPoints (K j) g = ⊥` if its level reduces to one
on a fixed family of places above one prime and the squared rank is below that prime. -/
theorem classAut_eq_bot_along_restricted_level_family
    {E I J : Type} [Field E] [CMType E] [Nontrivial (NumberField.InfinitePlace E)]
    [Fintype I] [Fintype J] {n : ℕ → Type} [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
    (w : I → FinPlace E) (e : J → I) (h_inj : Function.Injective (w ∘ e))
    (h_card : Fintype.card J = Core.numInfPlaces E) {p m : ℕ} (h_q : ∀ i, (w (e i)).q = p)
    (K : ∀ j, Subgroup (Gf E (n j)))
    (h_level : ∀ j < m, K j ≤ levelOf (n := n j) w ⊥)
    (h_rank : ∀ j < m, (2 * Fintype.card (n j)) ^ 2 < p) :
    ∀ j < m, ∀ g, classAut stdRatPoints (K j) g = ⊥ := by
  intro j hj
  apply AutomorphicForm.classAut_eq_bot_of_sq_lt_common_residueCard h_inj h_card h_q (h_rank j hj)
  intro g hg
  obtain ⟨h_int, h_red⟩ := mem_levelOf.1 (h_level j hj hg)
  exact mem_levelOf.2 ⟨h_int, Subgroup.mem_bot.2
    (funext fun i ↦ congrFun (Subgroup.mem_bot.1 h_red) (e i))⟩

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

open Finset Real in
/-- The total row cost after subtracting the branching exponents at level `N`
is bounded by the prime main term, the row slack, and the long-row excess. -/
lemma _root_.ThetaLift.sum_rowSize_sub_branchingWeightSumDiff_mul_log_le
    {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Mul Φ]
    {d a k t m halfGap shortBound N : ℕ} [Fact d.Prime]
    (places : Finset Φ) (placeOfInt : ℤ → Φ) (weight : Φ → ℕ)
    (q primeMain : ℝ) {x₁ : ℝ} (hx : 0 < x₁) (hxa : ⌈x₁⌉₊ ≤ a)
    (h_weight : ∀ τ, (a : ℝ) / x₁ ≤ weight τ ∧ (weight τ : ℝ) ≤ a)
    (hq : 1 ≤ q) (hk : 1 < k) (h_even : Even k) (h_odd : Odd t)
    (h_gap : k + t + 1 ≤ halfGap)
    (h_slack : m * (2 * halfGap) + halfGap ≤ halfGap ^ 2)
    (h_short : ∀ τ, weight τ ≤ shortBound) (h_total : shortBound + halfGap ^ 2 ≤ a) :
    let rank := columnStageRank k t
    let long := firstRowExcessAt places a
    let liftWeight (τ : Φ) := liftWeightAt (weight τ) halfGap
    let columns := columnCountsAt k t (2 * halfGap) (fun τ ↦ liftWeight τ 1) long
    let col (τ : Φ) (p : ℕ) := highestWeightEntry (rank m) p
      (doubledColumnParameterAt k t (long τ) (liftWeight τ) p)
    let row (τ : Φ) (p : ℕ) := highestWeightEntry (rank m - 1) p
      (doubledRowParameterAt k t (targetParameterAt k (weight τ) halfGap) (liftWeight τ) p)
    let size (j : ℕ) := rowSizeSumAt (rank j) (rank (j + 1)) columns (jetRowSize q)
    let gain (p : ℕ) := gainAtPrime d p m k a places (fun e ↦ placeOfInt (-p ^ e)) weight
    (∑ j ∈ range m, size j) - (∑ τ : Φ, branchingWeightSumDiff (rank m) (col τ) (row τ) : ℝ) * log N ≤
      m * k * ClassField.directionAmount d a placeOfInt weight (jetRowSize q) -
        m * (∑ τ ∈ places, (weightedPrimeSum d a placeOfInt weight a τ - primeMain)) +
        2 * ∑ p ∈ range ⌈x₁⌉₊ with Nat.Prime p ∧ chiK d p ≠ 1, gain p * log p
        + rowSizeSlackAt m (Fintype.card Φ) shortBound (rank m) halfGap (rowSizeBoxCostAt (2 * a) q)
        + Fintype.card Φ * (m * halfGap) * log N
        + #places * (m * (jetRowSize q a - primeMain) - a * log N) := by
  intro rank long liftWeight columns col row size gain
  have h_rows := ThetaLift.sum_tower_rowSizeSumAt_le places a k t m halfGap shortBound weight q
    hq hk h_gap h_slack h_short h_total
  have h_exponent (τ : Φ) : branchingWeightSumDiff (rank m) (col τ) (row τ) =
      (long τ : ℤ) - m * halfGap :=
    branchingWeightSumDiff_eq_firstRowExcess_sub k t m (weight τ) halfGap (long τ)
      (col τ) (row τ) (Nat.zero_lt_of_lt hk) h_even
      (two_mul_highestWeightEntry_doubledColumnParameterAt h_even h_odd (long τ) (liftWeight τ) m)
      (two_mul_highestWeightEntry_doubledRowParameterAt (Nat.zero_lt_of_lt hk) h_even h_odd
        h_gap (weight τ) (long τ) m)
  have h_branch := sum_branchingWeightSumDiff_eq places a m halfGap (rank m) col row h_exponent
  have h_cancel := New.directionAmount_sub_remainder_add_two_mul_sum_gain_eq (d := d)
    a m k places placeOfInt weight (jetRowSize q) primeMain hx hxa h_weight
  change (∑ j ∈ range m, size j) ≤ _ at h_rows
  rw [h_branch]
  calc
    _ ≤ _ - (#places * a - Fintype.card Φ * (m * halfGap)) * log N :=
      sub_le_sub_right h_rows _
    _ = _ := by linear_combination -h_cancel

/-! ## Standard data -/

namespace New.Data

open Submodule Module Real Finset LevelPlaces.LevelForm Parameters UnitaryGroups.Space Stirling

variable {P : Parameters} (D : Data P) {scale : ℂˣ}
variable {g₀ : GInf D.E (D.signsY 0)}
  {t₀ : (WeylIndex (D.X 0) (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) → ℂ) →ₗ[ℂ] ℂ}
  (h_scale : IsSeesawScale t₀ g₀ scale)

include h_scale in
open NumberField in
/-- Integral ramified forms whose projected lifts have squared norm at most
`exp (mainAmount - m * totalRemainder + 2 * (∑ p, gain p * log p) +
  B + compositeLiftLogError + log projectedPoincareClassFactor)` for every translate and
complex conjugate span the ramified source when `exp B` covers the short-basis threshold. -/
theorem span_setOf_normSqAt_projectedPoincare_le_eq_top (B : ℝ)
    (hB : D.shortSpanningThreshold ≤ exp B) :
    span ℂ {φ ∈ D.integralRamified | ∀ (s : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.projectedPoincareAt g₀ t₀ scale s φ)).normSqAt σ ≤
        exp (D.mainAmount - D.m * D.totalRemainder +
          2 * (∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p) + B + D.compositeLiftLogError +
          log D.projectedPoincareClassFactor)} = ⊤ := by
  classical
  let columns := columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)
  obtain ⟨Ψ, hΨ, hSeesaw⟩ := h_scale (.one : (ClassField.TameChar D.E (D.M * D.N)))
  let J : ℝ := D.mainAmount - D.m * D.totalRemainder +
    2 * (∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p) + D.compositeLiftLogError
  let Sₙ := D.piNPlaces
  have h_mod := Parameters.modEq_one_of_q₂_sq (P := P)
    (s := D.towerExp) D.N_modEq_one_q₂_sq
  have h_card : #Sₙ = D.f := card_placesDividingLevelGenerator h_mod D.piN_mul_star
  have h_atLevel (w : FinPlace D.E) (hw : ↑D.N ∈ w.asIdeal) : ↑D.M ∉ w.asIdeal := by
    simpa [← piM_mul_star, FinPlace.Divides, w.isPrime.mul_mem_iff_mem_or_mem] using
      (D.not_isChosen_of_N_mem hw)
  have h_m := D.m_eq_two_mul_varrho_add_two
  have h_rank (i : Fin (D.ϱ + 1)) :
      Fintype.card (D.InitIndex (2 * (i : ℕ) + 1) ⊕ Unit) ≤ D.n D.m :=
    (D.card_X (2 * (i : ℕ) + 1)).le.trans (D.n_mono (by omega))
  let coeffBound := seesawChainCoeffBound (residueMatrixCardBound D.M D.f (D.n D.m)) D.m D.ϱ
  let coeffLog := ThetaLift.expandedTranslationLogBound (stdSpace D.E (D.X D.m)) D.N D.m coeffBound
  have hCoeffPos : 0 < coeffBound := by
    have hM : 0 < D.M := NeZero.pos D.M
    unfold coeffBound seesawChainCoeffBound residueMatrixCardBound
    positivity
  have hCoeffLog : log (coeffBound * (D.N : ℝ) ^ (#Sₙ * D.n D.m * (D.ϱ + 1))) ≤ coeffLog := by
    have hN : 1 ≤ (D.N : ℝ) := by exact_mod_cast D.N_prime.one_lt.le
    have h_exp : #Sₙ * D.n D.m * (D.ϱ + 1) ≤ D.f * D.m * D.n D.m := by
      rw [h_card, mul_right_comm]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    simp only [coeffLog, ThetaLift.expandedTranslationLogBound, D.card_X]
    exact Real.log_le_log (mul_pos hCoeffPos (pow_pos (zero_lt_one.trans_le hN) _))
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN h_exp) hCoeffPos.le)
  have hFree (j : ℕ) (hj : j < D.m) (g : Gf D.E (D.X j)) :
      classAut stdRatPoints (D.levelX j) g = ⊥ := by
    have h_rank : Fintype.card (D.X j) ≤ 4 * D.n D.m := by
      rw [D.card_X]
      exact (D.n_mono hj.le).trans (by omega)
    exact AutomorphicForm.classAut_eq_bot_of_le_levelOf_twoPrimeDivisors D.levelPrime 0
      (D.levelPrime_modEq_one 0)
      (NumberFields.mul_star_eq_prime_mul_coprime D.piM_mul_star
        D.levelPrime_prime D.levelPrime_injective 0)
      ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h_rank) 2).trans_lt
        D.nat_lt_of_hasLogBound) inf_le_left g
  let jetExponent (j : ℕ) := ThetaLift.jetMapConjugateExponentAt
    (P.vacuumConjugateExponent D.towerExp (D.n (j + 1) * D.n j))
    (D.n j) (D.n (j + 1)) D.a (rankAt fun _ : D.Φ ↦ D.X (j + 1))
    columns D.jetSize
  let rowSize (j : ℕ) := rowSizeSumAt (D.n j) (D.n (j + 1))
    columns D.jetSize
  have hGrowth (σ : ℂ ≃+* ℂ) (t : D.Translations) (j : ℕ) :
      D.translateDatum t j ∈ (D.liftKernel ClassField.TameChar.one j).conjGrowth σ
        (exp (jetExponent j)) := by
    intro g g' ξ
    have h_pi : ‖σ (star (D.piMBar : P.K).val)‖ ^ 2 = D.M :=
      norm_embedding_sq_of_mul_star_eq_natCast
        (σ.toRingHom.comp (ComplexEmbedding.conjugate P.K.val.toRingHom)) (a := (D.piMBar : P.K))
        (by simpa [Data.M] using congrArg (algebraMap (𝓞 P.K) P.K) D.piMBar_mul_star)
    simpa only [D.card_X, jetExponent, h_pi, columns, ThetaLift.jetRowSize, Data.jetSize] using!
      sqrt_weylNormSq_schurJet_finHeisenbergOp_le_exp P D.towerExp
        (D.isLiftWeight_columnCount j) σ (star (D.piMBar : P.K).val) _ rfl D.a (t j) g g' ξ
  let exponent (τ : D.Φ) := branchingWeightSumDiff (D.n D.m) (D.weightX D.m τ) (D.weightY τ)
  have hBudget : (∑ j ∈ range D.m, rowSize j) - (∑ τ : D.Φ, exponent τ : ℝ) * log D.N ≤
      D.mainAmount - D.m * D.totalRemainder + 2 * (∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p) +
        rowSizeSlackAt D.m D.f (D.natB + D.offWeight) (D.n D.m) D.halfGap
          (rowSizeBoxCostAt (2 * D.a) (D.M / P.bigOmega D.towerExp)) +
        D.f * (D.m * D.halfGap) * log D.N +
        ThetaLift.stirlingLevelExcess D.aPlaces D.N D.m D.a (D.jetSize D.a) D.mainPrimeSum :=
    ThetaLift.sum_rowSize_sub_branchingWeightSumDiff_mul_log_le (d := P.d) (N := D.N)
      (shortBound := D.natB + D.offWeight) D.aPlaces D.placeOfInt D.weight (D.M / P.bigOmega D.towerExp)
      D.mainPrimeSum (exp_pos D.logX₁) D.nat_le_of_hasLogBound
      (fun τ ↦ ⟨(D.weight_mem_Icc τ).1, D.le_of_hasLogBound⟩) D.le_of_hasLogBound
      (one_lt_rank_of_liftBounds D.ten_thousand_le_m D.hundred_mul_m_le_k)
      D.k_even D.t_odd D.k_add_t_add_one_le_halfGap D.nat_le_of_hasLogBound
      D.weight_le_natB_add_offWeight D.nat_le_of_hasLogBound
  have hUpper (φ : D.RamifiedSourceForm) (σ : ℂ ≃+* ℂ)
      (hShort : ∀ g, weylNormSq (σ ∘ ((φ : D.SourceForm) : D.FormX 0).val g) ≤ exp B)
      (y : Gf D.E (D.Y D.m)) :
      weylNormSq (σ ∘ (compositeLift ClassField.TameChar.one Ψ φ).val y) ≤ exp (B + J) := by
    have hRestricted := ThetaLift.Seesaw.weylNormSq_restrictedGluedChain_le
      (D.liftKernel ClassField.TameChar.one)
      (isSplitLevel_placesDividingLevelGenerator h_mod D.piN_mul_star) h_m.symm h_rank h_atLevel
      (ClassField.TameChar.one : ClassField.TameChar D.E (D.M * D.N)).coprime.coprime_mul_left
      hΨ.toIsAdmissibleCoeffs hΨ.isInvariant rfl hCoeffPos hFree σ jetExponent rowSize
      (fun t j _ ↦ hGrowth σ t j) φ.val.prop hShort (Pi.mulSingle D.m (D.borderU y))
      (D.piN : D.E) (by exact_mod_cast D.piN_mul_star) exponent D.branching D.branchingLogNormSqBound
      (SchurModule.IsBranchingMap.weylNormSq_le D.isBranchingMap_branching)
    simp only [Pi.mulSingle_eq_same] at hRestricted
    refine hRestricted.trans (exp_le_exp.2 ?_)
    simp only [J, compositeLiftLogError, ThetaLift.restrictionLogError, ThetaLift.chainCombinationLogError]
    linarith only [hBudget, hCoeffLog]
  let S := Sₙ.attach
  have hBoxes : Fintype.card (D.X 0) * D.f + boxes columns (Fintype.card (D.X 0)) ≤
      D.k * D.f + D.f * D.a := by
    have hRankZero : Fintype.card (D.X 0) = D.k := (D.card_X 0).trans D.n_apply_zero
    have h : boxes columns (Fintype.card (D.X 0)) ≤ D.f * D.a := by
      simpa using sum_le_card_nsmul univ _ D.a fun τ _ ↦
        sum_height_mul_columnCountsAt_le D.k D.t D.gap D.a D.aPlaces (D.liftWeight 1) τ hRankZero
    simpa only [hRankZero] using Nat.add_le_add_left h (D.k * D.f)
  have hRange : D.RamifiedSourceForm =
      (AutomorphicForm.centralDifferenceProduct (κ := columns) (e := D.lastEntry 0)
        (K := D.levelX 0) S D.scalingGenerator).range := by
    have hOp : D.ramifyingOp S = AutomorphicForm.centralDifferenceProduct S D.scalingGenerator := rfl
    rw [D.ramifiedSourceForm_eq_range, ← hOp]
    congr 2
  have hThreshold : 4 ^ #S * (shortBasisConst D.E (D.X 0) (D.q₁ * P.d) : ℝ) ^
      (6 * (D.k * D.f + D.f * D.a)) ≤ exp B := by
    simpa only [S, card_attach, h_card, shortSpanningThreshold] using hB
  let _ : Fintype D.chosenGL := Fintype.ofFinite _
  let projCoeff (u : D.chosenGL) : ℂ := Nat.card D.chosenGL * D.e₀.coeff u
  let project (s : D.chosenGL) (z : ↥(D.PrincipalForm (D.spaceY 0))) (g : Gf D.E (D.Y D.m)) :=
    (D.Θ 1 (D.goodProjTranslate s z)) g
  let translate (s u : D.chosenGL) (g : Gf D.E (D.Y D.m)) :=
    g * ThetaLift.liftFirstBlockResidue (T := Fin D.t) (D.levelPlaces ClassField.TameChar.one) D.m (u * s)
  have hProject (s : D.chosenGL) (z : ↥(D.PrincipalForm (D.spaceY 0))) (g : Gf D.E (D.Y D.m)) :
      project s z g = ∑ u, projCoeff u • (D.lowerChain ClassField.TameChar.one z).val (translate s u g) := by
    change lowerChainAtLevel ClassField.TameChar.one (D.goodProjTranslate s z).val g = _
    let ϑ : ClassField.TameChar D.E (D.M * D.N) := .one
    let ρ := D.principalRep (D.spaceY 0)
    let rightTranslate := ThetaLift.liftFirstBlockResidue (R := RowBasisIndex (D.n 0) D.m)
      (T := Fin D.t) (D.levelPlaces ϑ) D.m
    have h_translate (u : D.chosenGL) (v : D.PrincipalForm (D.spaceY 0)) (a : Gf D.E (D.Y D.m)) :
        lowerChainAtLevel ϑ (ρ u v) a = lowerChainAtLevel ϑ v (a * rightTranslate u) :=
      congrArg (fun f ↦ f.val a) <|
        ThetaLift.algForm_firstBlockLift (R := RowBasisIndex (D.n 0) D.m) (T := Fin D.t)
          (D.levelPlaces ϑ) D.m ρ (lowerChain ϑ)
          (fun x l ↦ chainTamePart ϑ l ((D.levelPlaces ϑ).placeAt x))
          (fun a v k g hk h_tri h_first ↦ by
            have h := algFormRep_lowerChain ϑ a v k g hk h_tri h_first
            rw [AutomorphicForm.blockParabolicDetChar, AutomorphicForm.blockDiagonalDetChar_apply] at h
            exact h) u v
    exact ThetaLift.lift_scaledCentralProjection_translate_apply (ε := D.e₀) h_translate s z g
  let K_target := blockParabolicLevel (D.levelPlaces ClassField.TameChar.one).placeAt
    (blockNumber (R := D.RowIndex) (T := Fin D.t) D.m)
  have hSpan := ThetaLift.span_integral_with_bounded_projectedLifts_of_centralDifferences
    (κ₀ := columns) (e₀ := D.lastEntry 0) (K₀ := D.levelX 0)
    (B := B) (J := J) K_target S D.scalingGenerator
    (fun w _ ↦ mem_of_le_of_mem inf_le_left (AutomorphicForm.scalarFin_divStar_locIdele_mem_maxCompactAt (I := D.X 0) w.val
      (localUnitOfNatResidueNeZero w.val (D.scalingResidue w) (D.scalingResidue_spec w).2.1)))
    (hFree 0 (lt_of_lt_of_le (by decide : 0 < 2) D.two_le_m)) P.conductor_mem_differentIdeal hBoxes
    hThreshold D.RamifiedSourceForm hRange
    ((D.poincareAt g₀ t₀).comp D.RamifiedSourceForm.subtype) (D.lowerChain ClassField.TameChar.one)
    project projCoeff translate hProject scale (fun φ ↦ compositeLift ClassField.TameChar.one Ψ φ)
    hSeesaw hUpper
  refine eq_top_mono (span_mono ?_) hSpan
  rintro φ ⟨hInt, hBound⟩
  refine ⟨fun ι ↦ ?_, fun s σ ↦ ?_⟩
  · let : PadicPlace ι.1 := ι.place
    exact ⟨φ.val.prop, hInt ι.1⟩
  have hP : D.poincareAt g₀ t₀ (D.scaledInclusion scale φ) =
      (scale⁻¹).val • D.poincareAt g₀ t₀ φ := by simp [scaledInclusion]
  have hClass : Nat.card (StdClasses K_target) *
      (∑ u : D.chosenGL, ‖σ (projCoeff u)‖) ^ 2 ≤ D.projectedPoincareClassFactor :=
    D.isCentralProj_e₀.mul_sq_sum_norm_map_card_mul_coeff_le σ (Nat.cast_nonneg _)
  calc
    _ ≤ Nat.card (StdClasses K_target) *
        (∑ u : D.chosenGL, ‖σ (projCoeff u)‖) ^ 2 * exp (B + J) := by
      change classSum stdRatPoints K_target
        (fun g ↦ weylNormSq (σ ∘ project s (D.poincareAt g₀ t₀ (D.scaledInclusion scale φ)) g)) ≤ _
      rw [hP]
      exact hBound s σ
    _ ≤ D.projectedPoincareClassFactor * exp (B + J) :=
      mul_le_mul_of_nonneg_right hClass (exp_nonneg _)
    _ = exp (B + J + log D.projectedPoincareClassFactor) := by
      rw [exp_add (B + J), exp_log D.projectedPoincareClassFactor_pos, mul_comm]
    _ = _ := by
      dsimp [J]
      congr 1
      ring

end New.Data

end
