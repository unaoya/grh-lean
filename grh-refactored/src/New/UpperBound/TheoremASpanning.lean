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
/-- A jointly invariant chain at free levels has a conjugate squared-norm
bound after restriction by an integral branching matrix and the level scalar. -/
private theorem weylNormSq_restrictedWeightedChainSum_le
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
    (hCoeff : ∑ t ∈ Ψ.support, ‖σ (Ψ t)‖ ≤ exp C)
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
      exp (B + (∑ j ∈ range m, row j) + ThetaLift.chainCombinationLogError K m C jet row +
        (L - (∑ τ : NumberField.InfinitePlace E, β τ : ℝ) * log N)) := by
  intro v scale
  have hChain : ThetaLift.ChainConjugateNormBound σ
      (Fintype.card (∀ j : Fin m, StdClasses (K j))) m Ψ
      (fun j ↦ exp (jet j)) (√(exp B)) v := by
    simpa [v, Finsupp.sum] using
      ThetaLift.chainConjugateNormBound_of_jointInvariance kernels
        hInv hFree (fun _ ↦ exp_nonneg _) hGrowth hφ (fun x ↦ sqrt_le_sqrt (hB x)) g
  have hJet : 2 * (ThetaLift.chainLogClassCount K m + C + ∑ j ∈ range m, jet j) =
      (∑ j ∈ range m, row j) + ThetaLift.chainCombinationLogError K m C jet row := by
    rw [ThetaLift.chainCombinationLogError, sum_sub_distrib, ← sum_div]
    ring
  have hSquare : weylNormSq (σ ∘ v) ≤
      exp (B + 2 * (ThetaLift.chainLogClassCount K m + C + ∑ j ∈ range m, jet j)) :=
    hChain.weylNormSq_le_exp Fintype.card_pos hCoeff
  rw [hJet, ← add_assoc] at hSquare
  calc
    _ ≤ exp (L - (∑ τ : NumberField.InfinitePlace E, β τ : ℝ) * log N) *
        weylNormSq (σ ∘ v) :=
      ThetaLift.weylNormSq_smul_mulVec_le_of_mul_star (σ : ℂ →+* ℂ) z N hz β br L hbr v
    _ ≤ exp (L - (∑ τ : NumberField.InfinitePlace E, β τ : ℝ) * log N) *
        exp (B + (∑ j ∈ range m, row j) + ThetaLift.chainCombinationLogError K m C jet row) :=
      mul_le_mul_of_nonneg_left hSquare (exp_nonneg _)
    _ = _ := by
      rw [← exp_add]
      congr 1
      ring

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

/-- In a chain whose levels reduce to one on a fixed family of places above
one prime, the rank bound makes every class stabiliser trivial. The full
family of level places may include additional places. -/
private theorem classAut_eq_bot_along_restricted_level_family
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
  obtain ⟨Ψ, hΨ, hSeesaw⟩ := h_scale (.one : (ClassField.TameChar D.E (D.M * D.N)))
  let J : ℝ := D.mainAmount - D.m * D.totalRemainder +
    2 * (∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p) + D.compositeLiftLogError
  obtain ⟨hWeak, hExpanded⟩ := hΨ.expandedChainDatum_isWeakChainDatum_and_compositeLift_eq
  let weak := ThetaLift.Seesaw.expandGluedChainDatum D.InitIndex D.piNPlaces D.N (D.ϱ + 1) Ψ
  let coeffLog := ThetaLift.expandedTranslationLogBound (stdSpace D.E (D.X D.m)) D.N D.m
    (seesawChainCoeffBound (residueMatrixCardBound D.M D.f (D.n D.m)) D.m D.ϱ)
  have hPos : 0 < seesawChainCoeffBound (residueMatrixCardBound D.M D.f (D.n D.m)) D.m D.ϱ *
      (D.N : ℝ) ^ (D.f * D.m * D.n D.m) := by
    have hM : 0 < D.M := NeZero.pos D.M
    have hR : 0 < residueMatrixCardBound D.M D.f (D.n D.m) := pow_pos hM _
    have hN : 0 < D.N := D.N_prime.pos
    unfold seesawChainCoeffBound
    positivity
  let chosen (j : ℕ) := levelOf (n := D.X j)
    (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) ⊥
  let K (j : ℕ) := lastRowCongruenceLevel (chosen j) D.piN
  let firstPlace (u : FinPlace.AbovePrimeDividing D.piM (D.levelPrime 0)) :
      (i : Fin 2) × FinPlace.AbovePrimeDividing D.piM (D.levelPrime i) := ⟨0, u⟩
  have hRank (j : ℕ) : Fintype.card (D.X j) = D.n j :=
    DiscreteSeries.card_columnBasisIndex (columnStageRank_pos D.k_pos D.t j)
  have hFree : ∀ j < D.m, ∀ g, classAut stdRatPoints (D.levelX j) g = ⊥ := by
    have h_card : Fintype.card (FinPlace.AbovePrimeDividing D.piM (D.levelPrime 0)) =
        Core.numInfPlaces D.E :=
      Parameters.card_abovePrimeDividing (D.levelPrime_modEq_one 0)
        (NumberFields.mul_star_eq_prime_mul_coprime D.piM_mul_star
          D.levelPrime_prime D.levelPrime_injective 0)
    have h_size (i : ℕ) (hi : i < D.m) : (2 * Fintype.card (D.X i)) ^ 2 < D.levelPrime 0 := by
      rw [hRank i]
      have h_rank : D.n i ≤ 4 * D.n D.m := (D.n_mono hi.le).trans (by omega)
      exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h_rank) 2).trans_lt
        D.nat_lt_of_hasLogBound
    exact classAut_eq_bot_along_restricted_level_family
      (FinPlace.ofAbovePrimeDividing D.piM D.levelPrime) firstPlace Subtype.val_injective h_card
      (fun w ↦ Parameters.q_eq_of_modEq_one (D.levelPrime_modEq_one 0) w.property.2)
      K (fun _ _ ↦ inf_le_left) h_size
  let jetExponent (j : ℕ) := ThetaLift.jetMapConjugateExponentAt
    (P.vacuumConjugateExponent D.towerExp (D.n (j + 1) * D.n j))
    (D.n j) (D.n (j + 1)) D.a (rankAt fun _ : D.Φ ↦ D.X (j + 1))
    (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) D.jetSize
  let rowSize (j : ℕ) := rowSizeSumAt (D.n j) (D.n (j + 1))
    (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) D.jetSize
  have hGrowth (σ : ℂ ≃+* ℂ) (t : D.Translations) (j : ℕ) :
      D.translateDatum t j ∈ (D.liftKernel ClassField.TameChar.one j).conjGrowth σ
        (exp (jetExponent j)) := by
    intro g g' ξ
    have h_pi : ‖σ (star (D.piMBar : P.K).val)‖ ^ 2 = D.M :=
      norm_embedding_sq_of_mul_star_eq_natCast
        (σ.toRingHom.comp (ComplexEmbedding.conjugate P.K.val.toRingHom)) (a := (D.piMBar : P.K))
        (by simpa [Data.M] using congrArg (algebraMap (𝓞 P.K) P.K) D.piMBar_mul_star)
    have h_exponent : jetMapConjugateExponentAt
        (P.vacuumConjugateExponent D.towerExp (Fintype.card (D.X (j + 1)) * Fintype.card (D.X j)))
        (Fintype.card (D.X j)) (Fintype.card (D.X (j + 1))) D.a (rankAt fun _ : D.Φ ↦ D.X (j + 1))
        (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a))
        (jetRowSize (D.M / P.bigOmega D.towerExp)) = jetExponent j := by
      simp only [jetExponent, hRank]
      rfl
    rw [← h_exponent]
    exact sqrt_weylNormSq_schurJet_finHeisenbergOp_le_exp P D.towerExp
      (D.isLiftWeight_columnCount j) σ (star (D.piMBar : P.K).val) D.M h_pi D.a (t j) g g' ξ
  have hMain :
      D.chainSize - #D.aPlaces * D.a * log D.N =
        D.mainAmount - D.m * D.totalRemainder +
          2 * (∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p) +
          ThetaLift.stirlingLevelExcess D.aPlaces D.N D.m D.a (D.jetSize D.a) D.mainPrimeSum := by
    have h_cancel : D.mainAmount - D.m * D.totalRemainder +
        2 * (∑ p ∈ D.smallNonsplitPrimes, D.gain p * log p) =
        D.m * #D.aPlaces * D.mainPrimeSum + D.m * D.k * ∑ τ : D.Φ, D.jetSize (D.weight τ) :=
      New.directionAmount_sub_remainder_add_two_mul_sum_gain_eq (d := P.d) D.a D.m D.k D.aPlaces
        D.placeOfInt D.weight D.jetSize D.mainPrimeSum (exp_pos D.logX₁) D.nat_le_of_hasLogBound
        (fun τ ↦ ⟨(D.weight_mem_Icc τ).1, D.le_of_hasLogBound⟩)
    rw [h_cancel, chainSize, ThetaLift.stirlingLevelExcess]
    ring
  have hRowSize : (∑ j ∈ range D.m, rowSize j) ≤ D.chainSize +
      rowSizeSlackAt D.m D.f (D.natB + D.offWeight) (D.n D.m) D.halfGap
      (rowSizeBoxCostAt (2 * D.a) (D.M / P.bigOmega D.towerExp)) := by
    have hq : 1 ≤ (D.M / P.bigOmega D.towerExp : ℝ) := D.le_of_hasLogBound
    have h_cost := ThetaLift.sum_tower_rowSizeSumAt_le D.aPlaces D.a D.k D.t D.m D.halfGap
      (D.natB + D.offWeight) D.weight (D.M / P.bigOmega D.towerExp) hq
      (one_lt_rank_of_liftBounds D.ten_thousand_le_m D.hundred_mul_m_le_k)
      D.k_add_t_add_one_le_halfGap
      (show D.m * D.gap + D.halfGap ≤ D.halfGap ^ 2 from D.nat_le_of_hasLogBound)
      D.weight_le_natB_add_offWeight D.nat_le_of_hasLogBound
    have h_weight : (fun v ↦ liftWeightAt (D.weight v) D.halfGap 1) = D.liftWeight 1 := rfl
    have h_jet : jetRowSize (D.M / P.bigOmega D.towerExp) = D.jetSize := rfl
    rw [h_weight, h_jet] at h_cost
    exact h_cost
  let exponent (τ : D.Φ) := branchingWeightSumDiff (D.n D.m) (D.weightX D.m τ) (D.weightY τ)
  have hExponent (τ : D.Φ) : exponent τ =
      (firstRowExcessAt D.aPlaces D.a τ : ℤ) - D.m * D.halfGap :=
    branchingWeightSumDiff_eq_firstRowExcess_sub D.k D.t D.m (D.weight τ) D.halfGap
      (firstRowExcessAt D.aPlaces D.a τ) (D.weightX D.m τ) (D.weightY τ) D.k_pos D.k_even
      (fun _ ↦ D.two_mul_weightX D.m τ) (fun _ ↦ D.two_mul_weightY τ)
  have hSumExponent : (∑ τ : D.Φ, exponent τ : ℝ) =
      #D.aPlaces * D.a - D.f * (D.m * D.halfGap) :=
    sum_branchingWeightSumDiff_eq D.aPlaces D.a D.m D.halfGap (D.n D.m) (D.weightX D.m) D.weightY hExponent
  have hUpper (φ : D.RamifiedSourceForm) (σ : ℂ ≃+* ℂ)
      (hShort : ∀ g, weylNormSq (σ ∘ ((φ : D.SourceForm) : D.FormX 0).val g) ≤ exp B)
      (y : Gf D.E (D.Y D.m)) :
      weylNormSq (σ ∘ (compositeLift ClassField.TameChar.one Ψ φ).val y) ≤ exp (B + J) := by
    have hCoeff : (∑ x ∈ weak.support, ‖σ (weak x)‖) ≤ exp coeffLog := by
      simp only [coeffLog, ThetaLift.expandedTranslationLogBound, hRank, exp_log hPos]
      exact hWeak.sum_norm_le rfl σ
    have hRestricted := weylNormSq_restrictedWeightedChainSum_le
      (D.liftKernel ClassField.TameChar.one) hWeak.isJointlyInvariant hFree σ jetExponent rowSize
      (fun t _ j _ ↦ hGrowth σ t j) hCoeff φ.val.prop hShort (Pi.mulSingle D.m (D.borderU y))
      (D.piN : D.E) D.N (by exact_mod_cast D.piN_mul_star) exponent D.branching
      D.branchingLogNormSqBound D.isBranchingMap_branching.weylNormSq_le
    rw [hExpanded φ]
    simp only [Pi.mulSingle_eq_same] at hRestricted
    refine hRestricted.trans ?_
    rw [hSumExponent]
    apply exp_le_exp.2
    unfold J compositeLiftLogError ThetaLift.restrictionLogError
    linarith only [hRowSize, hMain]
  let S := D.piNPlaces.attach
  have hBoxes : Fintype.card (D.X 0) * D.f + boxes (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (Fintype.card (D.X 0)) ≤
      D.k * D.f + D.f * D.a := by
    have hRankZero : Fintype.card (D.X 0) = D.k := (hRank 0).trans D.n_apply_zero
    have h : boxes (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a)) (Fintype.card (D.X 0)) ≤ D.f * D.a := by
      simpa using sum_le_card_nsmul univ _ D.a fun τ _ ↦
        sum_height_mul_columnCountsAt_le D.k D.t D.gap D.a D.aPlaces (D.liftWeight 1) τ hRankZero
    simpa only [hRankZero] using Nat.add_le_add_left h (D.k * D.f)
  have hRange : D.RamifiedSourceForm =
      (AutomorphicForm.centralDifferenceProduct (κ := (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a))) (e := D.lastEntry 0)
        (K := D.levelX 0) S D.scalingGenerator).range := by
    have hOp : D.ramifyingOp S = AutomorphicForm.centralDifferenceProduct S D.scalingGenerator := rfl
    rw [D.ramifiedSourceForm_eq_range, ← hOp]
    congr 2
  have h_card : #D.piNPlaces = D.f :=
    card_placesDividingLevelGenerator (Parameters.modEq_one_of_q₂_sq (P := P) (s := D.towerExp) D.N_modEq_one_q₂_sq) D.piN_mul_star
  have hThreshold : 4 ^ #S * (shortBasisConst D.E (D.X 0) (D.q₁ * P.d) : ℝ) ^
      (6 * (D.k * D.f + D.f * D.a)) ≤ exp B := by
    simpa only [S, card_attach, h_card, shortSpanningThreshold] using hB
  let _ : Fintype D.chosenGL := Fintype.ofFinite _
  let coeff (u : D.chosenGL) : ℂ := Nat.card D.chosenGL * D.e₀.coeff u
  let project (s : D.chosenGL) (z : ↥(D.PrincipalForm (D.spaceY 0))) (g : Gf D.E (D.Y D.m)) :=
    (D.Θ 1 (D.goodProjTranslate s z)) g
  let translate (s u : D.chosenGL) (g : Gf D.E (D.Y D.m)) :=
    g * ThetaLift.liftFirstBlockResidue (T := Fin D.t) (D.levelPlaces ClassField.TameChar.one) D.m (u * s)
  have hProject (s : D.chosenGL) (z : ↥(D.PrincipalForm (D.spaceY 0))) (g : Gf D.E (D.Y D.m)) :
      project s z g = ∑ u, coeff u • (D.lowerChain ClassField.TameChar.one z).val (translate s u g) := by
    change lowerChainAtLevel ClassField.TameChar.one (D.goodProjTranslate s z).val g = _
    rw [lowerChainAtLevel_goodProjTranslate_apply]
  let K_target := blockParabolicLevel (D.levelPlaces ClassField.TameChar.one).placeAt
    (blockNumber (R := D.RowIndex) (T := Fin D.t) D.m)
  have hSpan := ThetaLift.span_integral_with_bounded_projectedLifts_of_centralDifferences
    (κ₀ := (columnCountsAt D.k D.t D.gap (D.liftWeight 1) (firstRowExcessAt D.aPlaces D.a))) (e₀ := D.lastEntry 0) (K₀ := D.levelX 0)
    (B := B) (J := J) K_target S D.scalingGenerator
    (fun w _ ↦ mem_of_le_of_mem inf_le_left (D.scalarFin_scalingGenerator_mem_maxCompactAt w (D.X 0)))
    (hFree 0 (lt_of_lt_of_le (by decide : 0 < 2) D.two_le_m)) P.conductor_mem_differentIdeal hBoxes
    hThreshold D.RamifiedSourceForm hRange
    ((D.poincareAt g₀ t₀).comp D.RamifiedSourceForm.subtype) (D.lowerChain ClassField.TameChar.one)
    project coeff translate hProject scale (fun φ ↦ compositeLift ClassField.TameChar.one Ψ φ)
    hSeesaw hUpper
  refine eq_top_mono (span_mono ?_) hSpan
  rintro φ ⟨hInt, hBound⟩
  refine ⟨fun ι ↦ ?_, fun s σ ↦ ?_⟩
  · let : PadicPlace ι.1 := ι.place
    exact ⟨φ.val.prop, hInt ι.1⟩
  have hP : D.poincareAt g₀ t₀ (D.scaledInclusion scale φ) =
      (scale⁻¹).val • D.poincareAt g₀ t₀ φ := by simp [scaledInclusion]
  have hClass : Nat.card (StdClasses K_target) *
      (∑ u : D.chosenGL, ‖σ (coeff u)‖) ^ 2 ≤ D.projectedPoincareClassFactor := by
    simp only [coeff, map_mul, map_natCast, norm_mul, Complex.norm_natCast, ← mul_sum,
      projectedPoincareClassFactor]
    calc
      _ ≤ Nat.card (StdClasses K_target) *
          ((Nat.card D.chosenGL : ℝ) * Nat.card D.chosenGL) ^ 2 := by
        gcongr
        exact D.sum_norm_map_e₀_coeff_le_card σ univ
      _ = _ := by ring
  calc
    _ ≤ Nat.card (StdClasses K_target) *
        (∑ u : D.chosenGL, ‖σ (coeff u)‖) ^ 2 * exp (B + J) := by
      change classSum stdRatPoints K_target
        (fun g ↦ weylNormSq (σ ∘ project s (D.poincareAt g₀ t₀ (D.scaledInclusion scale φ)) g)) ≤ _
      rw [hP]
      exact hBound s σ
    _ ≤ D.projectedPoincareClassFactor * exp (B + J) :=
      mul_le_mul_of_nonneg_right hClass (exp_nonneg _)
    _ = exp (B + J + log D.projectedPoincareClassFactor) := by
      have h_class_pos : 0 < D.projectedPoincareClassFactor :=
        mul_pos (Nat.cast_pos.2 Nat.card_pos) (pow_pos (Nat.cast_pos.2 Nat.card_pos) _)
      rw [exp_add (B + J), exp_log h_class_pos, mul_comm]
    _ = _ := by
      dsimp [J]
      congr 1
      ring

end New.Data

end
