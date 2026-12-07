module

public import KeyTheorems.ChainVolume.ChainDeterminants.RallisProductDeterminant

/-!
# Existence form of the normalized chain reciprocal

The main proof uses the explicit reciprocal and its separate properties.
-/

@[expose] public section

open Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries
  MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil
open Exchange

noncomputable section

namespace ThetaLift

open Finset LinearMap Module Real

open Module LinearMap LevelPlaces.LevelForm in
/-- At the trivial twist, a constant stage allowance gives the uniform Rallis bound. -/
private lemma normalizedChainVolumeReciprocal_one_uniform_bound
    {E r n V A B : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Fintype A]
    [AddCommGroup V] [Module ℂ V] {m t : ℕ} {e : ℤ}
    {X : ↥(Icc 1 m) → Type}
    [∀ j, NormedAddCommGroup (X j)] [∀ j, InnerProductSpace ℂ (X j)] [∀ j, Module.Finite ℂ (X j)]
    (M : Set (FinPlace E)) (χ : ℕ → AutChar E) (O : ↥(Icc 1 m) → DescentPair E r n)
    (lift : ∀ j, X j →ₗ[ℂ] (O j).FormV) (T : ∀ j, End ℂ (O j).FormV)
    (H : ↥(Icc 1 m) → LiftHeckeFactors E A B)
    (h_factor : chainNormQRatioFactor m t e 1 M ∅ χ = 1)
    {e₀ : ∀ j, MonoidAlgebra ℂ ((O j).ChosenGL r)}
    (he : ∀ j, MatrixAlgebra.IsCentralProj (e₀ j))
    (h_dim : ∀ j, finrank ℂ (X j) = finrank ℂ V)
    (h_inj : ∀ j, Function.Injective (lift j))
    (h_span : ∀ j, (lift j).range ≤ Submodule.span ℂ {z | z ∈ ((O j).groupAlgAction (e₀ j)).range ∧
      ∃ a : FinPlace E → ℕ → ℂ, (O j).HasLiftHeckePolynomial z a})
    (h_orth : ∀ j (z : (lift j).range), (O j).IsOrthogonalToFalseLifts (e₀ j) (lift j).rangeᗮ (T j z))
    (h_inner : ∀ j (x : X j), x ≠ 0 → inner ℂ (lift j x) (T j (lift j x)) ≠ 0)
    {comparison : ℝ} (h_norm : ∀ (σ : ℂ ≃+* ℂ) j (z : (lift j).range),
      (T j z).normSqAt σ ≤ Real.exp comparison ^ 2 * z.1.normSqAt σ)
    {a : ↥(Icc 1 m) → A → ℝ} {heckeLog : ℝ}
    (h_main_ne : ∀ j i, (H j).main i ≠ 0)
    (h_main_norm : ∀ (σ : ℂ ≃+* ℂ) j i, ‖σ ((H j).main i)‖ ≤ Real.exp (a j i))
    (h_sum : ∀ j, 2 * ∑ i, a j i ≤ heckeLog)
    (h_lower : ∀ j, ∀ i ∈ (H j).lower, ((H j).pair i).1⁻¹.L M ((H j).pair i).2 ≠ 0) :
    let F := normalizedChainVolumeReciprocal V 1 M ∅ χ t e lift T H
    F ≠ 0 ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (F)‖ ≤
      Real.exp (chainReciprocalArchLogBound m (finrank ℂ V) comparison heckeLog) := by
  simpa only [sum_const, card_univ, Fintype.card_coe, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, chainReciprocalArchLogBound] using
    (normalizedChainVolumeReciprocal_one_ne_zero_and_norm_map_le (V := V)
      M χ O lift T H h_factor he h_dim h_inj h_span h_orth h_inner
      (comparison := fun _ ↦ comparison) h_norm h_main_ne h_main_norm h_sum h_lower)

open Multiplicative MatrixAlgebra Subgroup LevelPlaces.LevelForm ProductFormula _root_.Exchange in
open scoped ComplexOrder in
/-- The normalized reciprocal times the squared volume determinant is constant
over twists. The reciprocal at the trivial twist is nonzero and has an
archimedean bound. At each chosen good twist it has a bound at its finite prime.
The first-arrow sums and terminal level give the chain Gram identity. -/
theorem exists_normalizedChainVolumeReciprocal_of_rallis
    {E V W Row Tail : Type} [Field E] [CMType E] [WeilData E]
    [Fintype Row] [DecidableEq Row] [Fintype Tail] [DecidableEq Tail]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V]
    {level m t k : ℕ} {weightUpper : ℝ}
    {X : ↥(Icc 1 m) → Type}
    {Z : MFoldTwist E level m → Type}
    [∀ j, NormedAddCommGroup (X j)] [∀ j, InnerProductSpace ℂ (X j)] [∀ j, Module.Finite ℂ (X j)]
    [∀ v, NormedAddCommGroup (Z v)] [∀ v, InnerProductSpace ℂ (Z v)] [∀ v, Module.Finite ℂ (Z v)]
    (M : Set (FinPlace E)) (χ : ℕ → AutChar E)
    (Θ : ∀ v, V →ₗ[ℂ] Z v)
    (stageSpace : MFoldTwist E level m → ↥(Icc 1 m) → DescentPair E Row (Row ⊕ Tail))
    (lift : ∀ v j, X j →ₗ[ℂ] (stageSpace v j).FormV)
    (T : ∀ v j, End ℂ (stageSpace v j).FormV)
    (pairs : ↥(Icc 1 m) → Option ℤˣ → CriticalPair E M t weightUpper)
    (G : ↥(Icc 1 m) → ↥(heckeMainIndices m k) → ClassField.Twist E level → ℂ)
    (R : MFoldTwist E level m → ∀ i : Fin m, End ℂ (X ⟨i + 1, mem_Icc.2 ⟨Nat.succ_le_succ (Nat.zero_le _), i.isLt⟩⟩))
    (S : MFoldTwist E level m → ℕ → End ℂ V)
    {a : Fin m → ℂ}
    {F : ℕ → ℕ → Type}
    [∀ i n, NormedAddCommGroup (F i n)] [∀ i n, InnerProductSpace ℂ (F i n)]
    {order : MFoldTwist E level m → ℕ → ℕ} [∀ ϑ i, NeZero (order ϑ i)]
    {up : (ϑ : MFoldTwist E level m) → ∀ i n, F i n →ₗ[ℂ] F i (n + 1)}
    (O : MFoldTwist E level m → DescentPair E Row (Row ⊕ Tail))
    (gram : RallisChainGramData (W := W) t (quotientRatio χ M t) Θ S O order up)
    (h_dim : 0 < finrank ℂ V) (h_dimStage : ∀ j, finrank ℂ (X j) = finrank ℂ V)
    (h_rallisStage : ∀ w (i : Fin m),
      let j : ↥(Icc 1 m) := ⟨i + 1, mem_Icc.2 ⟨Nat.succ_le_succ (Nat.zero_le _), i.isLt⟩⟩
      ∀ x y, inner ℂ (lift w j x) (lift w j y) = a i * (O w).twistFactor * inner ℂ x (R w i y))
    (h_det : ∀ w (i : Fin m), (R w i).det = (S w i).det)
    (quotients : Set.Icc 1 m → CriticalPair E M t weightUpper)
    (h_quotientChar : ∀ n i, (quotients n).character = χ (i + n.val) / χ i)
    (h_quotientZ : ∀ n, (quotients n).z = t)
    (h_quotientRam : ∀ n, (quotients n).IsRamified)
    (h_points : ∀ j i, (pairs j i).z = i.elim (mainPairPoint m k) (signPoint m))
    (h_finite : M.Finite) (h_disjoint : ∀ v : MFoldTwist E level m, Disjoint M (v.Q : Set (FinPlace E)))
    (hG : ∀ j i (v : MFoldTwist E level m),
      G j i (v.powTwist ⟨j.1, mem_Icc.1 j.2⟩) * ((pairs j none).lowerPoint i).ratio (v.powTwist ⟨j.1, mem_Icc.1 j.2⟩).toTameChar = G j i 1)
    (h_lift_inj : ∀ v j, Function.Injective (lift v j))
    {e₀ : ∀ v j, MonoidAlgebra ℂ ((stageSpace v j).ChosenGL Row)}
    {comparisonLog : ℝ}
    (h_comparison : ∀ j, DescentPair.IsComparisonOperatorFamily (fun v ↦ stageSpace v j)
      (fun v ↦ lift v j) (fun v ↦ T v j) 1
      (fun v ↦ ∏ i : Option ℤˣ, (lValueProd (M ∪ v.Q)
        ((pairs j i).character * (v.powTwist ⟨j.1, mem_Icc.1 j.2⟩).toAutChar ^ (i.getD 1 : ℤ))⁻¹
        (pairs j i).z : ℝ))
      (fun v ↦ e₀ v j) comparisonLog (fun v p ↦ p.Coprime v.normQ))
    (he : ∀ j, MatrixAlgebra.IsCentralProj (e₀ 1 j))
    (h_span : ∀ j, (lift 1 j).range ≤ Submodule.span ℂ
      {z | z ∈ ((stageSpace 1 j).groupAlgAction (e₀ 1 j)).range ∧
        ∃ b : FinPlace E → ℕ → ℂ, (stageSpace 1 j).HasLiftHeckePolynomial z b})
    {mainLog : ℝ} {mainLogAt : ↥(Icc 1 m) → ↥(heckeMainIndices m k) → ℝ}
    (h_main_ne : ∀ j i, G j i 1 ≠ 0)
    (h_main_norm : ∀ (σ : ℂ ≃+* ℂ) j i, ‖σ (G j i 1)‖ ≤ Real.exp (mainLogAt j i))
    (h_main_sum : ∀ j, 2 * ∑ i, mainLogAt j i ≤ mainLog)
    (hm : Even m) (hk : Even k)
    (h_pairsRamified : ∀ j s, (pairs j s).IsRamified)
    (θ : PrimePadicIso → MFoldTwist E level m)
    {ratioLog projectionLog pairingLog primeSumLog : PrimePadicIso → ℝ}
    (h_twist : ∀ ι, (θ ι).HasInverseRatioBoundAt (allowed := M) (pointUpper := t)
      (weightUpper := weightUpper) ι (ratioLog ι))
    (h_clears : ∀ ι j, ∃ Λ : End ℂ (lift (θ ι) j).range,
      ThetaLift.Selmer.ClearsProjectionAt ι.iso (stageSpace (θ ι) j) (e₀ (θ ι) j)
        (lift (θ ι) j).range (projectionLog ι) Λ)
    (h_main_padic : ∀ ι j i,
      ‖ι.iso (G j i ((θ ι).powTwist ⟨j.1, mem_Icc.1 j.2⟩))‖ ≤
        Real.exp (pairingLog ι + 2 * ratioLog ι + 2 * primeSumLog ι)) :
    ∃ f : MFoldTwist E level m → ℂ,
      (∀ v, f v * ((Θ v).normDet : ℂ) ^ 2 = f 1 * ((Θ 1).normDet : ℂ) ^ 2) ∧
      f 1 ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ (f 1)‖ ≤
        Real.exp (chainReciprocalArchLogBound m (finrank ℂ V) comparisonLog mainLog)) ∧
      ∀ ι : PrimePadicIso, (ι.prime : ℕ).Coprime (θ ι).normQ ∧
        ‖ι.iso (f (θ ι))‖ ≤
          Real.exp (chainReciprocalLocalLogBound (finrank ℂ V) m t (ratioLog ι)
            (liftReciprocalLocalLogBound (finrank ℂ V) (Fintype.card Row) k m (projectionLog ι)
              (pairingLog ι) (ratioLog ι) (primeSumLog ι))) := by
  let e := chainModulusExponent m t (lastLevelIndexExponent Row Tail m)
  let H (w : MFoldTwist E level m) (j : ↥(Icc 1 m)) :=
    LiftHeckeFactors.ofSignedCriticalPairs (pairs j) (fun i ↦ G j i (w.powTwist ⟨j.1, mem_Icc.1 j.2⟩))
      (lowerExchangeRatioIndices m)
  let f (w : MFoldTwist E level m) :=
    normalizedChainVolumeReciprocal V w.toAutChar M w.Q χ t e (lift w) (T w) (H w)
  have h_one_support : (↑(1 : MFoldTwist E level m).Q : Set (FinPlace E)) = ∅ := by
    simp only [MFoldTwist.toTwist_one, Twist.Q_one, Finset.coe_empty]
  have h_product (w : MFoldTwist E level m) :
      f w * ((Θ w).normDet : ℂ) ^ 2 = f 1 * ((Θ 1).normDet : ℂ) ^ 2 :=
    normalizedChainVolumeReciprocal_mul_normDet_sq_eq (Y := fun v j ↦ (stageSpace v j).FormV)
      M χ Θ lift T pairs G
      (fun j ↦ (stageSpace 1 j).pullbackComparison (lift 1 j) (T 1 j)) R S
      O gram
      h_dim h_dimStage h_rallisStage h_det quotients h_quotientChar h_quotientZ h_quotientRam
      h_points h_finite h_disjoint hG h_lift_inj
      (fun v j ↦ by
        simpa only [h_one_support, Set.union_empty, MFoldTwist.one_powTwist, Twist.toAutChar_one,
          one_zpow, mul_one] using (h_comparison j).pairing v)
      w 1
  have h_factor : chainNormQRatioFactor m t e 1 M ∅ χ = 1 :=
    chainNormQRatioFactor_one_of_criticalPairs e χ quotients h_finite h_quotientChar h_quotientZ
  let H₁ (j : ↥(Icc 1 m)) :=
    LiftHeckeFactors.ofSignedCriticalPairs (pairs j) (fun i ↦ G j i 1) (lowerExchangeRatioIndices m)
  have h_one : f 1 = normalizedChainVolumeReciprocal V 1 M ∅ χ t e (lift 1) (T 1) H₁ := by
    simp only [f, H, H₁, MFoldTwist.toAutChar, MFoldTwist.toTwist_one, Twist.toAutChar_one,
      Twist.Q_one, MFoldTwist.one_powTwist]
  obtain ⟨h_ne, h_arch⟩ := normalizedChainVolumeReciprocal_one_uniform_bound
    (V := V) M χ (stageSpace 1) (lift 1) (T 1) H₁ h_factor he h_dimStage (h_lift_inj 1)
    h_span (fun j ↦ (h_comparison j).orthogonal 1)
    (fun j x hx ↦ ((lift 1 j).adjoint_inner_right x (T 1 j (lift 1 j x))).symm.trans_ne
      ((h_comparison j).base_positive x hx).ne')
    (fun σ j z ↦ (h_comparison j).normSqAt_le z.1 σ) h_main_ne h_main_norm h_main_sum
    (fun j ↦ LiftHeckeFactors.lower_lValue_ne_zero_ofSignedCriticalPairs (pairs j) (fun i ↦ G j i 1)
      (lowerExchangeRatioIndices m) h_finite)
  refine ⟨f, h_product, h_one ▸ h_ne, h_one ▸ h_arch, fun ι ↦ ⟨(h_twist ι).coprime, ?_⟩⟩
  let jOf (j : Set.Icc 1 m) : ↥(Icc 1 m) := ⟨j.1, mem_Icc.2 j.2⟩
  exact norm_padic_normalizedChainVolumeReciprocal_le_of_clearsProjection (V := V)
    (X := fun j ↦ X (jOf j)) (e₀ := fun j ↦ e₀ (θ ι) (jOf j)) ι e (θ ι) χ quotients
    (fun j ↦ stageSpace (θ ι) (jOf j)) (fun j ↦ lift (θ ι) (jOf j)) (fun j ↦ T (θ ι) (jOf j))
    (fun j ↦ pairs (jOf j)) (fun j i ↦ G (jOf j) i ((θ ι).powTwist j))
    hm hk (fun j ↦ h_dimStage (jOf j)) h_quotientChar h_quotientZ
    h_quotientRam (fun j ↦ h_pairsRamified (jOf j)) (h_twist ι)
    (fun j ↦ h_lift_inj (θ ι) (jOf j))
    (fun j ↦ h_clears ι (jOf j))
    (fun j z hz ↦ (h_comparison (jOf j)).integral (θ ι) ι.prime ι.place z (h_twist ι).coprime hz)
    (fun j ↦ (h_comparison (jOf j)).orthogonal (θ ι)) (fun j ↦ h_main_padic ι (jOf j))

end ThetaLift
