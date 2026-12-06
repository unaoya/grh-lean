module

public import AutomorphicTheory.ThetaLift.DescentPair.CompressionBounds
public import AutomorphicTheory.ThetaLift.DescentPair.LiftPairings
public import KeyTheorems.ChainVolume.SingleLiftVolumeReciprocal
public import KeyTheorems.GoodTwists.RegularFamily.LevelGroupOrders
public import KeyTheorems.GoodTwists.RegularFamily.LocalExponents
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.CriticalPairRatios
public import NumberTheory.ProductFormula.PrimePadicIso
public import KeyTheorems.ChainVolume.ChainVolumeReciprocal
public import KeyTheorems.ChainVolume.Chain.Moduli
public import KeyTheorems.GoodTwists.RegularFamily.ProjectionLogBounds
public import KeyTheorems.ChainVolume.HeckeValues.HeckeValueFactors
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.FinitePlaceRatioBounds
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.TwistRatioBounds
public import Foundations.LinearAlgebra.General.Groups.FiniteProductCancellation

/-!
# Bounds for the normalized reciprocal of the chain volume

At a lower critical point, the ratio can be read from the original character
and the power of the twist for that stage. The combined logarithmic bound
sums the archimedean allowance and the primewise bounds for the reciprocal.
-/

open AutomorphicForm ClassField CyclotomicTower NumberFields ProductFormula Weil

@[expose] public section


open ThetaLift.Exchange

open ThetaLift.Rows

open Rows

namespace ClassField

/-- The unsigned ratio at a lower critical point depends on the original character,
the point, and the corresponding power of the twist. This form is shared by
the chain quotient and turn-ratio estimates. -/
lemma CriticalPair.lowerPoint_ratio_powTwist_one
    {E : Type} [Field E] [CMType E] {level m pointUpper : ℕ} {weightUpper : ℝ}
    {M : Set (FinPlace E)} (pair : CriticalPair E M pointUpper weightUpper)
    (ϑ : MFoldTwist E level m) (j : Set.Icc 1 m) {k : ℕ}
    (hk : k ∈ Set.Icc 1 pair.z) :
    (pair.lowerPoint k).ratio (ϑ.powTwist j).toTameChar 1 =
      pair.character.lValueNormRatio (ϑ.toAutChar ^ j.val) M ϑ.Q k := by
  simp only [CriticalPair.ratio, CriticalPair.lowerPoint_character, pair.lowerPoint_z_of_mem hk,
    MFoldTwist.powTwist_toTameChar, MFoldTwist.toAutChar, Twist.toAutChar,
    TameChar.pow_toAutChar, TameChar.pow_Q, Units.val_one, zpow_one]

/-- An inverse-ratio bound at a lower critical point also bounds evaluation
of the original character at that point and stage. -/
lemma CriticalPair.norm_padic_inv_lValueNormRatio_le_of_lowerPoint
    {E : Type} [Field E] [CMType E] {level m pointUpper : ℕ} {weightUpper : ℝ}
    {M : Set (FinPlace E)} (p : CriticalPair E M pointUpper weightUpper)
    (ι : PrimePadicIso) (ϑ : MFoldTwist E level m) (j : Set.Icc 1 m)
    {k : ℕ} (hk : k ∈ Set.Icc 1 p.z) {ν : AutChar E} (h_char : p.character = ν)
    {b : ℝ} (h_bound : ‖ι.iso ((p.lowerPoint k).ratio (ϑ.powTwist j).toTameChar 1)⁻¹‖ ≤ b) :
    ‖ι.iso (ν.lValueNormRatio (ϑ.toAutChar ^ j.val) M ϑ.Q k : ℂ)⁻¹‖ ≤ b := by
  simpa only [p.lowerPoint_ratio_powTwist_one ϑ j hk, h_char] using h_bound

end ClassField

namespace ThetaLift

open Finset

/-- Combine the archimedean and finite reciprocal bounds. The jet sum and the
weighted prime sum enter the result through their difference. -/
lemma chainReciprocalLogBound_add_sum_le_of_component_bounds
    {I : Type*} (s : Finset I) (dim rank degree lifts t : ℕ)
    (comparison baseHecke jet : ℝ) (projection pairing ratio primeSumLog : I → ℝ)
    {P B R S : ℝ}
    (h_projection : ∑ i ∈ s, projection i ≤ P)
    (h_pairing : ∑ i ∈ s, pairing i ≤ B)
    (h_ratio : ∑ i ∈ s, ratio i ≤ R)
    (h_primeSum : 2 * ∑ i ∈ s, primeSumLog i ≤ S) :
    chainReciprocalArchLogBound lifts dim comparison (degree * (baseHecke - jet)) +
      ∑ i ∈ s, chainReciprocalLocalLogBound dim lifts t (ratio i)
        (liftReciprocalLocalLogBound dim rank degree lifts (projection i) (pairing i) (ratio i) (primeSumLog i)) ≤
    dim * (lifts * ((comparison + rank * P) + (10 * lifts * R + degree * (baseHecke + B + 2 * R))) +
      chainRatioScalarLogBound lifts t R - lifts * degree * (jet - S)) := by
  calc
    _ ≤ chainReciprocalArchLogBound lifts dim comparison (degree * (baseHecke - jet)) +
          (dim * (lifts.choose 2 * (t * R)) +
            lifts * (dim * (rank * P + degree * (B + 2 * R + S) + 10 * lifts * R))) :=
      add_le_add (le_refl _) (sum_chainReciprocalLocalLogBound_le s dim rank degree lifts t
        projection pairing ratio primeSumLog h_projection h_pairing h_ratio h_primeSum)
    _ = _ := by unfold chainReciprocalArchLogBound chainRatioScalarLogBound; ring

open Module LinearMap in
/-- At the trivial twist, a comparison operator on a space spanned by lifted
eigenforms gives a determinant bound. The main Hecke factors contribute twice
the sum of their individual logarithmic bounds. -/
lemma norm_map_normalizedLiftVolumeReciprocal_one_le
    {E r n X A B : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Fintype A]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [Module.Finite ℂ X]
    (σ : ℂ ≃+* ℂ) (O : DescentPair E r n)
    (u : X →ₗ[ℂ] O.FormV) (T : End ℂ O.FormV)
    (M : Set (FinPlace E)) (H : LiftHeckeFactors E A B)
    {e₀ : MonoidAlgebra ℂ (O.ChosenGL r)} (he : MatrixAlgebra.IsCentralProj e₀)
    (h_inj : Function.Injective u)
    (h_span : u.range ≤ Submodule.span ℂ {y | y ∈ (O.groupAlgAction e₀).range ∧
      ∃ z : FinPlace E → ℕ → ℂ, O.HasLiftHeckePolynomial y z})
    (h_orth : ∀ z : u.range, O.IsOrthogonalToFalseLifts e₀ u.rangeᗮ (T z))
    {comparison : ℝ} (h_norm : ∀ z : u.range,
      (T z).normSqAt σ ≤ Real.exp comparison ^ 2 * z.1.normSqAt σ)
    {a : A → ℝ} (h_main : ∀ i, ‖σ (H.main i)‖ ≤ Real.exp (a i))
    (h_lower : ∀ i ∈ H.lower, (H.pair i).1⁻¹.L M (H.pair i).2 ≠ 0) :
    ‖σ (normalizedLiftVolumeReciprocal u T 1 M ∅ H)‖ ≤
      Real.exp (finrank ℂ X * (comparison + 2 * ∑ i, a i)) := by
  obtain ⟨w, hw, hw_off⟩ := (ThetaLift.Selmer.frequently_isSplit_notMem_places O).exists
  have h_range : u.range ≤ (O.groupAlgAction e₀).range ⊓
      (O.heckePolyOnForms hw hw_off (O.liftHeckeRoot w)).ker :=
    h_span.trans (Submodule.span_le.2 fun _ ⟨hy, _, h_poly⟩ ↦
      ⟨hy, LinearMap.mem_ker.2
        (ThetaLift.DescentPair.heckePolyOnForms_liftHeckeRoot_eq_zero hw hw_off h_poly)⟩)
  have h_det : ‖σ (MatrixAlgebra.compressToRange u T).det‖ ≤
      Real.exp (finrank ℂ X * comparison) := by
    rw [Real.exp_nat_mul, ← finrank_range_of_inj h_inj]
    exact O.norm_map_det_compressToRange_le u T hw hw_off he h_range h_orth
      σ (Real.exp_pos _).le h_norm
  have h_hecke : ‖σ ((∏ i, H.main i) ^ 2)‖ ≤ Real.exp (2 * ∑ i, a i) := by
    have h_prod : ‖σ (∏ i, H.main i)‖ ≤ Real.exp (∑ i, a i) := by
      rw [map_prod, norm_prod, Real.exp_sum]
      exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ h_main i)
    calc
      _ = ‖σ (∏ i, H.main i)‖ ^ 2 := by rw [map_pow, norm_pow]
      _ ≤ Real.exp (∑ i, a i) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h_prod 2
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  rw [normalizedLiftVolumeReciprocal_one_eq u T M H h_lower]
  exact MatrixAlgebra.norm_map_det_compressToRange_mul_pow_le σ u T _ h_det h_hecke

open Module LinearMap in
/-- At the trivial twist, the product of the stage reciprocals has an
archimedean bound from the comparison operators and the Hecke factors.
Each stage may use different bounds for its main factors. -/
lemma norm_map_prod_normalizedLiftVolumeReciprocal_one_le
    {I E r n A B : Type} [Fintype I] [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Fintype A]
    {X : I → Type} [∀ j, NormedAddCommGroup (X j)] [∀ j, InnerProductSpace ℂ (X j)]
    [∀ j, Module.Finite ℂ (X j)] (σ : ℂ ≃+* ℂ)
    (O : I → DescentPair E r n) (u : ∀ j, X j →ₗ[ℂ] (O j).FormV)
    (T : ∀ j, End ℂ (O j).FormV) (M : Set (FinPlace E)) (H : I → LiftHeckeFactors E A B)
    {e₀ : ∀ j, MonoidAlgebra ℂ ((O j).ChosenGL r)}
    (he : ∀ j, MatrixAlgebra.IsCentralProj (e₀ j))
    {dim : ℕ} (h_dim : ∀ j, finrank ℂ (X j) = dim) (h_inj : ∀ j, Function.Injective (u j))
    (h_span : ∀ j, (u j).range ≤ Submodule.span ℂ {y | y ∈ ((O j).groupAlgAction (e₀ j)).range ∧
      ∃ z : FinPlace E → ℕ → ℂ, (O j).HasLiftHeckePolynomial y z})
    (h_orth : ∀ j (z : (u j).range), (O j).IsOrthogonalToFalseLifts (e₀ j) (u j).rangeᗮ (T j z))
    {comparison : ℝ} (h_norm : ∀ j (z : (u j).range),
      (T j z).normSqAt σ ≤ Real.exp comparison ^ 2 * z.1.normSqAt σ)
    {a : I → A → ℝ} {heckeLog : ℝ} (h_main : ∀ j i, ‖σ ((H j).main i)‖ ≤ Real.exp (a j i))
    (h_sum : ∀ j, 2 * ∑ i, a j i ≤ heckeLog)
    (h_lower : ∀ j, ∀ i ∈ (H j).lower, ((H j).pair i).1⁻¹.L M ((H j).pair i).2 ≠ 0) :
    ‖σ (∏ j, normalizedLiftVolumeReciprocal (u j) (T j) 1 M ∅ (H j))‖ ≤
      Real.exp (chainReciprocalArchLogBound (Fintype.card I) dim comparison heckeLog) := by
  let b : ℝ := dim * (comparison + heckeLog)
  have h_bound (j : I) :
      ‖σ (normalizedLiftVolumeReciprocal (u j) (T j) 1 M ∅ (H j))‖ ≤ Real.exp b := by
    have h_stage := norm_map_normalizedLiftVolumeReciprocal_one_le σ (O j) (u j) (T j)
      M (H j) (he j) (h_inj j) (h_span j) (h_orth j) (h_norm j) (h_main j) (h_lower j)
    rw [h_dim j] at h_stage
    exact h_stage.trans (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl comparison) (h_sum j)) (Nat.cast_nonneg dim)))
  rw [map_prod, norm_prod]
  calc
    _ ≤ ∏ _j : I, Real.exp b :=
      prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ h_bound j)
    _ = _ := by
      rw [prod_const, card_univ, ← Real.exp_nat_mul, chainReciprocalArchLogBound]

open Module LinearMap in
/-- The untwisted chain has nonzero reciprocal when the lifts are injective,
the comparison pairings are nonzero on nonzero vectors, and the Hecke factors
at each stage are nonzero. -/
lemma prod_normalizedLiftVolumeReciprocal_one_ne_zero
    {I E A B : Type} [Fintype I] [Field E] [CMType E] [Fintype A]
    {X V : I → Type}
    [∀ j, NormedAddCommGroup (X j)] [∀ j, InnerProductSpace ℂ (X j)] [∀ j, Module.Finite ℂ (X j)]
    [∀ j, NormedAddCommGroup (V j)] [∀ j, InnerProductSpace ℂ (V j)] [∀ j, Module.Finite ℂ (V j)]
    (u : ∀ j, X j →ₗ[ℂ] V j) (T : ∀ j, End ℂ (V j))
    (M : Set (FinPlace E)) (H : I → LiftHeckeFactors E A B)
    (h_inj : ∀ j, Function.Injective (u j))
    (h_inner : ∀ j (x : X j), x ≠ 0 → inner ℂ (u j x) (T j (u j x)) ≠ 0)
    (h_main : ∀ j i, (H j).main i ≠ 0)
    (h_lower : ∀ j, ∀ i ∈ (H j).lower, ((H j).pair i).1⁻¹.L M ((H j).pair i).2 ≠ 0) :
    (∏ j, normalizedLiftVolumeReciprocal (u j) (T j) 1 M ∅ (H j)) ≠ 0 :=
  prod_ne_zero_iff.2 fun j _ ↦ normalizedLiftVolumeReciprocal_one_ne_zero (u j) (T j) M (H j)
    (h_inj j) (h_inner j) (h_main j) (h_lower j)


open Module LinearMap LevelPlaces.LevelForm in
/-- At the trivial twist, nonzero stage pairings and Hecke values make the
chain reciprocal nonzero. The archimedean bound adds the comparison and Hecke
logarithms across the stages. -/
lemma normalizedChainVolumeReciprocal_one_ne_zero_and_norm_map_le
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
  dsimp only
  rw [normalizedChainVolumeReciprocal_eq_prod_of_factor_eq_one h_factor, attach_eq_univ]
  simp only [one_pow]
  refine ⟨prod_normalizedLiftVolumeReciprocal_one_ne_zero lift T M H h_inj h_inner h_main_ne h_lower,
    fun σ ↦ ?_⟩
  simpa only [Fintype.card_coe, Nat.card_Icc, Nat.add_sub_cancel] using
    norm_map_prod_normalizedLiftVolumeReciprocal_one_le σ O lift T M H he h_dim h_inj h_span h_orth
      (h_norm σ) (h_main_norm σ) h_sum h_lower

/-- The archimedean main-pair allowance before subtracting the cost of the weight jets. -/
noncomputable abbrev mainPairBaseHeckeLogBound
    (scale height : ℝ) (infinitePlaces steps sourceRank : ℕ) : ℝ :=
  scale ^ 33 + 8 * infinitePlaces +
    2 * ((infinitePlaces : ℝ) * steps / sourceRank * height + 3 * scale ^ 34)

/-- The sum over the archimedean places of the logarithmic costs of the weight jets. -/
noncomputable abbrev mainPairHeckeJetLog {ι : Type*} [Fintype ι]
    (degree : ι → ℕ) (jetCost : ℕ → ℝ) : ℝ :=
  ∑ v, jetCost (degree v)

end ThetaLift

namespace GoodTwists.Selmer

open Finset Real

/-- The sum of the primewise inverse-ratio allowances is controlled by the
product of the residue linear group orders. The two prime contributions divide
that product, and the geometric ramification allowance contributes at most two. -/
lemma sum_inverseRatioLogAtPrime_le_residueLinearGroupOrder
    {P : Parameters} {s rank : ℕ} {a : NumberField.RingOfIntegers (P.E s)}
    {q : Fin 2 → ℕ}
    (h_splitNorm : P.IsSplitPrimeProductNorm s q a)
    (h_rank : 1 ≤ rank) {coefficient : ℝ} (h_coeff : 8 ≤ coefficient)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T, inverseRatioLogAtPrime p q ((1 / 2) ^ p) ≤
      coefficient * log (residueLinearGroupOrder (FinPlace.ofAbovePrimeDividing a q) rank) + 2 := by
  let : ∀ i, Fact (q i).Prime := fun i ↦ ⟨h_splitNorm.prime i⟩
  have h_dvd (i : Fin 2) :
      q i - 1 ∣ residueLinearGroupOrder (FinPlace.ofAbovePrimeDividing a q) rank := by
    simpa only [pow_one] using
      levelPrime_pow_sub_one_dvd_residueLinearGroupOrder h_splitNorm.modEq_one
        h_splitNorm.mul_star_eq_prime_mul_coprime
        (i := i) (d := 1) (rank := rank) ⟨le_rfl, h_rank⟩
  exact (sum_inverseRatioLogAtPrime_le q (fun p ↦ (1 / 2) ^ p) T hT
    (by simpa using ClassField.Selmer.sum_half_pow_mul_log_le T)).trans
    (inverseRatioLogSumBound_le_of_dvd q _ (NeZero.pos _) (fun i ↦ (h_splitNorm.prime i).one_lt) h_dvd h_coeff)

end GoodTwists.Selmer

section

open AutomorphicForm ClassField CyclotomicTower GoodTwists NumberFields ProductFormula Weil

namespace ThetaLift

open Finset

/-- At a place prime to the twist modulus, pointwise bounds for the quotient critical pairs
bound the inverse chain factor. The pair for distance `j - i` is evaluated at the corresponding
power of the twist. -/
private lemma norm_padic_inv_chainNormQRatioFactor_le
    {E : Type} [Field E] [CMType E] (ι : PrimePadicIso) {m t levelModulus : ℕ}
    (e : ℤ) (ϑ : MFoldTwist E levelModulus m) {M : Set (FinPlace E)} (χ : ℕ → AutChar E)
    {weightUpper : ℝ} (pairs : Set.Icc 1 m → ClassField.CriticalPair E M t weightUpper)
    {b : ℝ} (hQ : (ι.prime : ℕ).Coprime ϑ.normQ)
    (h_char : ∀ n i, (pairs n).character = χ (i + n.val) / χ i)
    (h_z : ∀ n, (pairs n).z = t)
    (h_point : ∀ n, ∀ k ∈ Icc 1 t,
      ‖ι.iso (((pairs n).lowerPoint k).ratio (ϑ.powTwist n).toTameChar 1)⁻¹‖ ≤ Real.exp b) :
    ‖ι.iso (chainNormQRatioFactor m t e ϑ.toAutChar M ϑ.Q χ : ℂ)⁻¹‖ ≤
      Real.exp (chainRatioScalarLogBound m t b) := by
  let s := (Ioc 0 m).sigma fun i : ℕ ↦ Ioc i m
  have h := AutChar.norm_padic_inv_mul_lValueNormRatioProd_le ι s ϑ.toAutChar
    (fun ij ↦ χ ij.2 / χ ij.1) M ϑ.Q (fun ij ↦ ij.2 - ij.1) (fun _ ↦ t) e
    (fun _ _ ↦ b) hQ fun ij hij k hk ↦ by
      obtain ⟨h_lt, h_le⟩ := mem_Ioc.1 (mem_sigma.1 hij).2
      let n : Set.Icc 1 m := ⟨ij.2 - ij.1, Nat.sub_pos_of_lt h_lt, (Nat.sub_le _ _).trans h_le⟩
      have h_index : ij.1 + n.val = ij.2 := Nat.add_sub_of_le h_lt.le
      have h_eval : k ∈ Set.Icc 1 (pairs n).z := by
        rw [h_z n]
        exact mem_Icc.1 hk
      exact (pairs n).norm_padic_inv_lValueNormRatio_le_of_lowerPoint ι ϑ n h_eval
        ((h_char n ij.1).trans (congrArg (fun j ↦ χ j / χ ij.1) h_index)) (h_point n k hk)
  simpa only [chainNormQRatioFactor, chainRatioScalarLogBound, s, prod_sigma',
    sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, AdmissibleData.card_sigma_Ioc] using h

open Module LinearMap LevelPlaces.LevelForm _root_.Exchange in
/-- A projection denominator and bounds at the main and ramified critical pairs
bound the normalized reciprocal of a lift at a prime outside the twist modulus. -/
private lemma norm_padic_normalizedLiftVolumeReciprocal_le_of_clearsProjection
    {E r n X : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [Module.Finite ℂ X]
    (ι : PrimePadicIso) (O : DescentPair E r n) (u : X →ₗ[ℂ] O.FormV)
    (T : End ℂ O.FormV) {M : Set (FinPlace E)} {levelModulus pointUpper : ℕ}
    {weightUpper : ℝ} (ϑ : Twist E levelModulus) {m k : ℕ} (hm : Even m) (hk : Even k)
    (pairs : Option ℤˣ → ClassField.CriticalPair E M pointUpper weightUpper)
    (G : ↥(heckeMainIndices m k) → ℂ) {e₀ : MonoidAlgebra ℂ (O.ChosenGL r)} {β a b : ℝ}
    (hQ : (ι.prime : ℕ).Coprime ϑ.normQ) (h_inj : Function.Injective u)
    (h_clears : ∃ Λ : End ℂ u.range, ThetaLift.Selmer.ClearsProjectionAt ι.iso O e₀ u.range β Λ)
    (h_integral : ∀ z : u.range, (z : O.FormV) ∈ IntegralForm ι.place → T z ∈ IntegralForm ι.place)
    (h_orth : ∀ z : u.range, O.IsOrthogonalToFalseLifts e₀ u.rangeᗮ (T z))
    (h_main : ∀ i, ‖ι.iso (G i)‖ ≤ Real.exp a)
    (h_lower : ∀ j ∈ lowerExchangeRatioIndices m,
      ‖ι.iso (((pairs j.1).lowerPoint j.2).ratio ϑ.toTameChar (j.1.getD 1))⁻¹‖ ≤ Real.exp b) :
    ‖ι.iso (normalizedLiftVolumeReciprocal u T ϑ.toAutChar M ϑ.Q
      (LiftHeckeFactors.ofSignedCriticalPairs pairs G (lowerExchangeRatioIndices m)))‖ ≤
      Real.exp (finrank ℂ X * (Fintype.card r * β + (k * a + 10 * m * b))) := by
  obtain ⟨Λ, hΛ⟩ := h_clears
  have h_det := O.norm_padic_det_compressToRange_le u T ι.iso hΛ h_integral h_orth
  rw [finrank_range_of_inj h_inj] at h_det
  have h_hecke := ClassField.CriticalPair.norm_padic_normalizedHeckeValueReciprocal_le
    m k hm hk pairs ι ϑ hQ h_main h_lower
  have h := MatrixAlgebra.norm_map_det_compressToRange_mul_pow_le ι.iso u T _ h_det h_hecke
  rw [normalizedLiftVolumeReciprocal, LiftHeckeFactors.ofSignedCriticalPairs]
  simpa only [ClassField.normalizedHeckeValueReciprocal, Finset.attach_eq_univ,
    ClassField.CriticalPair.ratio] using h

open Module LinearMap LevelPlaces.LevelForm _root_.Exchange in
/-- At a prime coprime to the twist modulus, the local chain reciprocal is
bounded using the ramified ratios between stages and the projection and Hecke
estimates at each lift. All estimates are evaluated at the specified twist. -/
lemma norm_padic_normalizedChainVolumeReciprocal_le_of_clearsProjection
    {E r n V : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [AddCommGroup V] [Module ℂ V] {m t k level : ℕ} {M : Set (FinPlace E)} {weightUpper : ℝ}
    {X : Set.Icc 1 m → Type}
    [∀ j, NormedAddCommGroup (X j)] [∀ j, InnerProductSpace ℂ (X j)] [∀ j, Module.Finite ℂ (X j)]
    (ι : PrimePadicIso) (e : ℤ) (ϑ : MFoldTwist E level m) (χ : ℕ → AutChar E)
    (quotientPair : Set.Icc 1 m → ClassField.CriticalPair E M t weightUpper)
    (O : Set.Icc 1 m → DescentPair E r n) (lift : ∀ j, X j →ₗ[ℂ] (O j).FormV)
    (T : ∀ j, End ℂ (O j).FormV)
    (stagePair : Set.Icc 1 m → Option ℤˣ → ClassField.CriticalPair E M t weightUpper)
    (G : Set.Icc 1 m → ↥(heckeMainIndices m k) → ℂ)
    (hm : Even m) (hk : Even k) (h_dim : ∀ j, finrank ℂ (X j) = finrank ℂ V)
    (h_char : ∀ j i, (quotientPair j).character = χ (i + j.val) / χ i)
    (h_z : ∀ j, (quotientPair j).z = t)
    (h_quotient : ∀ j, (quotientPair j).IsRamified)
    (h_stage : ∀ j s, (stagePair j s).IsRamified)
    {ρ β pairing primeSumLog : ℝ}
    (h_twist : ϑ.HasInverseRatioBoundAt (allowed := M) (pointUpper := t)
      (weightUpper := weightUpper) ι ρ)
    {e₀ : ∀ j, MonoidAlgebra ℂ ((O j).ChosenGL r)}
    (h_inj : ∀ j, Function.Injective (lift j))
    (h_clears : ∀ j, ∃ Λ : End ℂ (lift j).range,
      ThetaLift.Selmer.ClearsProjectionAt ι.iso (O j) (e₀ j) (lift j).range β Λ)
    (h_integral : ∀ j (z : (lift j).range), (z : (O j).FormV) ∈ IntegralForm ι.place →
      T j z ∈ IntegralForm ι.place)
    (h_orth : ∀ j (z : (lift j).range),
      (O j).IsOrthogonalToFalseLifts (e₀ j) (lift j).rangeᗮ (T j z))
    (h_main : ∀ j a, ‖ι.iso (G j a)‖ ≤ Real.exp (pairing + 2 * ρ + 2 * primeSumLog)) :
    let jOf (j : ↥(Icc 1 m)) : Set.Icc 1 m := ⟨j.1, mem_Icc.1 j.2⟩
    ‖ι.iso (normalizedChainVolumeReciprocal V ϑ.toAutChar M ϑ.Q χ t e
      (fun j ↦ lift (jOf j)) (fun j ↦ T (jOf j))
      (fun j ↦ LiftHeckeFactors.ofSignedCriticalPairs (stagePair (jOf j)) (G (jOf j))
        (lowerExchangeRatioIndices m)))‖ ≤
      Real.exp (chainReciprocalLocalLogBound (finrank ℂ V) m t ρ
        (liftReciprocalLocalLogBound (finrank ℂ V) (Fintype.card r) k m β pairing ρ primeSumLog)) := by
  intro jOf
  have h_scalar := norm_padic_inv_chainNormQRatioFactor_le ι e ϑ χ quotientPair h_twist.coprime h_char h_z
    (fun j a _ ↦ h_twist.norm_inv_ratio_le j ((quotientPair j).lowerPoint a) 1 (h_quotient j))
  let stageBound := liftReciprocalLocalLogBound (finrank ℂ V) (Fintype.card r) k m β pairing ρ primeSumLog
  have h_lift (j : Set.Icc 1 m) :
      ‖ι.iso (normalizedLiftVolumeReciprocal (lift j) (T j) (ϑ.powTwist j).toAutChar M (ϑ.powTwist j).Q
        (LiftHeckeFactors.ofSignedCriticalPairs (stagePair j) (G j) (lowerExchangeRatioIndices m)))‖ ≤
        Real.exp stageBound := by
    have h := norm_padic_normalizedLiftVolumeReciprocal_le_of_clearsProjection
      ι (O j) (lift j) (T j) (ϑ.powTwist j) hm hk (stagePair j) (G j) h_twist.coprime (h_inj j)
      (h_clears j) (h_integral j) (h_orth j) (h_main j)
      (fun b _ ↦ h_twist.norm_inv_ratio_le j ((stagePair j b.1).lowerPoint b.2) (b.1.getD 1) (h_stage j b.1))
    simpa only [h_dim j, stageBound, liftReciprocalLocalLogBound, add_assoc] using h
  have h := norm_map_normalizedChainVolumeReciprocal_le ι.iso V ϑ.toAutChar M ϑ.Q χ t e
    (fun j ↦ lift (jOf j)) (fun j ↦ T (jOf j))
    (fun j ↦ LiftHeckeFactors.ofSignedCriticalPairs (stagePair (jOf j)) (G (jOf j))
      (lowerExchangeRatioIndices m))
    (a := fun _ ↦ stageBound) h_scalar (fun j ↦ h_lift (jOf j))
  simpa [chainReciprocalLocalLogBound, chainRatioScalarLogBound, Finset.sum_const, nsmul_eq_mul,
    Fintype.card_coe, Nat.card_Icc, stageBound] using h

end ThetaLift

end
