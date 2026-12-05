module

public import New.ThetaLift.LowerRow.TargetLattice
public import New.LowerBound.SingleLiftVolumeReciprocal
public import New.LowerBound.ChainVolumeReciprocal
public import New.LowerBound.ChainDeterminants.ChainGramForms
public import New.LowerBound.RegularFamily
public import NumberTheory.ClassField.NumberTheory.Twists.LValues.FinitePlaceRatioBounds
public import Foundations.LinearAlgebra.General.Groups.FiniteProductCancellation

/-!
# Normalization and bounds for the volume of a lift chain

The chain reciprocal is defined from the comparison operators, the vacuum point,
and the modulus exponent. Its product with the chain volume is invariant under
twisting. The archimedean and primewise estimates give explicit logarithmic bounds.

## Relation to the literature

Source: undetermined. The bounds combine the comparison operator with the
normalized Rallis determinants.
-/

open AutomorphicForm ClassField CyclotomicTower GoodTwists NumberFields ProductFormula Weil

@[expose] public section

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

end ClassField

namespace ThetaLift

open Finset

/-- Combine the archimedean and finite reciprocal bounds. The jet sum and the
weighted prime sum enter the result through their difference. The standard
parameters were supplied by `New.Data.chainReciprocalLogBound_add_sum_le`. -/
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

/-- At a place prime to the twist modulus, pointwise bounds for the quotient critical pairs
bound the inverse chain factor. The pair for distance `j - i` is evaluated at the corresponding
power of the twist. -/
lemma norm_padic_inv_chainNormQRatioFactor_le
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
      have h_ratio := (pairs n).lowerPoint_ratio_powTwist_one ϑ n h_eval
      rw [h_char n ij.1, h_index] at h_ratio
      rw [← h_ratio]
      exact h_point n k hk
  simpa only [chainNormQRatioFactor, chainRatioScalarLogBound, s, prod_sigma',
    sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, New.Data.card_sigma_Ioc] using h

open Module LinearMap LevelPlaces.LevelForm _root_.Exchange in
/-- A projection denominator and bounds at the main and ramified critical pairs
bound the normalized reciprocal of a lift at a prime outside the twist modulus. -/
lemma norm_padic_normalizedLiftVolumeReciprocal_le_of_clearsProjection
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
    simpa using Finset.norm_map_inv_mul_prod_inv_sq_le σ (univ : Finset A) (∅ : Finset Unit)
      (1 : ℂ) H.main (fun _ ↦ 1) (a := a) (b := fun _ ↦ 0)
      (by simp) (fun i _ ↦ h_main i) (by simp)
  rw [normalizedLiftVolumeReciprocal_one_eq u T M H h_lower]
  exact MatrixAlgebra.norm_map_det_compressToRange_mul_pow_le σ u T _ h_det h_hecke

open Module LinearMap in
/-- At the trivial twist, the product of the stage reciprocals has an
archimedean bound from the comparison operators and the Hecke factors.
Each stage may use different bounds for its main factors.
Formerly `New.Data.norm_map_chainVolumeReciprocalAtVacuumPoint_one_le` supplied the
standard comparison operators and the vacuum point values. -/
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
  have h := Finset.norm_map_inv_pow_mul_prod_le σ (univ : Finset I) (1 : ℂ) dim
    (fun j ↦ normalizedLiftVolumeReciprocal (u j) (T j) 1 M ∅ (H j)) (b := 0)
    (by simp) (fun j _ ↦ h_bound j)
  simpa [b, chainReciprocalArchLogBound, nsmul_eq_mul] using h

open Module LinearMap in
/-- The untwisted chain has nonzero reciprocal when the lifts are injective,
the comparison pairings are nonzero on nonzero vectors, and the Hecke factors
at each stage are nonzero.
Formerly `New.Data.chainVolumeReciprocalAtVacuumPoint_one_ne_zero` supplied the
comparison pairings and main factors from the standard data. -/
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
    (hQ : (ι.prime : ℕ).Coprime ϑ.normQ)
    (h_char : ∀ j i, (quotientPair j).character = χ (i + j.val) / χ i)
    (h_z : ∀ j, (quotientPair j).z = t)
    (h_quotient : ∀ j, ∀ a ∈ Icc 1 t, ((quotientPair j).lowerPoint a).IsRamified)
    (h_stage : ∀ j, ∀ a ∈ lowerExchangeRatioIndices m, ((stagePair j a.1).lowerPoint a.2).IsRamified)
    {ρ β pairing primeSumLog : ℝ}
    (h_ratio : ∀ (j : Set.Icc 1 m) (p : ClassField.CriticalPair E M t weightUpper) (u : ℤˣ),
      p.IsRamified → ‖ι.iso (p.ratio (ϑ.powTwist j).toTameChar u)⁻¹‖ ≤ Real.exp ρ)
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
  have h_scalar := norm_padic_inv_chainNormQRatioFactor_le ι e ϑ χ quotientPair hQ h_char h_z
    (fun j a ha ↦ h_ratio j ((quotientPair j).lowerPoint a) 1 (h_quotient j a ha))
  let stageBound := liftReciprocalLocalLogBound (finrank ℂ V) (Fintype.card r) k m β pairing ρ primeSumLog
  have h_lift (j : Set.Icc 1 m) :
      ‖ι.iso (normalizedLiftVolumeReciprocal (lift j) (T j) (ϑ.powTwist j).toAutChar M (ϑ.powTwist j).Q
        (LiftHeckeFactors.ofSignedCriticalPairs (stagePair j) (G j) (lowerExchangeRatioIndices m)))‖ ≤
        Real.exp stageBound := by
    have h := norm_padic_normalizedLiftVolumeReciprocal_le_of_clearsProjection
      ι (O j) (lift j) (T j) (ϑ.powTwist j) hm hk (stagePair j) (G j) hQ (h_inj j)
      (h_clears j) (h_integral j) (h_orth j) (h_main j)
      (fun b hb ↦ h_ratio j ((stagePair j b.1).lowerPoint b.2) (b.1.getD 1) (h_stage j b hb))
    simpa only [h_dim j, stageBound, liftReciprocalLocalLogBound, add_assoc] using h
  have h := norm_map_normalizedChainVolumeReciprocal_le ι.iso V ϑ.toAutChar M ϑ.Q χ t e
    (fun j ↦ lift (jOf j)) (fun j ↦ T (jOf j))
    (fun j ↦ LiftHeckeFactors.ofSignedCriticalPairs (stagePair (jOf j)) (G (jOf j))
      (lowerExchangeRatioIndices m))
    (a := fun _ ↦ stageBound) h_scalar (fun j ↦ h_lift (jOf j))
  simpa [chainReciprocalLocalLogBound, chainRatioScalarLogBound, Finset.sum_const, nsmul_eq_mul,
    Fintype.card_coe, Nat.card_Icc, stageBound] using h

open Module LinearMap LevelPlaces.LevelForm _root_.Exchange in
/-- The local reciprocal bound for lift characters whose quotient pairs are determined by
the stage spacing. The order of the residue characters gives the ramification of both
the quotient pairs and the signed pairs at each stage.
This specializes `norm_padic_normalizedChainVolumeReciprocal_le_of_clearsProjection` to lift characters. -/
lemma norm_padic_normalizedChainVolumeReciprocal_le_of_liftCharacters
    {E r n V : Type} [Field E] [CMType E] [WeilData E]
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n]
    [AddCommGroup V] [Module ℂ V] {m t k level : ℕ} {M : Set (FinPlace E)} {weightUpper : ℝ}
    {X : Set.Icc 1 m → Type}
    [∀ j, NormedAddCommGroup (X j)] [∀ j, InnerProductSpace ℂ (X j)] [∀ j, Module.Finite ℂ (X j)]
    (ι : PrimePadicIso) (e : ℤ) (ϑ : MFoldTwist E level m)
    (χ₀ χ : AutChar E) (ω : (w : FinPlace E) → MulChar (ResField w) ℂ)
    (hχ : χ.HasWeight 0 ω) (hω : ∀ w ∉ M, ω w = 1)
    {gap bound order : ℕ} (ht : 1 ≤ t) (h_gap : t ≤ gap)
    (h_upper : ((m * gap : ℕ) : ℝ) ≤ weightUpper)
    (h_order : ∀ {w}, w ∈ M → orderOf (ω w) = order)
    (h_dvd : bound ∣ order) (h_bound : m < bound)
    (O : Set.Icc 1 m → DescentPair E r n) (lift : ∀ j, X j →ₗ[ℂ] (O j).FormV)
    (T : ∀ j, End ℂ (O j).FormV)
    (stagePair : Set.Icc 1 m → Option ℤˣ → ClassField.CriticalPair E M t weightUpper)
    (G : Set.Icc 1 m → ↥(heckeMainIndices m k) → ℂ)
    (hm : Even m) (hk : Even k) (h_dim : ∀ j, finrank ℂ (X j) = finrank ℂ V)
    (hQ : (ι.prime : ℕ).Coprime ϑ.normQ)
    (h_stageTame : ∀ j i, (stagePair j i).tamePart = ω ^ ((↑(i.getD 1) : ℤ) * j.val))
    {ρ β pairing primeSumLog : ℝ}
    (h_ratio : ∀ (j : Set.Icc 1 m) (p : ClassField.CriticalPair E M t weightUpper) (u : ℤˣ),
      p.IsRamified → ‖ι.iso (p.ratio (ϑ.powTwist j).toTameChar u)⁻¹‖ ≤ Real.exp ρ)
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
    ‖ι.iso (normalizedChainVolumeReciprocal V ϑ.toAutChar M ϑ.Q (untwistedLiftChar χ₀ χ gap) t e
      (fun j ↦ lift (jOf j)) (fun j ↦ T (jOf j))
      (fun j ↦ LiftHeckeFactors.ofSignedCriticalPairs (stagePair (jOf j)) (G (jOf j))
        (lowerExchangeRatioIndices m)))‖ ≤
      Real.exp (chainReciprocalLocalLogBound (finrank ℂ V) m t ρ
        (liftReciprocalLocalLogBound (finrank ℂ V) (Fintype.card r) k m β pairing ρ primeSumLog)) := by
  let quotient (j : Set.Icc 1 m) : CriticalPair E M t weightUpper :=
    liftCharacterQuotientPair χ ω hχ hω t gap j.val ht
      (h_gap.trans (Nat.le_mul_of_pos_left _ j.2.1))
      (by
        grw [j.2.2]
        exact h_upper)
  have h_ramified (p : CriticalPair E M t weightUpper) (j : Set.Icc 1 m) (s : ℤˣ) (a : ℕ)
      (h_tame : p.tamePart = ω ^ ((s : ℤ) * j.val)) : (p.lowerPoint a).IsRamified := by
    refine p.isRamified_lowerPoint_of_tamePart_eq_zpow ω ((s : ℤ) * j.val) a
      h_order hω h_dvd h_bound ?_ ?_ h_tame
    · exact mul_ne_zero s.ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt j.2.1))
    · rw [Int.natAbs_mul, Int.units_natAbs, one_mul]
      exact j.2.2
  exact norm_padic_normalizedChainVolumeReciprocal_le_of_clearsProjection
    ι e ϑ (untwistedLiftChar χ₀ χ gap) quotient O lift T stagePair G hm hk h_dim hQ
    (fun j i ↦ quotientPair_character χ₀ χ gap i j.val) (fun _ ↦ rfl)
    (fun j a _ ↦ h_ramified (quotient j) j 1 a (by simp [quotient]))
    (fun j a _ ↦ h_ramified (stagePair j a.1) j (a.1.getD 1) a.2 (h_stageTame j a.1))
    h_ratio h_inj h_clears h_integral h_orth h_main

end ThetaLift

namespace GoodTwists.Selmer

open Finset Real

/-- The sum of the primewise inverse-ratio allowances is controlled by the
product of the residue linear group orders. The two prime contributions divide
that product, and the geometric ramification allowance contributes at most two.
Formerly `New.Data.sum_regularRatioLogBound_le_x₁` used the standard level. -/
lemma sum_inverseRatioLogAtPrime_le_residueLinearGroupOrder
    {P : Parameters} {s rank : ℕ} {a : NumberField.RingOfIntegers (P.E s)}
    {q : Fin 2 → ℕ}
    (h_prime : ∀ i, Nat.Prime (q i)) (h_injective : Function.Injective q)
    (h_split : ∀ i, q i ≡ 1 [MOD P.q₁ s * P.d])
    (h_product : a * star a = (q 0 * q 1 : ℕ))
    (h_rank : 1 ≤ rank) {coefficient : ℝ} (h_coeff : 8 ≤ coefficient)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T, inverseRatioLogAtPrime p q ((1 / 2) ^ p) ≤
      coefficient * log (residueLinearGroupOrder (FinPlace.ofAbovePrimeDividing a q) rank) + 2 := by
  let : ∀ i, Fact (q i).Prime := fun i ↦ ⟨h_prime i⟩
  have h_dvd (i : Fin 2) :
      q i - 1 ∣ residueLinearGroupOrder (FinPlace.ofAbovePrimeDividing a q) rank := by
    simpa only [pow_one] using
      levelPrime_pow_sub_one_dvd_residueLinearGroupOrder h_split
        (mul_star_eq_prime_mul_coprime h_product h_prime h_injective)
        (i := i) (d := 1) (rank := rank) ⟨le_rfl, h_rank⟩
  exact (sum_inverseRatioLogAtPrime_le q (fun p ↦ (1 / 2) ^ p) T hT
    (by simpa using ClassField.Selmer.sum_half_pow_mul_log_le T)).trans
    (inverseRatioLogSumBound_le_of_dvd q _ (NeZero.pos _) (fun i ↦ (h_prime i).one_lt) h_dvd h_coeff)

end GoodTwists.Selmer

namespace ThetaLift

open Finset

open GoodTwists.Selmer NumberField GaloisRep _root_.Selmer UnitaryGroups Real in
/-- Combine the archimedean and finite chain bounds using the numerical projection budget,
the split-level inverse ratios and the weighted prime sums. The four finite-place estimates
are derived within the theorem.
Formerly `New.Data.chainReciprocalLogBound_add_sum_le` assembled these on the standard data. -/
lemma chainReciprocalLogBound_add_sum_le_of_level_and_weights
    {P : Parameters} {stage : ℕ} {d : ℕ} [NeZero d]
    [Algebra (P.E stage) Ω]
    (hd : (d : NumberField.RingOfIntegers (P.E stage)) ∈ differentIdeal ℤ (NumberField.RingOfIntegers (P.E stage)))
    {K : Subgroup (Gf (P.E stage) Unit)} (G classRank : ℕ) [NeZero G]
    (h_rank : 1 ≤ classRank) (h_K : principalLevel Unit (G : NumberField.RingOfIntegers (P.E stage)) ≤ K)
    {x : ℝ} (h_x : 0 ≤ x)
    (h_basis : let f := Core.numInfPlaces (P.E stage)
      let c : ℕ := 1 + 2 * (6 * d * (f * classRank) ^ 2) ^ 3
      (4 * f * classRank ^ 2 : ℕ) * log c ≤ x ^ 29)
    (h_index : (2 * Core.numInfPlaces (P.E stage) * classRank ^ 2 : ℕ) ≤ x ^ 29)
    (h_scale : x ^ 29 * (1 + log G) ≤ x ^ 30)
    (h_class : let f := Core.numInfPlaces (P.E stage)
      log ((2 ^ (2 * f) * (rootDiscr (P.E stage) ^ f) ^ 2) ^ (2 * f + 1)) ≤ x ^ 30)
    {level rank length halfGap size steps sourceRank conductor : ℕ}
    [NeZero conductor]
    (h_cyclotomic : ∀ x : (P.E stage), algebraMap (P.E stage) Ω x ∈ cycloField conductor)
    (h_length : 0 < length)
    (h_exponent : 2 * (PadicHodge.Lift.tameCupExponent rank ((rank + length) * rank)
      (halfGap ^ 2 + 1) (4 * length) : ℝ) ≤ 10 ^ 6 * ((steps : ℝ) / sourceRank) * size / length)
    (h_two : (2 : ℝ) ≤ size) (h_width : (30 : ℝ) * halfGap ^ 3 ≤ size)
    (h_count : (120 : ℝ) * halfGap ^ 6 ≤ size)
    (h_level_pos : 0 < level) (h_level : (level : ℝ) ≤ (size : ℝ) ^ 22)
    {q : Fin 2 → ℕ} {a : NumberField.RingOfIntegers (P.E stage)} {residueRank : ℕ}
    (h_prime : ∀ i, Nat.Prime (q i)) (h_injective : Function.Injective q)
    (h_split : ∀ i, q i ≡ 1 [MOD P.q₁ stage * P.d])
    (h_product : a * star a = (q 0 * q 1 : ℕ)) (h_residueRank : 1 ≤ residueRank)
    {ratioCoefficient ratioBound projectionBound : ℝ} (h_ratioCoefficient : 8 ≤ ratioCoefficient)
    (h_ratioBound : ratioCoefficient *
      log (residueLinearGroupOrder (FinPlace.ofAbovePrimeDividing a q) residueRank) + 2 ≤ ratioBound)
    (h_projectionBound :
      projectionDenominatorLogUpperBound (Core.numInfPlaces (P.E stage)) rank length halfGap
        steps sourceRank (residueLinearGroupOrder (FinPlace.ofAbovePrimeDividing a q) residueRank)
        conductor size x ≤ projectionBound)
    {Φ : Type} [Fintype Φ] [Mul Φ] (disc : ℕ) [Fact disc.Prime]
    (placeOfInt : ℤ → Φ) (weight : Φ → ℕ) {scale : ℕ} {x₁ : ℝ}
    (hx₁ : 0 < x₁) (h_scaleSize : ⌈x₁⌉₊ ≤ scale)
    (h_weight : ∀ τ, (scale : ℝ) / x₁ ≤ weight τ)
    (h_weightUpper : ∀ τ, (weight τ : ℝ) ≤ scale)
    (dim : ℕ) (comparison baseHecke jet : ℝ)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    let f := Core.numInfPlaces (P.E stage)
    let groupOrder := residueLinearGroupOrder (FinPlace.ofAbovePrimeDividing a q) residueRank
    let oddBound := oddClassLengthBoundingInteger length h_cyclotomic
    let defect := tameDefectValuationCoefficient rank length halfGap
    let projection (p : ℕ) := projectionDenominatorValuationBudget length
      (twistedSelmerLengthBudget p f rank groupOrder ((1 / 2) ^ p)) ((1 / 2) ^ p)
      (localDefectPerRankBound f
        (tameCrystallineDefectBound p level defect steps sourceRank halfGap size))
      (ribetErrorAtGroupVal length f (padicValNat p oddBound) (padicValNat p groupOrder) halfGap)
      (padicValNat p groupOrder)
    let ratio (p : ℕ) := inverseRatioLogAtPrime p q ((1 / 2) ^ p)
    let primeSumLog (p : ℕ) :=
      ThetaFunction.localPrimeSumTotal disc p (fun e ↦ placeOfInt (-p ^ e)) weight * log p
    chainReciprocalArchLogBound steps dim comparison (sourceRank * (baseHecke - jet)) +
      ∑ p ∈ T, chainReciprocalLocalLogBound dim steps length (ratio p)
        (liftReciprocalLocalLogBound dim rank sourceRank steps ((projection p : ℝ) * log p)
          (projectionPairingLogAtPrime p (Nat.card (StdClasses K)) (projection p)) (ratio p) (primeSumLog p)) ≤
    dim * (steps * ((comparison + rank * projectionBound) +
      (10 * steps * ratioBound + sourceRank * (baseHecke + projectionBound + 2 * ratioBound))) +
      chainRatioScalarLogBound steps length ratioBound -
        steps * sourceRank * (jet - ∑ τ : Φ, ClassField.weightedPrimeSum disc scale placeOfInt weight (weight τ) τ)) := by
  intro f groupOrder oddBound defect projection ratio primeSumLog
  obtain ⟨h_projection, h_pairing⟩ := sum_projectionAndPairingLog_le_of_size_bounds
    (groupOrder := groupOrder) hd G classRank h_rank h_K h_x h_basis h_index h_scale h_class
    h_cyclotomic h_length h_exponent h_two h_width h_count h_level_pos h_level T hT
  have h_ratio := (sum_inverseRatioLogAtPrime_le_residueLinearGroupOrder
    h_prime h_injective h_split h_product h_residueRank h_ratioCoefficient T hT).trans h_ratioBound
  have h_primes := ThetaFunction.sum_localPrimeSumTotal_mul_log_le disc placeOfInt weight
    hx₁ h_scaleSize h_weight h_weightUpper T hT
  simp only [nsmul_eq_mul, Nat.cast_ofNat, ← mul_sum] at h_primes
  exact chainReciprocalLogBound_add_sum_le_of_component_bounds
    T dim rank sourceRank steps length comparison baseHecke jet
    (fun p ↦ (projection p : ℝ) * log p)
    (fun p ↦ projectionPairingLogAtPrime p (Nat.card (StdClasses K)) (projection p))
    ratio primeSumLog (h_projection.trans h_projectionBound) (h_pairing.trans h_projectionBound)
    h_ratio h_primes

end ThetaLift

namespace New.Data

open Finset LinearMap Module Real LevelPlaces.LevelForm
open _root_.Exchange (heckeMainIndices lowerExchangeRatioIndices)

variable {P : Parameters} {D : Data P}

local notation "untwistedCharacter" =>
  ThetaLift.untwistedLiftChar D.chiZero D.chiM D.gap

/-- The logarithmic bound for the chain reciprocal at an archimedean embedding. -/
noncomputable abbrev chainReciprocalArchLogBound (D : Data P) : ℝ :=
  ThetaLift.chainReciprocalArchLogBound D.m D.targetDim D.comparisonOperatorArchLogBound
    (D.k * (D.x ^ 33 + 8 * D.f - ∑ τ : D.Φ, D.jetSize (D.weight τ) +
      2 * (D.f * D.m / D.k * D.b + 3 * D.x ^ 34)))

/-- The logarithmic bound for the chain reciprocal at a good twist at `p`. -/
noncomputable abbrev chainReciprocalLocalLogBound (D : Data P) (p : ℕ) : ℝ :=
  ThetaLift.chainReciprocalLocalLogBound D.targetDim D.m D.t (D.regularRatioLogBound p)
    (ThetaLift.liftReciprocalLocalLogBound D.targetDim D.r D.k D.m
      (D.regularProjectionLogBound p) (D.mainPairProjectionPairingLogBound p) (D.regularRatioLogBound p)
      (ThetaFunction.localPrimeSumTotal P.d p (fun e ↦ D.placeOfInt (-p ^ e)) D.weight * log p))

/-- The finite-prime inverse-ratio sum fits within the standard numerical budget.
This combines the former `sum_regularRatioLogBound_le` and `regularRatioLogSumBound_le_x₁`. -/
lemma sum_regularRatioLogBound_le_x₁ (D : Data P) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    ∑ p ∈ T, D.regularRatioLogBound p ≤ D.x₁ := by
  have h_coeff : (8 : ℝ) ≤ (4 * D.f + 3) * D.r := by
    exact_mod_cast (D.nat_le_of_hasLogBound : 8 ≤ (4 * D.f + 3) * D.r)
  have h_budget : ((4 * D.f + 3 : ℝ) * D.r) * log D.chosenGroupOrder + 2 ≤ D.x₁ :=
    D.le_of_hasLogBound
  exact (GoodTwists.Selmer.sum_inverseRatioLogAtPrime_le_residueLinearGroupOrder
    D.levelPrime_prime D.levelPrime_injective D.levelPrime_modEq_one D.piM_mul_star
    (rank := D.r * D.t) D.nat_le_of_hasLogBound h_coeff T hT).trans h_budget

open UnitaryGroups in
/-- Sum the finite-place costs and combine the prime sum with the archimedean jet sizes. -/
lemma chainReciprocalLogBound_add_sum_le (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    D.chainReciprocalArchLogBound + ∑ p ∈ T, D.chainReciprocalLocalLogBound p ≤
      D.targetDim * (D.m * D.liftDeterminantRatioLogError +
        D.chainDeterminantRatioScalarLogBound - D.mainAmount) := by
  have h_exponent :
      2 * (PadicHodge.Lift.tameCupExponent D.r ((D.r + D.t) * D.r)
        (D.halfGap ^ 2 + 1) (4 * D.t) : ℝ) ≤ 10 ^ 6 * ((D.m : ℝ) / D.k) * D.natB / D.t := by
    push_cast [PadicHodge.Lift.tameCupExponent]
    exact D.le_of_hasLogBound
  have h_level_pos : (0 : ℝ) < D.M := (pow_pos (exp_pos D.logB) 20).trans_le D.M_mem_Icc.1
  have h_dvd : D.piM * D.piN ∣ ((D.M * D.N : ℕ) : NumberField.RingOfIntegers D.E) := by
    simp [← D.piM_mul_star, ← D.piN_mul_star, mul_dvd_mul]
  have h_chosen : principalLevel Unit ((D.M * D.N : ℕ) : NumberField.RingOfIntegers D.E) ≤
      D.chosenLevel :=
    (principalLevel_le_of_dvd h_dvd).trans
      (principalLevel_le_levelOf_of_dvd (w := FinPlace.ofAbovePrimeDividing D.piM D.levelPrime)
        (fun ⟨_, _, hw, _⟩ ↦ hw) (dvd_mul_right ..))
  let f : ℕ := Core.numInfPlaces D.E
  let rank : ℕ := 2 * D.n D.m
  let c : ℕ := 1 + 2 * (6 * (P.q₁ D.towerExp * P.d) * (f * rank) ^ 2) ^ 3
  have h_basis : ((4 * f * rank ^ 2 : ℕ) : ℝ) * log c ≤ D.x ^ 29 := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    simpa only [rank, c, f, Nat.cast_mul, Nat.cast_ofNat] using D.le_of_hasLogBound
  have h_index : (2 * f * (rank : ℝ) ^ 2) ≤ D.x ^ 29 := by
    simpa only [rank, f, Nat.cast_mul, Nat.cast_ofNat] using D.le_of_hasLogBound
  have h_rank : 1 ≤ rank := (D.nat_le_of_hasLogBound : 1 ≤ D.n D.m).trans (by dsimp [rank]; omega)
  have h_scale : D.x ^ 29 * (1 + log (D.M * D.N : ℕ)) ≤ D.x ^ 30 := by
    rw [Nat.cast_mul, Real.log_mul h_level_pos.ne' (Nat.cast_ne_zero.2 D.N_prime.ne_zero)]
    exact D.le_of_hasLogBound
  have h_limit :
      GoodTwists.Selmer.projectionDenominatorLogUpperBound D.f D.r D.t D.halfGap
        D.m D.k D.chosenGroupOrder D.cyclotomicConductor D.b D.x ≤ D.projectionDenominatorLogBudget := by
    simp only [GoodTwists.Selmer.projectionDenominatorLogUpperBound,
      GoodTwists.Selmer.projectionGroupOrderLogCoefficientWithLength,
      show log D.b = D.logB from Real.log_exp _]
    exact D.le_of_hasLogBound
  have h_ratioCoefficient : (8 : ℝ) ≤ (4 * D.f + 3) * D.r := by
    exact_mod_cast (D.nat_le_of_hasLogBound : 8 ≤ (4 * D.f + 3) * D.r)
  have h_ratioBound : ((4 * D.f + 3 : ℝ) * D.r) * log D.chosenGroupOrder + 2 ≤ D.x₁ :=
    D.le_of_hasLogBound
  have h_total := ThetaLift.chainReciprocalLogBound_add_sum_le_of_level_and_weights
    (rank := D.r) (length := D.t) (halfGap := D.halfGap) (size := D.natB)
    (steps := D.m) (sourceRank := D.k) (level := D.M)
    (conductor := D.cyclotomicConductor) (residueRank := D.r * D.t)
    (ratioCoefficient := (4 * D.f + 3) * D.r) (ratioBound := D.x₁)
    (projectionBound := D.projectionDenominatorLogBudget)
    P.conductor_mem_differentIdeal (D.M * D.N) rank h_rank h_chosen
    (by positivity : 0 ≤ D.x) h_basis (by push_cast; exact h_index)
    h_scale D.le_of_hasLogBound (P.algebraMap_mem_cycloField (s := D.towerExp))
    D.t_odd.pos h_exponent
    (by rw [D.cast_natB]; exact D.le_of_hasLogBound)
    (by rw [D.cast_natB]; exact D.le_of_hasLogBound)
    (by rw [D.cast_natB]; exact D.le_of_hasLogBound)
    (Nat.cast_pos.1 h_level_pos) (by simpa only [D.exp_logB] using D.M_mem_Icc.2)
    D.levelPrime_prime D.levelPrime_injective D.levelPrime_modEq_one D.piM_mul_star
    D.nat_le_of_hasLogBound h_ratioCoefficient h_ratioBound
    (by simpa only [D.cast_natB] using! h_limit)
    P.d D.placeOfInt D.weight
    (exp_pos _ : 0 < D.x₁) (D.nat_le_of_hasLogBound : ⌈D.x₁⌉₊ ≤ D.a)
    (fun τ ↦ (D.weight_mem_Icc τ).1) (fun _ ↦ D.le_of_hasLogBound)
    (Module.finrank ℂ D.TargetForm) D.comparisonOperatorArchLogBound
    (D.x ^ 33 + 8 * D.f + 2 * (D.f * D.m / D.k * D.b + 3 * D.x ^ 34))
    (∑ τ : D.Φ, D.jetSize (D.weight τ)) T hT
  convert h_total using 1 <;>
    simp only [New.Data.chainReciprocalArchLogBound, New.Data.chainReciprocalLocalLogBound,
      ThetaLift.chainReciprocalArchLogBound, chainDeterminantRatioScalarLogBound,
      liftDeterminantRatioLogError, mainPairInverseRatioLogError, mainAmount, ClassField.directionAmount,
      sum_sub_distrib]
  case e'_3 => congr 1; ring
  all_goals ring

section VacuumPoint

variable {q₂ : D.CriticalPair} (hq₂ : q₂.HasEmptyRow (Fin 4))
  (y₀ : Fin 12 × Unit → 𝔸f D.E)

/-- The normalized main-pair reciprocal using the test coefficient at the
supplied vacuum point. -/
noncomputable def mainPairReciprocalAtVacuumPoint (j : D.LiftIndex) (a : ↥(heckeMainIndices D.m D.k)) :
    (ClassField.Twist D.E (D.M * D.N)) → ℂ :=
  let hp := isMainPair_lowerPoint_exchangePair_none j a.2
  normalizedMainPairReciprocal hp (mainPairEmptyRow_hasEmptyRow hp) (mainPairTestCoefficient hp hq₂ y₀)

/-- The Hecke factors for lift `j` with main-pair reciprocals evaluated at the supplied vacuum point. -/
noncomputable abbrev liftHeckeFactorsAtVacuumPoint (j : D.LiftIndex)
    (ϑ : ClassField.Twist D.E (D.M * D.N)) :
    ThetaLift.LiftHeckeFactors D.E (↥(heckeMainIndices D.m D.k)) (Σ _ : Option ℤˣ, ℕ) :=
  ThetaLift.LiftHeckeFactors.ofSignedCriticalPairs (exchangePair j)
    (fun i ↦ mainPairReciprocalAtVacuumPoint hq₂ y₀ j i ϑ) (lowerExchangeRatioIndices D.m)

variable (chainExponent : ℤ)
  (U : ∀ (j : D.LiftIndex) (ϑ : (ClassField.Twist D.E (D.M * D.N))), End ℂ (D.descentPair ϑ j).FormV)

/-- The chain reciprocal with the comparison operators and vacuum point fixed
across all twists. -/
noncomputable def chainVolumeReciprocalAtVacuumPoint (ϑ : (ClassField.MFoldTwist D.E (D.M * D.N) D.m)) : ℂ :=
  let jOf (a : ↥(Icc 1 D.m)) : D.LiftIndex := ⟨a.1, mem_Icc.1 a.2⟩
  ThetaLift.normalizedChainVolumeReciprocal (m := D.m) D.TargetForm ϑ.toAutChar
    {w : FinPlace D.E | D.IsChosen w} ϑ.Q untwistedCharacter D.t chainExponent
    (fun a ↦ D.goodLift (ϑ.powTwist (jOf a)) (jOf a))
    (fun a ↦ U (jOf a) (ϑ.powTwist (jOf a)))
    (fun a ↦ liftHeckeFactorsAtVacuumPoint hq₂ y₀ (jOf a) (ϑ.powTwist (jOf a)))

private lemma chainVolumeReciprocalAtVacuumPoint_one :
    chainVolumeReciprocalAtVacuumPoint hq₂ y₀ chainExponent U 1 =
      ∏ a ∈ (Icc 1 D.m).attach,
        let j : D.LiftIndex := ⟨a.1, mem_Icc.1 a.2⟩
        ThetaLift.normalizedLiftVolumeReciprocal (D.goodLift (1 : (ClassField.Twist D.E (D.M * D.N))) j) (U j 1) (1 : (ClassField.Twist D.E (D.M * D.N))).toAutChar
          {w : FinPlace D.E | D.IsChosen w} (1 : (ClassField.Twist D.E (D.M * D.N))).Q
          (liftHeckeFactorsAtVacuumPoint hq₂ y₀ j 1) := by
  let ϑ₀ : ClassField.MFoldTwist D.E (D.M * D.N) D.m := 1
  have h_factor : ThetaLift.chainNormQRatioFactor D.m D.t chainExponent ϑ₀.toAutChar
      {w : FinPlace D.E | D.IsChosen w} ϑ₀.Q untwistedCharacter = 1 := by
    simpa only [ϑ₀, MFoldTwist.toAutChar, toAutChar_one_and_toTwist_one_and_Q_one (E := D.E)
      (levelModulus := D.M * D.N) (m := D.m)] using
      ThetaLift.chainNormQRatioFactor_one_of_liftCharacters
        (FinPlace.finite_divisors_of_mul_star_eq_natCast D.piM_mul_star) D.chiZero D.chiM D.chiMLocal D.chiM_hasWeight
        (fun _ hw ↦ FinPlace.residueCharOnDivisors_eq_one_of_not_divides hw)
        D.nat_le_of_hasLogBound (D.nat_le_of_hasLogBound : D.t ≤ D.gap)
        (D.le_of_hasLogBound : ((D.m * D.gap : ℕ) : ℝ) ≤ 4 * D.b) chainExponent
  rw [chainVolumeReciprocalAtVacuumPoint,
    ThetaLift.normalizedChainVolumeReciprocal_eq_prod_of_factor_eq_one h_factor]
  refine prod_congr rfl fun a _ ↦ ?_
  let j : D.LiftIndex := ⟨a.1, mem_Icc.1 a.2⟩
  exact congrArg (fun (t : ClassField.Twist D.E (D.M * D.N)) ↦
    ThetaLift.normalizedLiftVolumeReciprocal (D.goodLift t j) (U j t) t.toAutChar
      {w : FinPlace D.E | D.IsChosen w} t.Q
      (liftHeckeFactorsAtVacuumPoint hq₂ y₀ j t))
    (MFoldTwist.one_powTwist j)

variable {U}

variable (hy₀ : Parameters.intVacuum (ThetaFunction.V₁₂ P D.towerExp) (Weil.finVec y₀) ≠ 0)

include hy₀

/-! ## Standard data -/

open scoped ComplexOrder in
/-- A nonzero vacuum value ensures the reciprocal at the trivial twist is
nonzero. -/
lemma chainVolumeReciprocalAtVacuumPoint_one_ne_zero
    (h_pos : ∀ (j : D.LiftIndex) (y : D.GoodForm (D.spaceW j)),
      y ≠ 0 → 0 < inner ℂ y ((D.descentPair (1 : (ClassField.Twist D.E (D.M * D.N))) j).pullbackComparison
        (D.goodLift (1 : (ClassField.Twist D.E (D.M * D.N))) j) (U j 1) y)) :
    chainVolumeReciprocalAtVacuumPoint hq₂ y₀ chainExponent U 1 ≠ 0 := by
  let jOf (j : ↥(Icc 1 D.m)) : D.LiftIndex := ⟨j.1, mem_Icc.1 j.2⟩
  let u (j : D.LiftIndex) := D.goodLift (1 : ClassField.Twist D.E (D.M * D.N)) j
  have h := ThetaLift.prod_normalizedLiftVolumeReciprocal_one_ne_zero
    (fun a ↦ u (jOf a)) (fun a ↦ U (jOf a) 1) {w | D.IsChosen w}
    (fun a ↦ liftHeckeFactorsAtVacuumPoint hq₂ y₀ (jOf a) 1)
    (fun a ↦ (D.singleLift_injective (j := jOf a) ClassField.TameChar.one).comp Subtype.val_injective)
    (fun a y hy ↦ ((u (jOf a)).adjoint_inner_right y (U (jOf a) 1 (u (jOf a) y))).symm.trans_ne
      (h_pos (jOf a) y hy).ne')
    (fun a b ↦
      let hp := isMainPair_lowerPoint_exchangePair_none (jOf a) b.2
      normalizedMainPairReciprocal_one_ne_zero hp (mainPairEmptyRow_hasEmptyRow hp)
        (mainPairTestCoefficient_spec hp hq₂ y₀ hy₀).1)
    (fun a ↦ ThetaLift.LiftHeckeFactors.lower_lValue_ne_zero_ofSignedCriticalPairs (exchangePair (jOf a))
      (fun b ↦ mainPairReciprocalAtVacuumPoint hq₂ y₀ (jOf a) b 1)
      (lowerExchangeRatioIndices D.m) D.finite_isChosen)
  rw [chainVolumeReciprocalAtVacuumPoint_one, attach_eq_univ]
  simpa only [jOf, u, Twist.toAutChar_one, Twist.Q_one] using h

open scoped Classical in
/-- At the trivial twist, the archimedean bound is the sum of the bounds for
the stage reciprocals. -/
lemma norm_map_chainVolumeReciprocalAtVacuumPoint_one_le (σ : ℂ ≃+* ℂ)
    (h_orth : ∀ (j : D.LiftIndex) (z : (D.goodLift (1 : (ClassField.Twist D.E (D.M * D.N))) j).range),
      (D.descentPair (1 : (ClassField.Twist D.E (D.M * D.N))) j).IsOrthogonalToFalseLifts D.e₀
        (D.goodLift (1 : (ClassField.Twist D.E (D.M * D.N))) j).rangeᗮ (U j 1 z))
    (h_norm : ∀ (j : D.LiftIndex) (z : (D.goodLift (1 : (ClassField.Twist D.E (D.M * D.N))) j).range),
      (U j 1 z).normSqAt σ ≤ exp D.comparisonOperatorArchLogBound ^ 2 * z.1.normSqAt σ) :
    ‖σ (chainVolumeReciprocalAtVacuumPoint hq₂ y₀ chainExponent U 1)‖ ≤
      exp D.chainReciprocalArchLogBound := by
  let α : ℝ := D.x ^ 33 + 8 * D.f - ∑ τ : D.Φ, D.jetSize (D.weight τ) +
    2 * (D.f * D.m / D.k * D.b + 3 * D.x ^ 34)
  have h_card : (2 : ℝ) * Fintype.card (↥(heckeMainIndices D.m D.k)) = D.k := by
    rw [Fintype.card_coe]
    exact_mod_cast _root_.Exchange.two_mul_card_heckeMainIndices D.m D.k D.k_even
  let jOf (a : ↥(Icc 1 D.m)) : D.LiftIndex := ⟨a.1, mem_Icc.1 a.2⟩
  have h_span (j : D.LiftIndex) :
      (D.goodLift (1 : ClassField.Twist D.E (D.M * D.N)) j).range ≤ Submodule.span ℂ
        {y | y ∈ ((D.descentPair (1 : ClassField.Twist D.E (D.M * D.N)) j).groupAlgAction D.e₀).range ∧
          ∃ z : FinPlace D.E → ℕ → ℂ,
            (D.descentPair (1 : ClassField.Twist D.E (D.M * D.N)) j).HasLiftHeckePolynomial y z} := by
    refine (New.Selmer.range_goodLift_le_span_hasLiftHeckePolynomial j 1).trans (Submodule.span_mono ?_)
    rintro y ⟨_, ⟨c, hy, -, h_c⟩, q, -, h_q⟩
    exact ⟨h_c hy, fun w i ↦ q (w, i), h_q⟩
  have h := ThetaLift.norm_map_prod_normalizedLiftVolumeReciprocal_one_le σ
    (fun j ↦ D.descentPair (1 : ClassField.Twist D.E (D.M * D.N)) (jOf j))
    (fun j ↦ D.goodLift (1 : ClassField.Twist D.E (D.M * D.N)) (jOf j))
    (fun j ↦ U (jOf j) 1) {w | D.IsChosen w}
    (fun j ↦ liftHeckeFactorsAtVacuumPoint hq₂ y₀ (jOf j) 1)
    (fun _ ↦ D.isCentralProj_e₀) (fun j ↦ (D.targetDim_eq_finrank_goodForm_spaceW (jOf j)).symm)
    (fun j ↦ (D.singleLift_injective (j := jOf j) ClassField.TameChar.one).comp Subtype.val_injective)
    (fun j ↦ h_span (jOf j)) (fun j ↦ h_orth (jOf j)) (fun j ↦ h_norm (jOf j))
    (a := fun _ _ ↦ α) (heckeLog := D.k * α)
    (fun j a ↦
      let hp := isMainPair_lowerPoint_exchangePair_none (jOf j) a.2
      norm_map_normalizedMainPairReciprocal_one_le hp (mainPairEmptyRow_hasEmptyRow hp)
        (mainPairTestCoefficient_spec hp hq₂ y₀ hy₀).2.1 σ)
    (fun _ ↦ by simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, h_card, le_refl])
    (fun j ↦ ThetaLift.LiftHeckeFactors.lower_lValue_ne_zero_ofSignedCriticalPairs (exchangePair (jOf j))
      (fun i ↦ mainPairReciprocalAtVacuumPoint hq₂ y₀ (jOf j) i 1)
      (lowerExchangeRatioIndices D.m) D.finite_isChosen)
  rw [chainVolumeReciprocalAtVacuumPoint_one, attach_eq_univ]
  simpa only [Fintype.card_coe, Nat.card_Icc, Nat.add_sub_cancel, α, jOf,
    Twist.toAutChar_one, Twist.Q_one] using h

/-- Evaluate the reciprocal at the good twist of coprime modulus supplied at
the finite place. The bound accounts for the stages and the chain scalar. -/
lemma norm_padic_chainVolumeReciprocalAtVacuumPoint_le (hq₂_ram : q₂.IsRamified)
    {θ : PrimePadicIso → (ClassField.MFoldTwist D.E (D.M * D.N) D.m)}
    (hθ : D.HasRegularTwistBounds θ) (ι : PrimePadicIso)
    (h_orth : ∀ j : D.LiftIndex,
      let ϑ := (θ ι).powTwist j
      ∀ z : (D.goodLift ϑ j).range,
        (D.descentPair ϑ j).IsOrthogonalToFalseLifts D.e₀ (D.goodLift ϑ j).rangeᗮ (U j ϑ z))
    (h_integral : ∀ j : D.LiftIndex,
      let ϑ := (θ ι).powTwist j
      ∀ z : (D.goodLift ϑ j).range, (z : (D.descentPair ϑ j).FormV) ∈ IntegralForm ι.place →
        U j ϑ z ∈ IntegralForm ι.place) :
    Nat.Coprime ι.prime (θ ι).normQ ∧
      ‖ι.iso (chainVolumeReciprocalAtVacuumPoint hq₂ y₀ chainExponent U (θ ι))‖ ≤
        exp (D.chainReciprocalLocalLogBound ι.prime) := by
  let ϑ := θ ι
  let G (j : D.LiftIndex) (i : ↥(heckeMainIndices D.m D.k)) :=
    mainPairReciprocalAtVacuumPoint hq₂ y₀ j i (ϑ.powTwist j)
  have h_ram (j : D.LiftIndex) (p : D.CriticalPair) (u : ℤˣ) (h : p.IsRamified) :
      ‖ι.iso (p.ratio (ϑ.powTwist j) u)⁻¹‖ ≤ exp (D.regularRatioLogBound ι.prime) :=
    hθ.norm_inv_ratio_le ι j p u h
  have h := ThetaLift.norm_padic_normalizedChainVolumeReciprocal_le_of_liftCharacters
    (V := D.TargetForm) (m := D.m) (t := D.t) (k := D.k)
    (M := {w : FinPlace D.E | D.IsChosen w})
    ι chainExponent ϑ D.chiZero D.chiM D.chiMLocal D.chiM_hasWeight
    (fun _ hw ↦ FinPlace.residueCharOnDivisors_eq_one_of_not_divides hw)
    D.nat_le_of_hasLogBound (D.nat_le_of_hasLogBound : D.t ≤ D.gap)
    (D.le_of_hasLogBound : ((D.m * D.gap : ℕ) : ℝ) ≤ 4 * D.b)
    (fun hw ↦ FinPlace.orderOf_residueCharOnDivisors hw)
    (Parameters.q₁_mul_d_dvd_q₂ (P := P) (s := D.towerExp))
    ((show D.m ≤ 8 * D.m by omega).trans_lt D.nat_lt_of_hasLogBound)
    (fun j ↦ D.descentPair (ϑ.powTwist j) j) (fun j ↦ D.goodLift (ϑ.powTwist j) j)
    (fun j ↦ U j (ϑ.powTwist j)) exchangePair G D.m_even D.k_even
    (fun j ↦ (D.targetDim_eq_finrank_goodForm_spaceW j).symm) (hθ.coprime ι)
    (fun j i ↦ by
      cases i with
      | none =>
        change D.chiMLocal ^ (j.val : ℤ) = D.chiMLocal ^ ((1 : ℤ) * j.val)
        rw [one_mul]
      | some _ => rfl)
    (ρ := D.regularRatioLogBound ι.prime) (β := D.regularProjectionLogBound ι.prime)
    (pairing := D.mainPairProjectionPairingLogBound ι.prime)
    (primeSumLog := ThetaFunction.localPrimeSumTotal P.d ι.prime
      (fun e ↦ D.placeOfInt (-ι.prime ^ e)) D.weight * log ι.prime)
    h_ram
    (fun j ↦ (D.singleLift_injective (j := j) (ϑ.powTwist j).toTameChar).comp Subtype.val_injective)
    (fun j ↦ (hθ.hasDenominatorsLe j ι).clearsProjection) h_integral h_orth
    (fun j i ↦
      let hp := isMainPair_lowerPoint_exchangePair_none j i.2
      norm_padic_normalizedMainPairReciprocal_le hp (mainPairEmptyRow_hasEmptyRow hp)
        hq₂ y₀ hy₀ ι (ϑ.powTwist j) (hθ.coprime ι) ((hθ.hasDenominatorsLe j ι).mainPair ⟨_, hp⟩)
        (h_ram j q₂ 1 hq₂_ram))
  exact ⟨hθ.coprime ι, by simpa only [chainVolumeReciprocalAtVacuumPoint, D.card_rowIndex, G, ϑ] using h⟩

end VacuumPoint

end New.Data
