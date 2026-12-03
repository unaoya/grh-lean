module

public import New.LowerBound.SingleLiftVolumeReciprocal
public import New.LowerBound.ChainDeterminants.RallisProductDeterminant
public import New.NumberTheory.PrimeSums.PrimeSumRemainder

/-!
# Normalized reciprocal of the chain determinant
-/

open New Analysis AutomorphicForm ClassField CyclotomicTower DiscreteSeries Existence FormalSeries MatrixAlgebra NumberFields PadicHodge SchurModule Selmer ThetaFunction ThetaLift UnitaryGroups Weil

@[expose] public section

open ProductFormula

namespace New.Data

open Submodule Module Real Finset Matrix LevelPlaces.LevelForm LinearMap

variable {P : Parameters} {D : Data P}

/-- The summed logarithmic bound for the scalar in the chain determinant ratio, before raising it to the
target dimension. There are `m.choose 2` pairs and at most `t` factors per pair. -/
noncomputable def chainDeterminantRatioScalarLogBound (D : Data P) : ℝ :=
  (D.m.choose 2 : ℝ) * (D.t * D.x₁)

/-- The twist-modulus power times the product of the ratios over pairs of lifts. -/
noncomputable def chainNormQRatioFactor (D : Data P) (e : ℤ) (ϑ : D.MFoldTwist) : ℝ :=
  (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
    ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ

lemma chainNormQRatioFactor_one (D : Data P) (e : ℤ) :
    chainNormQRatioFactor D e 1 = 1 := by
  simp [chainNormQRatioFactor, D.prod_quotientRatio_one, TameChar.normQ,
    toAutChar_one_and_toTwist_one_and_Q_one]

/-- Multiply the single-lift reciprocals `Fj j (ϑ.powTwist j)` over the chain, with the
factor `((chainNormQRatioFactor D e ϑ : ℂ)⁻¹) ^ D.targetDim`. -/
noncomputable def normalizedChainVolumeReciprocal (e : ℤ)
    (Fj : D.LiftIndex → D.Twist → ℂ) (ϑ : D.MFoldTwist) : ℂ :=
  ((chainNormQRatioFactor D e ϑ : ℂ)⁻¹) ^ D.targetDim *
    ∏ j ∈ (Icc 1 D.m).attach, Fj ⟨j.1, mem_Icc.1 j.2⟩ (ϑ.powTwist ⟨j.1, mem_Icc.1 j.2⟩)

private lemma one_powTwist (j : D.LiftIndex) : (1 : D.MFoldTwist).powTwist j = 1 := by
  have h_inj : Function.Injective (Twist.toTameChar (D := D)) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    simpa only [Twist.mk.injEq] using h
  exact h_inj (mFoldTwist_one_pow j)

lemma normalizedChainVolumeReciprocal_one (e : ℤ)
    (Fj : D.LiftIndex → D.Twist → ℂ) :
    normalizedChainVolumeReciprocal e Fj 1 =
      ∏ j ∈ (Icc 1 D.m).attach, Fj ⟨j.1, mem_Icc.1 j.2⟩ 1 := by
  simp [normalizedChainVolumeReciprocal, chainNormQRatioFactor_one, one_powTwist]

lemma normalizedChainVolumeReciprocal_one_ne_zero (e : ℤ)
    {Fj : D.LiftIndex → D.Twist → ℂ} (hFj : ∀ j : D.LiftIndex, Fj j 1 ≠ 0) :
    normalizedChainVolumeReciprocal e Fj 1 ≠ 0 := by
  rw [normalizedChainVolumeReciprocal_one]
  exact prod_ne_zero_iff.2 fun j _ ↦ hFj ⟨j.1, mem_Icc.1 j.2⟩

open scoped ComplexOrder in
/-- The normalized chain reciprocal times the chain determinant is independent of the twist. -/
lemma normalizedChainVolumeReciprocal_mul_chainDeterminant
    {e : ℤ} {C : ℝ}
    (h_chain : ∀ ϑ : D.MFoldTwist, D.chainDeterminant ϑ =
      ((C * chainNormQRatioFactor D e ϑ : ℝ) : ℂ) ^ D.targetDim *
        ∏ j ∈ Icc 1 D.m, D.singleLiftDeterminant (ϑ.pow j) j)
    {Fj : D.LiftIndex → D.Twist → ℂ} {Kj : D.LiftIndex → ℂ}
    (hFj : ∀ (j : D.LiftIndex) (ϑ : D.Twist), Fj j ϑ * ((D.goodLift ϑ j).normDet : ℂ) ^ 2 = Kj j)
    (ϑ : D.MFoldTwist) :
    normalizedChainVolumeReciprocal e Fj ϑ * D.chainDeterminant ϑ =
      normalizedChainVolumeReciprocal e Fj 1 * D.chainDeterminant 1 := by
  let s := Icc 1 D.m
  let jOf (j : ↥s) : D.LiftIndex := ⟨j.1, mem_Icc.1 j.2⟩
  have h_eval (ϑ : D.MFoldTwist) :
      normalizedChainVolumeReciprocal e Fj ϑ * D.chainDeterminant ϑ =
        (C : ℂ) ^ D.targetDim * ∏ j ∈ s.attach, Kj (jOf j) := by
    have h_prod : (∏ j ∈ s.attach, Fj (jOf j) (ϑ.powTwist (jOf j))) *
        (∏ j ∈ s, D.singleLiftDeterminant (ϑ.pow j) j) = ∏ j ∈ s.attach, Kj (jOf j) := by
      calc _ = ∏ j ∈ s.attach, Fj (jOf j) (ϑ.powTwist (jOf j)) * D.singleLiftDeterminant (ϑ.pow j) j := by
            rw [prod_mul_distrib, s.prod_attach (fun j ↦ D.singleLiftDeterminant (ϑ.pow j) j)]
        _ = _ := prod_congr rfl fun j _ ↦ hFj (jOf j) (ϑ.powTwist (jOf j))
    let q : ℂ := (chainNormQRatioFactor D e ϑ : ℂ) ^ D.targetDim
    have hq : q ≠ 0 := by
      intro h_zero
      have h_eq := h_chain ϑ
      rw [Complex.ofReal_mul, mul_pow] at h_eq
      have h_zero' : (chainNormQRatioFactor D e ϑ : ℂ) ^ D.targetDim = 0 := h_zero
      rw [h_zero', mul_zero, zero_mul] at h_eq
      exact (D.chainDeterminant_pos ϑ).ne' h_eq
    have h_det : D.chainDeterminant ϑ = (C : ℂ) ^ D.targetDim * q *
        ∏ j ∈ s, D.singleLiftDeterminant (ϑ.pow j) j := by
      simpa only [q, s, Complex.ofReal_mul, mul_pow] using h_chain ϑ
    have h_inv : normalizedChainVolumeReciprocal e Fj ϑ = q⁻¹ *
        ∏ j ∈ s.attach, Fj (jOf j) (ϑ.powTwist (jOf j)) := by
      simp only [normalizedChainVolumeReciprocal, inv_pow, q, s, jOf]
    rw [h_inv, h_det]
    calc _ = (q⁻¹ * q) * (C : ℂ) ^ D.targetDim *
          ((∏ j ∈ s.attach, Fj (jOf j) (ϑ.powTwist (jOf j))) *
            ∏ j ∈ s, D.singleLiftDeterminant (ϑ.pow j) j) := by ac_rfl
      _ = _ := by rw [inv_mul_cancel₀ hq, one_mul, h_prod]
  exact (h_eval ϑ).trans (h_eval 1).symm

/-- The archimedean bound at the trivial twist is the product of the single-lift bounds. -/
lemma norm_map_normalizedChainVolumeReciprocal_one_le (e : ℤ)
    {Fj : D.LiftIndex → D.Twist → ℂ} {α : ℝ} (σ : ℂ ≃+* ℂ)
    (hFj : ∀ j : D.LiftIndex, ‖σ (Fj j 1)‖ ≤ exp α) :
    ‖σ (normalizedChainVolumeReciprocal e Fj 1)‖ ≤ exp (D.m * α) := by
  rw [normalizedChainVolumeReciprocal_one, map_prod, norm_prod]
  calc _ ≤ ∏ _j ∈ (Icc 1 D.m).attach, exp α :=
          prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hFj ⟨j.1, mem_Icc.1 j.2⟩
    _ = _ := by rw [prod_const, card_attach, Nat.card_Icc, Nat.add_sub_cancel, ← exp_nat_mul]

/-- At a fixed finite place, combine the ratio-factor bound with the single-lift bounds for
the powers of the same twist. -/
lemma norm_padic_normalizedChainVolumeReciprocal_le (e : ℤ)
    {Fj : D.LiftIndex → D.Twist → ℂ} (ι : PrimePadicIso)
    (ϑ : D.MFoldTwist) (hϑ : (ι.prime : ℕ).Coprime ϑ.normQ)
    {a ρ : ℝ} (hρ : 0 ≤ ρ)
    (hFj : ∀ j : D.LiftIndex, ‖ι.iso (Fj j (ϑ.powTwist j))‖ ≤ exp a)
    (h_ram : ∀ (j : D.LiftIndex) (p : D.CriticalPair) (u : ℤˣ), p.IsRamified →
      ‖ι.iso (p.ratio (ϑ.powTwist j) u)⁻¹‖ ≤ exp ρ) :
    ‖ι.iso (normalizedChainVolumeReciprocal e Fj ϑ)‖ ≤
      exp (D.targetDim * (D.m.choose 2 * (D.t * ρ)) + D.m * a) := by
  have h_q : ‖ι.iso (chainNormQRatioFactor D e ϑ : ℂ)⁻¹‖ ≤ exp (D.m.choose 2 * (D.t * ρ)) := by
    simpa only [chainNormQRatioFactor, prod_sigma', card_sigma_Ioc] using
      norm_padic_inv_rpow_mul_prod_le
        (s := (Ioc 0 D.m).sigma fun i : ℕ ↦ Ioc i D.m)
        (R := fun x ↦ D.quotientRatio x.1 x.2)
        (fun _ hx ↦ D.isRamifiedRatio_of_mem_sigma hx) ι ϑ hϑ hρ h_ram e
  have h_prod : ‖ι.iso (∏ j ∈ (Icc 1 D.m).attach, Fj ⟨j.1, mem_Icc.1 j.2⟩
      (ϑ.powTwist ⟨j.1, mem_Icc.1 j.2⟩))‖ ≤ exp (D.m * a) := by
    rw [map_prod, norm_prod]
    calc _ ≤ ∏ _j ∈ (Icc 1 D.m).attach, exp a :=
            prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hFj ⟨j.1, mem_Icc.1 j.2⟩
      _ = _ := by rw [prod_const, card_attach, Nat.card_Icc, Nat.add_sub_cancel, ← exp_nat_mul]
  rw [normalizedChainVolumeReciprocal, map_mul, norm_mul, map_pow, norm_pow]
  calc _ ≤ exp (D.m.choose 2 * (D.t * ρ)) ^ D.targetDim * exp (D.m * a) := by gcongr
    _ = _ := by rw [← exp_nat_mul, ← exp_add]

end New.Data
