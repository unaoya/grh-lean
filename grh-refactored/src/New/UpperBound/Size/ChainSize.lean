module

public import New.AutomorphicForm.ClassCounts.ClassNumberBounds
public import New.JetEstimates.Kernels.GaloisJetBounds
public import New.NumberTheory.Fields.ChosenPlaces.ArchimedeanGeneratorNorm
public import New.NumberTheory.Fields.FieldSizes.ArithmeticScaleBounds
public import New.NumberTheory.Fields.FieldSizes.JetSizeBound
public import New.YoungDiagram.RowSize
public import New.ThetaLift.ColumnLiftData
public import New.AutomorphicForm.ExponentialSupremum

/-!
# Archimedean size of the chain on the upper column

The row lengths of each lift diagram bound the conjugate norms of its jet map.
Summing over the classes and translations bounds the squared norm of the chain from
`X_0` to `X_m` by `exp (B + D.chainSize + D.errorUnit)` at every point of `X_m`.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Finset Real Parameters Stirling

/-- **One kernel.** Let `j < m`, let `X_j` be the definite hermitian space over `E = D.E` with basis
`D.X j`, and let `Gf` denote the finite adelic points of its unitary group. The theta kernel
`D.liftKernel TameChar.one j` of the lift from `X_j` to `X_{j+1}`, for the trivial twisting
character, acts through the Weil representation `ω` on Schwartz functions. Apply `ω (g, g')` to the
translate `D.translateDatum t j` by `t` of the normalised vacuum function; `jetMap` turns the result
into a linear map between the Weyl modules with column numbers `D.columnCount`, whose coordinates
are indexed by `WeylIndex`. For `σ ∈ Aut ℂ`, this map multiplies the norm √`weylNormSq` of
`σ`-conjugates by at most `exp (x ^ 50 + rowSizeSum j / 2)`. Here `x = D.x` is the scale and
`rowSizeSum j` is the sum of `D.jetSize` over the row lengths of the weight. -/
lemma sqrt_weylNormSq_jetMap_le {P : Parameters} (D : Data P) (σ : ℂ ≃+* ℂ) (t : D.Translations)
    {j : ℕ} (hj : j < D.m) (g : Gf D.E (D.X j)) (g' : Gf D.E (D.X (j + 1)))
    (ξ : WeylIndex (D.X j) D.columnCount → ℂ) :
    √(weylNormSq (σ ∘ (D.liftKernel TameChar.one j).jetMap
        ((D.liftKernel TameChar.one j).ω (g, g') (D.translateDatum t j)) ξ)) ≤
      exp (D.x ^ 50 + D.rowSizeSum j / 2) * √(weylNormSq (σ ∘ ξ)) := by
  -- Apply the bound for the jets of one translate of the vacuum with growth rate `a + 1`. Its
  -- terms other than `rowSizeSum j` add up to at most `x ^ 50`, as each row has length `≤ 2 a`.
  let const : ℝ := P.constantBound * (P.q₀ * towerDeg D.towerExp * (D.n (j + 1) * D.n j) + 1) ^ 2
  let count : ℝ :=
    Fintype.card (P.Φ D.towerExp) * (D.n (j + 1) * D.n j) * log (2 * ((D.a : ℝ) + 1) + 2)
  let lengths : ℝ := ∑ τ : D.Φ, ∑ i ∈ range (D.n j),
    (diagramWeight (rankAt fun _ : D.Φ ↦ D.X (j + 1)) D.columnCount (τ, i) : ℝ) / (D.a + 1)
  have h_other : const + count + lengths / 2 ≤ D.x ^ 50 := by
    -- The instance bounds the index `j` for `le_of_hasLogBound`.
    have h_upper : D.HasLogUpper (j : ℕ) (D.logX / 2 + 2) := D.hasLogUpper_of_le hj.le
    simp only [const, count, lengths]
    grw [D.diagramWeight_le_rowMainLength_add_rowSlack hj, D.rowMainLength_add_rowSlack_le]
    simp only [n, sum_const, card_univ, card_range, nsmul_eq_mul]
    push_cast
    exact D.le_of_hasLogBound
  have h_kernel : √(weylNormSq (σ ∘ (D.liftKernel TameChar.one j).jetMap
      ((D.liftKernel TameChar.one j).ω (g, g') (D.translateDatum t j)) ξ)) ≤
      exp (const + (count + (lengths + D.rowSizeSum j) / 2)) * √(weylNormSq (σ ∘ ξ)) := by
    refine (P.sqrt_weylNormSq_schurJet_le_of_isVacuumCombination
      (P.isVacuumCombination_finHeisenbergOp (D.homX j) (t j)) g g' D.a.succPNat
      (D.isLiftWeight_columnCount j) ξ).trans_eq ?_
    -- The conjugate of `piMBar` that scales the jets has squared norm `M`, and `#X_j = n_j`.
    rw [norm_map_star_piMBar_sq, Parameters.jetSizeBound, schurGrowthExponent,
      Fintype.card_prod (P.Φ D.towerExp), Fintype.card_prod, card_X, card_X]
    simp [const, count, lengths, rowSizeSum, jetSize, add_assoc, sum_add_distrib]
  grw [h_kernel, show const + (count + (lengths + D.rowSizeSum j) / 2) ≤
    D.x ^ 50 + D.rowSizeSum j / 2 by linarith]

/-- For a weak chain datum `Ψ` for the trivial twist, if the `σ`-conjugate of the source form
has squared norm at most `exp B` at every point of `X_0`, the conjugate of its `Ψ`-combination of
chains has squared norm at most `exp (B + ∑ j < m, rowSizeSum j + 2 (m x^30 + x^60 + m x^50))`
at every finite adelic point of `X_m`. -/
lemma weylNormSq_chainCombination_le {P : Parameters} {D : Data P} {Ψ : D.Translations →₀ ℂ}
    (hΨ : D.IsWeakChainDatum .one Ψ) {σ : ℂ ≃+* ℂ} {φ : D.SourceForm} {B : ℝ}
    (hB : ∀ g : Gf D.E (D.X 0), weylNormSq (σ ∘ (φ : D.FormX 0).val g) ≤ exp B)
    (g : Gf D.E (D.X D.m)) :
    weylNormSq (σ ∘
        (chainCombination (TameChar.one : D.TameChar) Ψ D.translateDatum D.m φ).val g) ≤
      exp (B + (∑ j ∈ range D.m, D.rowSizeSum j) +
        2 * (D.m * D.x ^ 30 + D.x ^ 60 + D.m * D.x ^ 50)) := by
  let size (j : ℕ) (ξ : WeylIndex (D.X j) D.columnCount → ℂ) : ℝ := √(weylNormSq (σ ∘ ξ))
  let R : ℝ := (∏ j ∈ range D.m, exp (D.x ^ 50 + D.rowSizeSum j / 2)) * √(exp B)
  let ψ : D.FormX D.m := chainCombination (TameChar.one : D.TameChar) Ψ D.translateDatum D.m φ
  let points : ∀ j : ℕ, Gf D.E (D.X j) := Pi.mulSingle D.m g
  have h_point : points D.m = g := Pi.mulSingle_eq_same ..
  have h_term (t : D.Translations) (p : ∀ j : ℕ, Gf D.E (D.X j)) :
      size D.m (kernelProduct (D.liftKernel (TameChar.one : D.TameChar)) (D.translateDatum t)
        φ.val p D.m) ≤ R :=
    apply_kernelProduct_le_prod_mul _ (fun j _ ↦ size j) (fun _ ↦ exp_nonneg _)
      (fun _ ↦ D.sqrt_weylNormSq_jetMap_le σ t) (fun g ↦ sqrt_le_sqrt (hB g)) p
  have h_coeff : ∑ t ∈ Ψ.support, ‖σ (Ψ t)‖ ≤ exp (D.x ^ 60) := hΨ.sum_norm_le rfl σ
  have h_count : (Fintype.card (∀ j : Fin D.m, StdClasses (D.levelX j)) : ℝ) ≤
      exp (D.x ^ 30) ^ D.m := by
    have h_classes (j : Fin D.m) :
        (Fintype.card (StdClasses (D.levelX j)) : ℝ) ≤ exp (D.x ^ 30) := by
      rw [← Nat.card_eq_fintype_card]
      exact D.card_stdClasses_le_exp (principalLevel_le_levelX ..)
        (by grw [card_X, D.n_mono j.isLt.le])
    grw [Fintype.card_pi, Nat.cast_prod, h_classes, prod_const, card_univ, Fintype.card_fin]
  -- The value of the chain at `g` is a sum over classes and translations.
  have h_chain :
      size D.m (ψ.val g) ≤ exp (D.x ^ 30) ^ D.m * (exp (D.x ^ 60) * R) := by
    unfold size at h_term ⊢
    rw [← h_point, chainCombination_eq_sum hΨ.isJointlyInvariant]
    calc
      _ ≤ ∑ c : ∀ j : Fin D.m, StdClasses (D.levelX j), ∑ t ∈ Ψ.support, ‖σ (Ψ t)‖ *
          √(weylNormSq (σ ∘ kernelProduct (D.liftKernel (TameChar.one : D.TameChar))
            (D.translateDatum t) φ.val (classPoints c points) D.m)) := by
        grw [sqrt_weylNormSq_sum_le, sqrt_weylNormSq_sum_le]
        simp
      _ ≤ exp (D.x ^ 30) ^ D.m * (exp (D.x ^ 60) * R) := by
        grw [h_term]
        simp only [← sum_mul, sum_const, card_univ, nsmul_eq_mul]
        grw [h_count, h_coeff, mul_assoc]
  calc weylNormSq (σ ∘ ψ.val g)
    _ = size D.m (ψ.val g) ^ 2 := (sq_sqrt (weylNormSq_nonneg _)).symm
    _ ≤ (exp (D.x ^ 30) ^ D.m * (exp (D.x ^ 60) * R)) ^ 2 :=
      pow_le_pow_left₀ (sqrt_nonneg _) h_chain _
    _ = exp (B + (∑ j ∈ range D.m, D.rowSizeSum j) +
        2 * (D.m * D.x ^ 30 + D.x ^ 60 + D.m * D.x ^ 50)) := by
      simp only [R, ← exp_nat_mul, ← exp_sum, sum_add_distrib, ← sum_div, ← exp_half, ← exp_add,
        sum_const, card_range, nsmul_eq_mul]
      congr 1
      ring

/-- The supremum bound for a weak chain datum, with the row and kernel costs kept explicit. -/
lemma iSup_weylNormSq_chainCombination_le {P : Parameters} {D : Data P} {Ψ : D.Translations →₀ ℂ}
    (hΨ : D.IsWeakChainDatum .one Ψ) (σ : ℂ ≃+* ℂ) (φ : D.SourceForm) :
    (⨆ g : Gf D.E (D.X D.m), ENNReal.ofReal (weylNormSq (σ ∘
      (chainCombination (TameChar.one : D.TameChar) Ψ D.translateDatum D.m φ).val g))) ≤
    ENNReal.ofReal (exp ((∑ j ∈ range D.m, D.rowSizeSum j) +
      2 * (D.m * D.x ^ 30 + D.x ^ 60 + D.m * D.x ^ 50))) *
      (⨆ g : Gf D.E (D.X 0), ENNReal.ofReal (weylNormSq (σ ∘ (φ : D.FormX 0).val g))) := by
  apply (forall_le_exp_add_iff_iSup_ofReal_le _ _ _).mp
  intro B hB g
  simpa only [← add_assoc] using weylNormSq_chainCombination_le hΨ hB g

/-- The chain from `X_0` to `X_m` sends a source form with conjugate squared norm bounded by
`exp B` to one with conjugate squared norm bounded by `exp (B + D.chainSize + D.errorUnit)` at
every finite adelic point. -/
lemma weylNormSq_chainCombination_le_chainSize {P : Parameters} {D : Data P} {Ψ : D.Translations →₀ ℂ}
    (hΨ : D.IsWeakChainDatum .one Ψ) {σ : ℂ ≃+* ℂ} {φ : D.SourceForm} {B : ℝ}
    (hB : ∀ g : Gf D.E (D.X 0), weylNormSq (σ ∘ (φ : D.FormX 0).val g) ≤ exp B)
    (g : Gf D.E (D.X D.m)) :
    weylNormSq (σ ∘
        (chainCombination (TameChar.one : D.TameChar) Ψ D.translateDatum D.m φ).val g) ≤
      exp (B + D.chainSize + D.errorUnit) := by
  refine (weylNormSq_chainCombination_le hΨ hB g).trans (exp_le_exp.2 ?_)
  have hx (k : ℕ) : D.x ^ k = exp (k * D.logX) := (exp_nat_mul _ _).symm
  have h_overhead : 2 * (D.m * D.x ^ 30 + D.x ^ 60 + D.m * D.x ^ 50) ≤
      D.errorUnit / 2 := by
    simp only [hx]
    exact D.le_of_hasLogBound
  linarith [D.sum_rowSizeSum_le]
/-- The supremum bound for the chain in terms of its size and one error unit. -/
lemma iSup_weylNormSq_chainCombination_le_chainSize {P : Parameters} {D : Data P}
    {Ψ : D.Translations →₀ ℂ} (hΨ : D.IsWeakChainDatum .one Ψ) (σ : ℂ ≃+* ℂ) (φ : D.SourceForm) :
    (⨆ g : Gf D.E (D.X D.m), ENNReal.ofReal (weylNormSq (σ ∘
      (chainCombination (TameChar.one : D.TameChar) Ψ D.translateDatum D.m φ).val g))) ≤
    ENNReal.ofReal (exp (D.chainSize + D.errorUnit)) *
      (⨆ g : Gf D.E (D.X 0), ENNReal.ofReal (weylNormSq (σ ∘ (φ : D.FormX 0).val g))) := by
  apply (forall_le_exp_add_iff_iSup_ofReal_le _ _ _).mp
  intro B hB g
  simpa only [← add_assoc] using weylNormSq_chainCombination_le_chainSize hΨ hB g


end New.Data

end
