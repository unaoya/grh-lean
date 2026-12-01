module

public import New.AutomorphicForm.ClassCounts.ClassNumberBounds
public import New.JetEstimates.Kernels.GaloisJetBounds
public import New.NumberTheory.Fields.ChosenPlaces.ArchimedeanGeneratorNorm
public import New.NumberTheory.Fields.FieldSizes.ArithmeticScaleBounds
public import New.NumberTheory.Fields.FieldSizes.JetSizeBound
public import New.ThetaLift.ColumnLiftData

/-!
# Archimedean size of the chain on the upper column

The row lengths of each lift diagram bound the conjugate norms of its jet map.
Summing over the classes and translations bounds the squared norm of the chain from
`X_0` to `X_m` by `exp (B + D.chainSize + D.errorUnit)` at every point of `X_m`.
-/

@[expose] public section

noncomputable section

namespace New.Data

section RowLengths

open Nat Finset

variable {P : Parameters} (D : Data P)

/-- The main length of row `i` of a lift diagram at the place `τ`: the number `D.columnCount τ 1` of
columns of height `1` for the first row (`i = 0`), the weight `κ(τ) = D.weight τ` for the next
`k - 1` rows, and `0` for the others. -/
def rowMainLength (τ : D.Φ) (i : ℕ) : ℕ :=
  if i = 0 then D.columnCount τ 1 else if i < D.k then D.weight τ else 0

/-- The number of boxes by which row `i` of a lift diagram may exceed its main length:
`b + offWeight + halfGap ^ 2` for the first row (`i = 0`) and `halfGap ^ 2` for the others. Here
`b = D.natB`, `offWeight = ⌊a / ⌊x₁⌋⌋` and `halfGap = D.r ^ 8` is half the gap `D.gap`. -/
def rowSlack (i : ℕ) : ℕ :=
  (if i = 0 then D.natB + D.offWeight else 0) + D.halfGap ^ 2

/-- The admissible data `D` give the number `m` of lifts, the rank `k` of the first space, index
sets `D.X j` of sizes `n_j = k + j (t + 1)`, and a weight `κ = D.weight` on the set `D.Φ` of
infinite places of the field `D.E`, with values at least `a / x₁`. For a place `τ` the number
`D.columnCount τ h` is the number of columns of height `h` in the highest weight at `τ` of the forms
on the definite space of rank `n_j`. Let `j < m`, and take the Young diagram at `τ` with these
columns for all `h < n_{j+1}`. Then row `i`, counted from `0`, has length at most
`D.rowMainLength τ i + D.rowSlack i`. -/
lemma diagramWeight_le_rowMainLength_add_rowSlack {j : ℕ} (hj : j < D.m) (τ : D.Φ) (i : ℕ) :
    diagramWeight (rankAt fun _ : D.Φ ↦ D.X (j + 1)) D.columnCount (τ, i) ≤
      D.rowMainLength τ i + D.rowSlack i := by
  have h_rows : (diagramWeight (rankAt fun _ : D.Φ ↦ D.X (j + 1)) D.columnCount (τ, i) : ℤ) ≤
      if i = 0 then (D.columnCount τ 1 + D.liftWeight (j + 1) τ : ℤ)
      else if i < D.k then (D.liftWeight (j + 1) τ : ℤ) else (D.m * D.gap : ℕ) := by
    rw [cast_diagramWeight_columnCount, columnCount_one, Nat.cast_mul]
    exact D.liftDiagram_le τ hj i
  have h_weight : D.liftWeight (j + 1) τ ≤ D.weight τ + D.m * D.gap + D.halfGap := by
    grw [liftWeight_eq, show j + 1 ≤ D.m from hj]
  have h_weight_le_natB : D.weight τ ≤ D.natB + D.offWeight := D.weight_le_natB_add_offWeight τ
  have h_gap_le : D.m * D.gap + D.halfGap ≤ D.halfGap ^ 2 := D.nat_le_of_hasLogBound
  rw [rowMainLength, rowSlack]
  -- In each of the three ranges of `i` the bound is linear in the four facts above.
  split_ifs at h_rows ⊢ <;> omega

end RowLengths

open Finset Real Parameters Stirling

/-- For row `i` of the Young diagram of the weight of a lift at the infinite place `τ`, the main
length plus the slack is at most `2 a`, where `a = D.a` is the product `x b` of two scales. The main
length is `a` or `0` for `i = 0`, the weight `D.weight τ` for `0 < i < D.k`, and `0` otherwise; the
slack is the number of boxes by which the row may exceed its main length. -/
lemma rowMainLength_add_rowSlack_le {P : Parameters} (D : Data P) (τ : D.Φ) (i : ℕ) :
    D.rowMainLength τ i + D.rowSlack i ≤ 2 * D.a := by
  have h_slack : D.natB + D.offWeight + D.halfGap ^ 2 ≤ D.a := D.nat_le_of_hasLogBound
  have h_weight : D.weight τ ≤ D.natB + D.offWeight := D.weight_le_natB_add_offWeight τ
  -- Both the main length and the slack are at most `a`.
  have h_main_le : D.rowMainLength τ i ≤ D.a := by
    rw [rowMainLength, columnCount_one, firstRowExcess]
    split_ifs <;> omega
  have h_slack_le : D.rowSlack i ≤ D.a := by
    rw [rowSlack]
    split_ifs <;> omega
  omega

/-- The sum of `s_∞ = D.jetSize` over the lengths of the first `n_j = D.n j` rows, at all infinite
places `τ`, of the Young diagrams of the weight of the lift from `X_j` to `X_{j+1}`. The diagram at
`τ` has `D.columnCount τ h` columns of height `h`. -/
noncomputable def rowSizeSum {P : Parameters} (D : Data P) (j : ℕ) : ℝ :=
  ∑ τ : D.Φ, ∑ i ∈ range (D.n j),
    D.jetSize (diagramWeight (rankAt fun _ : D.Φ ↦ D.X (j + 1)) D.columnCount (τ, i))

/-- The main term `m (#Φ_a s_∞(a) + k ∑ τ, s_∞(κ(τ)))` of the size of the chain of `m` lifts, where
`s_∞ = D.jetSize`, `κ = D.weight`, `k` is the rank of the source and `Φ_a = D.aPlaces` is the set of
`a`-places, the places at which the diagrams have `a` columns of height `1`. -/
noncomputable def chainSize {P : Parameters} (D : Data P) : ℝ :=
  D.m * (#D.aPlaces * D.jetSize D.a + D.k * ∑ τ : D.Φ, D.jetSize (D.weight τ))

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

lemma jetSize_zero {P : Parameters} (D : Data P) : D.jetSize 0 = 0 := by simp [jetSize]

/-- Sum, over the `n_j = D.n j` rows of the Young diagram of lift `j` at the infinite place `τ`, the
size `s_∞ = D.jetSize` of the main length of the row plus `25 log b` times its slack. The main
lengths are `D.columnCount τ 1` for the first row, the weight `κ(τ) = D.weight τ` for the next
`k - 1` rows, with `k = D.k` the rank of the source, and `0` otherwise. The slacks add up to
`b + offWeight + n_j halfGap ^ 2`, where `b = D.natB` and `offWeight` are the two values of `κ` and
`halfGap = D.r ^ 8`. -/
lemma sum_range_jetSize_add_eq {P : Parameters} (D : Data P) (τ : D.Φ) (j : ℕ) :
    ∑ i ∈ range (D.n j), (D.jetSize (D.rowMainLength τ i) + 25 * D.logB * D.rowSlack i) =
      D.jetSize (D.columnCount τ 1) + (D.k - 1) * D.jetSize (D.weight τ) +
        25 * D.logB * (D.natB + D.offWeight + D.n j * D.halfGap ^ 2) := by
  have h_main : ∑ i ∈ range (D.n j), D.jetSize (D.rowMainLength τ i) =
      D.jetSize (D.columnCount τ 1) + (D.k - 1) * D.jetSize (D.weight τ) := by
    -- Split off the row `0`, then the rows `0 < i < k`; the other rows have `s_∞(0) = 0`.
    simp [rowMainLength, apply_ite D.jetSize, D.jetSize_zero, sum_ite, filter_eq', filter_ne',
      ← Nat.Ico_zero_eq_range, n]
  have h_slack :
      ∑ i ∈ range (D.n j), D.rowSlack i = D.natB + D.offWeight + D.n j * D.halfGap ^ 2 := by
    simp [rowSlack, sum_add_distrib, n]
  rw [sum_add_distrib, ← mul_sum, ← Nat.cast_sum, h_main, h_slack]
  norm_cast

/-- The chain has `m = D.m` lifts, and `rowSizeSum j` adds the sizes `s_∞ = D.jetSize` of the row
lengths of the Young diagrams of the weight of lift `j`. The sum over `j < m` is at most
`chainSize = m (#Φ_a s_∞(a) + k ∑ τ, s_∞(κ(τ)))` plus half of `errorUnit = f a log³ b`. Here
`Φ_a = D.aPlaces`, `k = D.k` is the rank of the source, `κ(τ) = D.weight τ` is the weight at the
infinite place `τ`, `f` is the number of infinite places, and `a = x b` for the scales `x`, `b`. -/
lemma sum_rowSizeSum_le {P : Parameters} (D : Data P) :
    ∑ j ∈ range D.m, D.rowSizeSum j ≤ D.chainSize + D.errorUnit / 2 := by
  -- Compare each row with its main length; each box of the slack costs at most `25 log b`.
  have h_log : 0 < D.logB := HasLogBound.pos D
  have h_box : log ((2 * D.a : ℕ) + 1) + log (D.M / P.bigOmega D.towerExp) ≤ 25 * D.logB := by
    grw [show ((2 * D.a : ℕ) + 1 : ℝ) ≤ D.b ^ 2 from D.le_of_hasLogBound,
      D.log_M_div_bigOmega_mem_Icc.2, log_pow, log_exp]
    exact le_of_eq (by ring)
  have h_row (j : ℕ) (hj : j < D.m) (τ : D.Φ) (i : ℕ) :
      D.jetSize (diagramWeight (rankAt fun _ : D.Φ ↦ D.X (j + 1)) D.columnCount (τ, i)) ≤
        D.jetSize (D.rowMainLength τ i) + 25 * D.logB * D.rowSlack i := by
    grw [D.jetSize_le_add (D.diagramWeight_le_rowMainLength_add_rowSlack hj τ i),
      D.rowMainLength_add_rowSlack_le τ i, h_box]
  have h_first : ∑ τ : D.Φ, D.jetSize (D.columnCount τ 1) = #D.aPlaces * D.jetSize D.a := by
    simp [columnCount, apply_ite D.jetSize, D.jetSize_zero]
  let main : ℝ :=
    ∑ τ : D.Φ, D.jetSize (D.columnCount τ 1) + (D.k - 1) * ∑ τ : D.Φ, D.jetSize (D.weight τ)
  let slack : ℝ := D.f * (25 * D.logB * (D.natB + D.offWeight + D.n D.m * D.halfGap ^ 2))
  have h_lift (j : ℕ) (hj : j ∈ range D.m) : D.rowSizeSum j ≤ main + slack := by
    calc D.rowSizeSum j
      _ ≤ ∑ τ : D.Φ, ∑ i ∈ range (D.n j),
          (D.jetSize (D.rowMainLength τ i) + 25 * D.logB * D.rowSlack i) := by
        grw [rowSizeSum, h_row j (mem_range.mp hj)]
      _ ≤ main + slack := by
        simp only [D.sum_range_jetSize_add_eq]
        grw [D.n_mono (mem_range.mp hj).le]
        simp [main, slack, sum_add_distrib, mul_sum]
  -- A lift has `k - 1` further rows with main length `κ(τ)`; as `s_∞ ≥ 0`, we may count `k`.
  have h_nonneg : 0 ≤ ∑ τ : D.Φ, D.jetSize (D.weight τ) := by
    refine sum_nonneg fun τ _ ↦ ?_
    calc (0 : ℝ) ≤ 20 * D.weight τ * D.logB := by positivity
      _ ≤ D.jetSize (D.weight τ) := (D.jetSize_mem_Icc D.nat_le_of_hasLogBound).1
  -- The error is `O(b log b)` for each of the `m f` pairs `(j, τ)`, and `m b ≤ a`.
  have h_error : D.m * slack ≤ D.errorUnit / 2 := D.le_of_hasLogBound
  calc ∑ j ∈ range D.m, D.rowSizeSum j
      ≤ D.m * (main + slack) := by grw [sum_le_sum h_lift, sum_const, card_range, nsmul_eq_mul]
    _ ≤ D.chainSize + D.errorUnit / 2 := by
        grw [mul_add, h_error]
        simp only [main]
        grw [h_first, sub_le_self (D.k : ℝ) zero_le_one, chainSize]

/-- For a weak chain datum `Ψ` for the trivial twist, if the `σ`-conjugate of the source form
has squared norm at most `exp B` at every point of `X_0`, the conjugate of its `Ψ`-combination of
chains has squared norm at most `exp (B + ∑ j < m, rowSizeSum j + 2 (m x^30 + x^60 + m x^50))`
at every finite adelic point of `X_m`. -/
lemma weylNormSq_chainCombination_le {P : Parameters} {D : Data P} {Ψ : D.Translations →₀ ℂ}
    (hΨ : D.IsWeakChainDatum 1 Ψ) {σ : ℂ ≃+* ℂ} {φ : D.SourceForm} {B : ℝ}
    (hB : ∀ g : Gf D.E (D.X 0), weylNormSq (σ ∘ (φ : D.FormX 0).val g) ≤ exp B)
    (g : Gf D.E (D.X D.m)) :
    weylNormSq (σ ∘
        (chainCombination (1 : D.Twist).toTameChar Ψ D.translateDatum D.m φ).val g) ≤
      exp (B + (∑ j ∈ range D.m, D.rowSizeSum j) +
        2 * (D.m * D.x ^ 30 + D.x ^ 60 + D.m * D.x ^ 50)) := by
  let size (j : ℕ) (ξ : WeylIndex (D.X j) D.columnCount → ℂ) : ℝ := √(weylNormSq (σ ∘ ξ))
  let R : ℝ := (∏ j ∈ range D.m, exp (D.x ^ 50 + D.rowSizeSum j / 2)) * √(exp B)
  let ψ : D.FormX D.m := chainCombination (1 : D.Twist).toTameChar Ψ D.translateDatum D.m φ
  let points : ∀ j : ℕ, Gf D.E (D.X j) := Pi.mulSingle D.m g
  have h_point : points D.m = g := Pi.mulSingle_eq_same ..
  have h_term (t : D.Translations) (p : ∀ j : ℕ, Gf D.E (D.X j)) :
      size D.m (kernelProduct (D.liftKernel (1 : D.Twist).toTameChar) (D.translateDatum t)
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
          √(weylNormSq (σ ∘ kernelProduct (D.liftKernel (1 : D.Twist).toTameChar)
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

/-- The chain from `X_0` to `X_m` sends a source form with conjugate squared norm bounded by
`exp B` to one with conjugate squared norm bounded by `exp (B + D.chainSize + D.errorUnit)` at
every finite adelic point. -/
lemma weylNormSq_chainCombination_le_chainSize {P : Parameters} {D : Data P} {Ψ : D.Translations →₀ ℂ}
    (hΨ : D.IsWeakChainDatum 1 Ψ) {σ : ℂ ≃+* ℂ} {φ : D.SourceForm} {B : ℝ}
    (hB : ∀ g : Gf D.E (D.X 0), weylNormSq (σ ∘ (φ : D.FormX 0).val g) ≤ exp B)
    (g : Gf D.E (D.X D.m)) :
    weylNormSq (σ ∘
        (chainCombination (1 : D.Twist).toTameChar Ψ D.translateDatum D.m φ).val g) ≤
      exp (B + D.chainSize + D.errorUnit) := by
  refine (weylNormSq_chainCombination_le hΨ hB g).trans (exp_le_exp.2 ?_)
  have hx (k : ℕ) : D.x ^ k = exp (k * D.logX) := (exp_nat_mul _ _).symm
  have h_overhead : 2 * (D.m * D.x ^ 30 + D.x ^ 60 + D.m * D.x ^ 50) ≤
      D.errorUnit / 2 := by
    simp only [hx]
    exact D.le_of_hasLogBound
  linarith [D.sum_rowSizeSum_le]

end New.Data

end
