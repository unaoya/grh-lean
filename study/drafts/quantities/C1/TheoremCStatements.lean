module

public import New.LowerBound.TheoremC

/-!
# 案：定理 C の中の、高さの主張の書き換え（調査 1、定理 C の側）

何の案か：`HeightLe` を結論に持つ宣言ごとの、新しい主張。高さの一つの主張を、次の二つに分ける。
* **無限**：名指しした、ひねらない数 `H` について `∀ σ, ‖σ H‖ ≤ exp α`。ひねりも `ι` も出てこない。
* **局所**：一つの `ι` と、`ι` で良い一つのひねり `ϑ` について `‖ι (H * y ϑ)‖ ≤ exp (e p)`。
  族 `θ : PrimePadicIso → MFoldTwist` は出てこない。
族 `θ` と、素数についての和は、定理 C の証明（最後）にだけ出る。

依存する既存の宣言（`grh-snapshot`、印 snap-20261202-10）：
`New.Data.HasDenominatorsLe`、`ClearsProjection`（`New/GoodTwists/Statement.lean`）、
`IsComparisonOperator`、`liftCompression`、`comparisonDet_spec`、
`norm_padic_det_liftCompression_le`、`norm_map_det_liftCompression_le`
（`New/LowerBound/ComparisonOperators/OperatorHeight.lean`）、
`exists_isTestForm_le_norm_inner_normalizedPairLift`（`HeckeValues/TestFormPairings.lean`）、
`heckeValueRatioFactors_spec`（`HeckeValues/HeckeValueFactors.lean`）、
`emptyRowPair`、`heightLe_norm_normalizedPairLift_sq`（`HeckeValues/UntwistedLiftNormHeight.lean`）、
`heightLe_inv_ratio`、`heightLe_inv_heckeValueProd_div`（`HeckeValues/InverseRatioHeight.lean`）、
`heightLe_liftDeterminant_ratio`（`LiftDeterminantHeight.lean`）、
`exists_chainDeterminant_one_div_eq`、`heightLe_chainDeterminant_one_div`
（`ChainDeterminantHeight.lean`）、`exists_mFoldTwist_hasDenominatorsLe`
（`RegularFamily/TwistAtOnePrime.lean`）。

**コンパイルしていない。**証明は全部 `sorry`。理由：どれも、いまの証明の行を、
「`HeightLe.of_mul_le` に渡す前」の二つの `have`（無限・局所）に分けて取り出すもので、
新しい数学は無い。どの行が移るかを、各主張の注釈に書いた。
型の細部（`D.Twist` と `D.MFoldTwist`、`powTwist` と `pow`、暗黙の引数、`Fact` の instance）は
合わせていない。主張の形の案として読むこと。
-/

@[expose] public section

noncomputable section

namespace New.Data

open Finset Real CriticalPair

variable {P : Parameters} {D : Data P}

/-! ### 0. 一つの `ι` での「良いひねり」

いまの `IsRegularFamily θ …` は「すべての `ι` で、`θ ι` が `ι` で良い」。その一つ分。
`exists_mFoldTwist_hasDenominatorsLe` の結論が、ちょうどこの形。 -/

/-- `m` 重のひねり `ϑ` は、`ι ∣ p` で良い：導手が `p` と素、分岐する対の比の逆数が `ι` で
`exp ratioBound` 以下、射影の分母の二つの評価が成り立つ。数 `ratioBound` などは `p` での値。 -/
structure IsRegularAt (ι : PrimePadicIso) (ϑ : D.MFoldTwist)
    (ratioBound projectionBound mainPairBound : ℝ) : Prop where
  coprime : Nat.Coprime ι.prime ϑ.normQ
  norm_inv_ratio_le (j : D.LiftIndex) (p : D.CriticalPair) (s : ℤˣ) (hp : p.IsRamified) :
    ‖ι.iso (p.ratio (ϑ.powTwist j) s)⁻¹‖ ≤ Real.exp ratioBound
  hasDenominatorsLe (j : D.LiftIndex) :
    D.HasDenominatorsLe ι.iso (ϑ.powTwist j) j projectionBound mainPairBound

/-- すべての `ι` に、`ι` で良いひねりがある（いまの `exists_mFoldTwist_hasDenominatorsLe`）。 -/
lemma exists_isRegularAt (ι : PrimePadicIso) :
    ∃ ϑ : D.MFoldTwist, D.IsRegularAt ι ϑ (D.regularRatioLogBound ι.prime)
      (D.regularProjectionLogBound ι.prime) (D.regularDenominatorBound ι.prime) := by
  sorry -- いまの補題の言い換え（`ThePrime`、`PadicIso` の instance を立てる）。

/-! ### 1. `heightLe_norm_normalizedPairLift_sq`（`H = mult`）

いま：`HeightLe (x^33 + 8f - ∑ jetSize) (fun _ ↦ ‖φ₁‖²)`。族は定数、`H = I_q / ‖φ₁‖²`。
新しい形：乗数を定義にし、無限の評価と、等式を別に述べる。局所の評価は、いまある
`norm_integralAlgebraicPart_one_le_one`（すべての `ι` で `‖ι I_q‖ ≤ 1`）で、ひねりは出ない。 -/

/-- 主な対 `p` の、ひねらない持ち上げのノルムの分母を払う数
`mult = I_q / ‖φ₁‖²`。`q` は、同じ階数の、空の行の対。 -/
def mainPairMultiplier {j : ℕ} {p : D.CriticalPair} (hp : p.IsMainPair j) : ℂ :=
  sorry -- いまの証明の `mult`（`UntwistedLiftNormHeight.lean:115`）。`q` を作る所の証明項を
        -- 定義の中に持ち込む必要がある（`emptyRowPair` の引数）。形だけ書く。

/-- 無限：`mult` の共役は、`exp (x^33 + 8f - ∑ jetSize)` 以下。主項の出どころ。 -/
lemma norm_map_mainPairMultiplier_le {j : ℕ} {p : D.CriticalPair} (hp : p.IsMainPair j)
    (σ : ℂ ≃+* ℂ) :
    ‖σ (mainPairMultiplier hp)‖ ≤
      exp (D.x ^ 33 + 8 * D.f - ∑ τ : D.Φ, D.jetSize (D.weight τ)) := by
  sorry -- いまの証明の `h_conj` と、`normPreservingAut` の段（116〜148 行）。

/-- 局所：`mult * ‖φ₁‖²` は、すべての `ι` で整（ひねりによらない）。 -/
lemma norm_mainPairMultiplier_mul_norm_sq_le_one {j : ℕ} {p : D.CriticalPair}
    (hp : p.IsMainPair j) (ι : PrimePadicIso) :
    ‖ι.iso (mainPairMultiplier hp * ‖normalizedPairLift hp.hasLiftRank TameChar.one‖ ^ 2)‖ ≤ 1 := by
  sorry -- いまの証明の最後の段（150〜153 行）。`norm_integralAlgebraicPart_one_le_one`。

/-! ### 2. `heightLe_inv_ratio` の中の `h_pair`（`H = c₀ * conj c₀`）と `h_proj`（`H = 1`）

試験形式の定数 `c₀` は、いまは存在定理の中。名指しするには定義にする
（証明を読むと `c₀ = t * L_twist * L` で、`t = sharpnessVacuumScale …`、`L = algebraicPartMean …`）。
下では、`c₀` を引数にして、性質を仮定として渡す形で書く。 -/

/-- 局所：ひねった持ち上げのノルムは、`ι` で、あまり割れない。試験形式 `Ξ`、`Ξ'` は主張から消える。
`β` は `HasDenominatorsLe` の `mainPairBound`。 -/
lemma norm_mul_ratio_sq_div_norm_sq_le {j : D.LiftIndex} {mainPair q₂ : D.CriticalPair}
    (hMainPair : mainPair.IsMainPair j) (hq₂ : q₂.HasEmptyRow (Fin 4)) {c₀ : ℂ} (hc₀ : c₀ ≠ 0)
    (ι : PrimePadicIso) (ϑ : D.Twist) (hϑ : Nat.Coprime ι.prime ϑ.normQ)
    -- `c₀` の局所の性質（`exists_isTestForm_le_norm_inner_normalizedPairLift` の第三の成分）を、
    -- `ι` と `ι.conj` で
    (h_test : True)
    {βproj β : ℝ} (h_den : D.HasDenominatorsLe ι.iso ϑ j βproj β) :
    ‖ι.iso (c₀ * star c₀ * q₂.ratio ϑ ^ 2 /
        (‖normalizedPairLift hMainPair.hasLiftRank ϑ‖ : ℂ) ^ 2)‖ ≤
      exp (β + 2 * (D.localPrimeSumTotal ι.prime * log ι.prime)) := by
  sorry -- いまの証明の `exists_tests`、`h_proj_local`、`h_pair_local`、`h_norm`（112〜180 行）。
        -- `‖φ‖² = ⟪Ξ, φ⟫ ⟪φ, Ξ'⟫ / ⟪pr Ξ, pr Ξ'⟫` で、`Ξ` は消える。

/-- 局所：主な対の比の逆数に、ひねらない二つの数 `mult` と `c₀ conj c₀` を掛けたもの。
一つの `ι`、`ι` で良い一つのひねり `ϑ`。 -/
lemma norm_cleared_inv_ratio_le {j : D.LiftIndex} {mainPair : D.CriticalPair}
    (hMainPair : mainPair.IsMainPair j) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) (h_test : True)
    (ι : PrimePadicIso) (ϑ : D.MFoldTwist) {rr pr mp : ℝ} (hϑ : D.IsRegularAt ι ϑ rr pr mp) :
    ‖ι.iso (mainPairMultiplier hMainPair * (c₀ * star c₀) *
        (mainPair.ratio (ϑ.powTwist j))⁻¹)‖ ≤
      exp (mp + 2 * rr + 2 * (D.localPrimeSumTotal ι.prime * log ι.prime)) := by
  sorry -- `h_four`（181〜197 行）の等式と、上の二つの局所の補題、`norm_inv_ratio_le`（`q₂` は分岐）。
        -- `N(Q)` の冪は `ι` で `1` 以下（198〜201 行）。

/-- 無限：`mult * c₀ * conj c₀` の共役。 -/
lemma norm_map_mainPairMultiplier_mul_le {j : D.LiftIndex} {mainPair : D.CriticalPair}
    (hMainPair : mainPair.IsMainPair j) {c₀ : ℂ}
    (hc₀_small : ∀ σ : ℂ ≃+* ℂ, ‖σ c₀‖ ≤ exp (D.f * D.m / D.k * D.b + 3 * D.x ^ 34))
    (σ : ℂ ≃+* ℂ) :
    ‖σ (mainPairMultiplier hMainPair * (c₀ * star c₀))‖ ≤
      exp ((D.x ^ 33 + 8 * D.f - ∑ τ : D.Φ, D.jetSize (D.weight τ)) +
        2 * (D.f * D.m / D.k * D.b + 3 * D.x ^ 34)) := by
  sorry -- `norm_map_mainPairMultiplier_le` と、いまの `h_pair_arch`（159〜161 行）。

/-! ### 3. `heightLe_inv_heckeValueProd_div`

`A = heckeMainIndices D`（`2 #A = k`）、`B = heckeRamifiedIndices D`（`#B = 5 m`）。
乗数は `K_j = (∏_{a ∈ A} mult_a * c₀_a * conj c₀_a) ^ 2`。 -/

/-- 持ち上げ `j` のヘッケの値の比を払う、ひねらない数。`c₀ a` は主な対 `a` の試験形式の定数。 -/
def heckeMultiplier (j : D.LiftIndex) (c₀ : ℕ → ℂ) : ℂ :=
  sorry -- `(∏ a ∈ heckeMainIndices D, mainPairMultiplier (h_main a) * (c₀ a * star (c₀ a))) ^ 2`

/-- 無限。 -/
lemma norm_map_heckeMultiplier_le (j : D.LiftIndex) (c₀ : ℕ → ℂ) (σ : ℂ ≃+* ℂ) :
    ‖σ (heckeMultiplier j c₀)‖ ≤
      exp (D.k * ((D.x ^ 33 + 8 * D.f - ∑ τ : D.Φ, D.jetSize (D.weight τ)) +
        2 * (D.f * D.m / D.k * D.b + 3 * D.x ^ 34))) := by
  sorry -- 積の各因子に `norm_map_mainPairMultiplier_mul_le`。`2 #A = k`。

/-- 局所。一つの `ι`、`ι` で良い一つのひねり。 -/
lemma norm_heckeMultiplier_mul_inv_heckeValueProd_div_le (j : D.LiftIndex) (c₀ : ℕ → ℂ)
    (ι : PrimePadicIso) (ϑ : D.MFoldTwist) {rr pr mp : ℝ} (hϑ : D.IsRegularAt ι ϑ rr pr mp) :
    ‖ι.iso (heckeMultiplier j c₀ *
        (heckeValueProd j (ϑ.powTwist j) / heckeValueProd j 1)⁻¹)‖ ≤
      exp (10 * D.m * rr +
        D.k * (mp + 2 * rr + 2 * (D.localPrimeSumTotal ι.prime * log ι.prime))) := by
  sorry -- `heckeValueRatioFactors_spec` の等式。主な対に `norm_cleared_inv_ratio_le`、
        -- 分岐する対に `hϑ.norm_inv_ratio_le`。`N(Q)` の整数乗は `ι` で単数（`hϑ.coprime`）。

/-! ### 4. `heightLe_liftDeterminant_ratio`（持ち上げ一本の費用）

乗数は `H_j = det (pr U_1) * K_j ^ d`、`d = finrank (GoodForm (spaceW j))`。
`det (pr U_1)` の二つの評価は、いまある補題そのまま
（`norm_map_det_liftCompression_le`、`norm_padic_det_liftCompression_le`）。
private の `heightLe_det_liftCompression_div` は要らなくなる。 -/

/-- 等式（すべてのひねりで）。いまの証明の `h_eq`（115〜125 行）を、割らない形にしたもの。 -/
lemma det_liftCompression_one_mul_liftDeterminant_div {j : D.LiftIndex}
    {U : ∀ ϑ : D.Twist, Module.End ℂ (D.descentPair ϑ j).FormV} (hU : IsComparisonOperator j U)
    (ϑ : D.MFoldTwist) :
    (liftCompression U 1).det * (D.liftDeterminant 1 j / D.liftDeterminant ϑ j) =
      (liftCompression U (ϑ.powTwist j)).det *
        (heckeValueProd j (ϑ.powTwist j) / heckeValueProd j 1)⁻¹ ^
          Module.finrank ℂ (D.GoodForm (D.spaceW j)) := by
  sorry -- `hU.comparisonDet_spec` を `ϑ ^ j` と `1` に当てて割る。

/-- 局所：持ち上げ一本。 -/
lemma norm_cleared_liftDeterminant_ratio_le {j : D.LiftIndex}
    {U : ∀ ϑ : D.Twist, Module.End ℂ (D.descentPair ϑ j).FormV} (hU : IsComparisonOperator j U)
    (c₀ : ℕ → ℂ) (ι : PrimePadicIso) (ϑ : D.MFoldTwist) {rr pr mp : ℝ}
    (hϑ : D.IsRegularAt ι ϑ rr pr mp) :
    let d := Module.finrank ℂ (D.GoodForm (D.spaceW j))
    ‖ι.iso ((liftCompression U 1).det * heckeMultiplier j c₀ ^ d *
        (D.liftDeterminant 1 j / D.liftDeterminant ϑ j))‖ ≤
      exp (d * (D.r * pr + (10 * D.m * rr +
        D.k * (mp + 2 * rr + 2 * (D.localPrimeSumTotal ι.prime * log ι.prime))))) := by
  sorry -- 上の等式、`hU.norm_padic_det_liftCompression_le … (hϑ.hasDenominatorsLe j).clearsProjection`、
        -- `norm_heckeMultiplier_mul_inv_heckeValueProd_div_le` の `d` 乗。

/-- 無限：持ち上げ一本の乗数。 -/
lemma norm_map_liftMultiplier_le {j : D.LiftIndex}
    {U : ∀ ϑ : D.Twist, Module.End ℂ (D.descentPair ϑ j).FormV} (hU : IsComparisonOperator j U)
    (c₀ : ℕ → ℂ) (σ : ℂ ≃+* ℂ) :
    let d := Module.finrank ℂ (D.GoodForm (D.spaceW j))
    ‖σ ((liftCompression U 1).det * heckeMultiplier j c₀ ^ d)‖ ≤
      exp (d * (3 * (D.f * D.m * D.b * D.logB ^ 2) +
        D.k * ((D.x ^ 33 + 8 * D.f - ∑ τ : D.Φ, D.jetSize (D.weight τ)) +
          2 * (D.f * D.m / D.k * D.b + 3 * D.x ^ 34)))) := by
  sorry -- `hU.norm_map_det_liftCompression_le σ` と `norm_map_heckeMultiplier_le`。

/-! ### 5. 鎖と、定理 C の組み立て

`heightLe_chainDeterminant_one_div`、`HasSmallRatios.heightLe_inv_rpow_mul_prod`（と、その
二つの包み）、`HasSmallRatios.height_le`、`IsRegularFamily.heightLe_of_eq_zpow_mul` は、
`H = 1` の主張。新しい形は、局所の評価だけ：

  `‖ι.iso ((N(ϑ) ^ (e/2) * ∏ a ∈ s, F a ϑ)⁻¹)‖ ≤ exp (#s * (t * rr))`（`ϑ` は `ι` で良い）。

証明は、いまの `rpow_mul` の `h_unit` と、`norm_inv_ratio_le` の積。高さの計算は要らない。

定理 C の証明の中で、乗数と、ひねった数を、次で置く。

  `H := ∏ j ∈ Icc 1 m, (liftCompression (U j) 1).det * heckeMultiplier j (c₀ j) ^ d`
  `𝒯 ϑ := H * ((‖γ ϑ‖ ^ 2)⁻¹) ^ n' * (D.chainDeterminant 1 / D.chainDeterminant ϑ)`

* 無限：`‖σ H‖ ≤ exp (d * m * (3 A + k * (…)))`（`norm_map_liftMultiplier_le` の積）。
* 局所：`ϑ` が `ι` で良ければ `‖ι (𝒯 ϑ)‖ ≤ exp (τ p)`。`τ p` は、
  `n' * 2 m² t rr_p + d * (C(m,2) t rr_p + m * (r pr_p + 10 m rr_p + k (mp_p + 2 rr_p + 2 lps_p log p)))`。
* 二つの顔：`H * Gram(1) = |γ ϑ|^(2n') Gram(ϑ) * 𝒯 ϑ`（`det_gram_comp`。いまの `h_factor`）。
* 数の補題：`α + ∑_{p ∈ U} τ p ≤ n' * auxiliaryScalarInverseNormSqHeightBound +
    d * (m * liftDeterminantRatioLogError + chainDeterminantRatioScalarLogBound - mainAmount)`。
  使うのは、いまある四つの和の評価（`sum_regularRatioLogBound_le`、
  `sum_regularProjectionLogBound_le`、`sum_regularDenominatorBound_le`、
  `sum_localPrimeSumTotal_mul_log_le`）と、`-∑ jetSize + ∑ primeSum = -directionAmount`。
* 最後に `covolume_add_index_nonneg_of_two_faces`（`ProductFormulaLemma.lean` の案）。
定理 C の主張（`integral_forms_long_of_signedIndexAtLe`）は変わらない。 -/

/-- 局所：鎖の体積の比を払ったもの。定理 C の中の、ただ一つの局所の出口。
`τ` は上の注釈の式。 -/
lemma norm_cleared_chainDeterminant_ratio_le (ι : PrimePadicIso) (ϑ : D.MFoldTwist)
    {rr pr mp : ℝ} (hϑ : D.IsRegularAt ι ϑ rr pr mp) {H : ℂ} (hH : True) {τ : ℝ} (hτ : True) :
    ‖ι.iso (H * (D.chainDeterminant 1 / D.chainDeterminant ϑ))‖ ≤ exp τ := by
  sorry -- `exists_chainDeterminant_one_div_eq` と、`norm_cleared_liftDeterminant_ratio_le` の積。

end New.Data

end
