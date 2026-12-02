/-
調査 2（定理 C の側）の案 3：`HeightLe` を結論に持つ 11 の宣言の、新しい主張（道 ア＋イ）。

何の案か
* 「比 `Z(1) / Z(ξ_ι)` の高さ」を、ひねりの関数 `F`（名指し）についての三つの主張に替える：
    等式   `F ϑ * Z(ϑ) = K`（すべての `ϑ` で。`K` は `ϑ` によらない）
    無限   `‖σ (F 1)‖ ≤ exp α`（すべての `σ` で）
    局所   `‖ι (F ϑ)‖ ≤ exp (…)`（`ι` 一つ、ひねり `ϑ` 一つ。仮定はその `ι`・`ϑ` についてだけ）
  族 `θ : PrimePadicIso → MFoldTwist` と、素数についての和は、定理 C の中でだけ使う。
* いまの乗数は `H = F 1`、いまの族は `y ι = F (θ ι) / F 1` である。

依存する既存の宣言（主なもの）
* `New.Data.CriticalPair.ratio`、`normalizedPairLift`、`integralAlgebraicPart`、`algPart_eq_norm_sq_div`、
  `ratio_eq_algPart_div`、`norm_integralAlgebraicPart_one_le_one`
* `New.Data.exists_isTestForm_le_norm_inner_normalizedPairLift`、`emptyRowPair`、`emptyRowPair_spec`
* `New.Data.HasDenominatorsLe`、`ClearsProjection`、`IsComparisonOperator`、`liftCompression`、
  `comparisonDet`、`IsComparisonOperator.comparisonDet_spec`、
  `IsComparisonOperator.norm_map_det_liftCompression_le`、`…norm_padic_det_liftCompression_le`
* `New.Data.heckeValueRatioFactors_spec`、`heckeMainIndices`、`heckeRamifiedIndices`、`heckeMainPair`、
  `heckeRamifiedPair`、`heckeRatioSign`、`heckeRatioExponent`
* `New.Data.exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant`、`liftDeterminant`、
  `chainDeterminant`、`quotientRatio`、`prod_quotientRatio_one`

コンパイルしていない。型の細部（`D.Twist` と `D.TameChar` の間の型強制、`LiftIndex` の扱い、
暗黙の引数）は確かめていない。証明は全部 `sorry`。それぞれの上に、いまのどの証明のどの部分で出るかを書いた。
-/
import New.LowerBound.TheoremC

open Finset Real Fintype

namespace New.Data

variable {P : Parameters} {D : Data P}

/-! ### 1. 主な対（いまの `heightLe_norm_normalizedPairLift_sq` と `heightLe_inv_ratio`） -/

/-- 主な対 `p` の、試験形式の定数。いまは `heightLe_inv_ratio` の中で `obtain` している `c₀`。
存在定理から `Classical.choose` で取る（別の案：証明の中の式 `t * L_twist * L` を定義にする。
その時は、整な真空が 0 でない点 `y` の選び方が引数になる）。`q₂` は `heightLe_inv_ratio` の中の、
`D.chiM` の上の空の行の対。 -/
noncomputable def testFormScale {j : D.LiftIndex} {p q₂ : D.CriticalPair} (hp : p.IsMainPair j)
    (hq₂ : q₂.HasEmptyRow (Fin 4)) : ℂ :=
  (exists_isTestForm_le_norm_inner_normalizedPairLift hp hq₂).choose

/-- 主な対の、正規化した値：`F_p(ϑ) = Nm Q(ϑ)^(2z-1) · n_q · c₀ c̄₀ / ‖φ_ϑ‖²`。
`n_q = q.integralAlgebraicPart`（`q` は同じ階数の、空の行の対。ひねらない。整な代数的数）、
`φ_ϑ = normalizedPairLift`（ひねり `ϑ` での持ち上げ）。 -/
noncomputable def mainPairScale {j : D.LiftIndex} {p q₂ : D.CriticalPair} (hp : p.IsMainPair j)
    (hq₂ : q₂.HasEmptyRow (Fin 4)) (nq : ℂ) (ϑ : D.TameChar) : ℂ :=
  (ϑ.normQ ^ (card (RankOneIndex p.z) - 1) : ℕ) *
    (nq * (testFormScale hp hq₂ * star (testFormScale hp hq₂))) /
      (‖CriticalPair.normalizedPairLift hp.hasLiftRank ϑ‖ : ℂ) ^ 2

/-- 等式：比の逆数は、正規化した値の比。`heightLe_inv_ratio` の中の `h_value`。 -/
lemma inv_ratio_eq_mainPairScale_div {j : D.LiftIndex} {p q₂ : D.CriticalPair}
    (hp : p.IsMainPair j) (hq₂ : q₂.HasEmptyRow (Fin 4)) {nq : ℂ} (hnq : nq ≠ 0) (ϑ : D.TameChar) :
    (p.ratio ϑ)⁻¹ = mainPairScale hp hq₂ nq ϑ / mainPairScale hp hq₂ nq .one := by
  sorry

/-- 無限：ひねらない値。`n_q / ‖φ_1‖²` の分は `heightLe_norm_normalizedPairLift_sq` の `h_conj`、
`c₀ c̄₀` の分は `heightLe_inv_ratio` の `h_pair_arch`。 -/
lemma norm_map_mainPairScale_one_le {j : D.LiftIndex} {p q₂ : D.CriticalPair}
    (hp : p.IsMainPair j) (hq₂ : q₂.HasEmptyRow (Fin 4)) (σ : ℂ ≃+* ℂ) :
    ‖σ (mainPairScale hp hq₂ ((D.emptyRowPair (RankOneIndex p.z) sorry sorry 1).integralAlgebraicPart
        sorry .one) .one)‖ ≤
      exp ((D.x ^ 33 + 8 * D.f - ∑ τ : D.Φ, D.jetSize (D.weight τ)) +
        2 * (D.f * D.m / D.k * D.b + 3 * D.x ^ 34)) := by
  sorry

/-- 局所：`ι` 一つ、ひねり `ϑ` 一つ。仮定は三つ：`p ∤ Nm Q(ϑ)`、射影の分母（`mainPair` の欄だけ使う）、
`q₂` の比の逆数の `ι` での大きさ。試験形式 `Ξ`、`Ξ'` は証明の中で取って、消える
（`⟪pr Ξ, pr Ξ'⟫ = ⟪Ξ, φ⟫ ⟪φ, Ξ'⟫ / ‖φ‖²`、`heightLe_inv_ratio` の `h_norm`）。
いまの `h_proj_local`、`h_pair_local`、`h_four` の組み合わせ。 -/
lemma norm_padic_mainPairScale_le {j : D.LiftIndex} {p q₂ : D.CriticalPair}
    (hp : p.IsMainPair j) (hq₂ : q₂.HasEmptyRow (Fin 4)) (ι : PrimePadicIso) (ϑ : D.Twist)
    (hϑ : (ι.prime : ℕ).Coprime ϑ.normQ) {β β' r : ℝ}
    (h_den : D.HasDenominatorsLe ι.iso ϑ j β β')
    (h_ratio : ‖ι.iso (q₂.ratio ϑ.toTameChar)⁻¹‖ ≤ exp r) :
    ‖ι.iso (mainPairScale hp hq₂ ((D.emptyRowPair (RankOneIndex p.z) sorry sorry 1).integralAlgebraicPart
        sorry .one) ϑ.toTameChar)‖ ≤
      exp (β' + 2 * r + 2 * (D.localPrimeSumTotal ι.prime * log ι.prime)) := by
  sorry

/-! ### 2. 持ち上げ一本（いまの `heightLe_inv_heckeValueProd_div`、
`heightLe_det_liftCompression_div`、`heightLe_liftDeterminant_ratio`） -/

/-- 持ち上げ一本の、正規化した体積の逆数：
`F_j(ϑ) = det(pr U_ϑ) · (Nm Q(ϑ)^(-e_j) · (∏_{a ∈ A} F_a(ϑ) · ∏_{b ∈ B} r_b(ϑ)⁻¹)²)^d`。
`U` は比較作用素（短い行の基底と、貼り合わせの格子の選び方による。引数にする）。
`G a` は主な対 `a` の `mainPairScale`。 -/
noncomputable def liftScale (j : D.LiftIndex) (U : ∀ ϑ : D.Twist, Module.End ℂ (D.descentPair ϑ j).FormV)
    (G : ℕ → D.TameChar → ℂ) (ϑ : D.Twist) : ℂ :=
  (liftCompression U ϑ).det *
    (((ϑ.normQ : ℂ) ^ (heckeRatioExponent j))⁻¹ *
      ((∏ a ∈ heckeMainIndices D, G a ϑ.toTameChar) *
        ∏ b ∈ heckeRamifiedIndices D,
          ((heckeRamifiedPair j b).ratio ϑ.toTameChar (heckeRatioSign b))⁻¹) ^ 2) ^
      Module.finrank ℂ (D.GoodForm (D.spaceW j))

/-- 等式：`F_j(ϑ) · Z_j(ϑ) = C_j · (∏_a F_a(1))^(2d)`、すべての `ϑ` で。
`IsComparisonOperator.comparisonDet_spec`（`Z_j(ϑ) det(pr U_ϑ) = C ρ_ϑ^d`）と
`heckeValueRatioFactors_spec`、`inv_ratio_eq_mainPairScale_div` から。 -/
lemma liftScale_mul_normDet_sq (j : D.LiftIndex)
    {U : ∀ ϑ : D.Twist, Module.End ℂ (D.descentPair ϑ j).FormV} (hU : IsComparisonOperator j U)
    (G : ℕ → D.TameChar → ℂ)
    (hG : ∀ a ∈ heckeMainIndices D, ∀ ϑ : D.TameChar,
      ((heckeMainPair j a).ratio ϑ)⁻¹ = G a ϑ / G a .one) (ϑ : D.Twist) :
    liftScale j U G ϑ * ((D.goodLift ϑ j).normDet : ℂ) ^ 2 =
      comparisonDet j U *
        (∏ a ∈ heckeMainIndices D, G a .one) ^ (2 * Module.finrank ℂ (D.GoodForm (D.spaceW j))) := by
  sorry

/-- 無限：ひねらない値。`norm_map_det_liftCompression_le` と、主な対の `k / 2` 個分。 -/
lemma norm_map_liftScale_one_le (j : D.LiftIndex)
    {U : ∀ ϑ : D.Twist, Module.End ℂ (D.descentPair ϑ j).FormV} (hU : IsComparisonOperator j U)
    {G : ℕ → D.TameChar → ℂ} {α : ℝ}
    (hG : ∀ a ∈ heckeMainIndices D, ∀ σ : ℂ ≃+* ℂ, ‖σ (G a .one)‖ ≤ exp α) (σ : ℂ ≃+* ℂ) :
    ‖σ (liftScale j U G 1)‖ ≤
      exp (Module.finrank ℂ (D.GoodForm (D.spaceW j)) *
        (3 * (D.f * D.m * D.b * D.logB ^ 2) + D.k * α)) := by
  sorry

/-- 局所：`ι` 一つ、ひねり `ϑ` 一つ。`norm_padic_det_liftCompression_le`（`ClearsProjection` を使う）、
主な対の `k / 2` 個分、分岐する対の `5 m` 個分（`HasSmallRatios.norm_inv_ratio_le` の一つ分）。 -/
lemma norm_padic_liftScale_le (j : D.LiftIndex)
    {U : ∀ ϑ : D.Twist, Module.End ℂ (D.descentPair ϑ j).FormV} (hU : IsComparisonOperator j U)
    {G : ℕ → D.TameChar → ℂ} (ι : PrimePadicIso) (ϑ : D.Twist)
    (hϑ : (ι.prime : ℕ).Coprime ϑ.normQ) {β a r : ℝ}
    (h_clears : D.ClearsProjection ι.iso ϑ j β)
    (hG : ∀ i ∈ heckeMainIndices D, ‖ι.iso (G i ϑ.toTameChar)‖ ≤ exp a)
    (h_ram : ∀ b ∈ heckeRamifiedIndices D,
      ‖ι.iso ((heckeRamifiedPair j b).ratio ϑ.toTameChar (heckeRatioSign b))⁻¹‖ ≤ exp r) :
    ‖ι.iso (liftScale j U G ϑ)‖ ≤
      exp (Module.finrank ℂ (D.GoodForm (D.spaceW j)) * (D.r * β + D.k * a + 10 * D.m * r)) := by
  sorry

/-! ### 3. 鎖（いまの `heightLe_chainDeterminant_one_div`、
`HasSmallRatios.heightLe_inv_rpow_mul_prod_quotientRatio_choose_two`） -/

/-- 鎖の、正規化した体積の逆数：
`F(ϑ) = (Nm Q(ϑ)^(e/2) ∏_{i<j} quotientRatio i j ϑ)^(-d) · ∏_j F_j(ϑ^j)`。 -/
noncomputable def chainScale (e : ℤ) (Fj : ∀ j : D.LiftIndex, D.Twist → ℂ) (ϑ : D.MFoldTwist) : ℂ :=
  ((((ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
      ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ : ℝ) : ℂ)⁻¹) ^ D.targetDim *
    ∏ j : D.LiftIndex, Fj j (ϑ.powTwist j)

/-- 等式：`F(ϑ) · Z(ϑ) = K`、すべての `ϑ` で。`K` は `ϑ` によらない。
`exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant` をそのまま使う
（`Z(1)` で割った形の `exists_div_chainDeterminant_one_eq`、`exists_chainDeterminant_one_div_eq` は要らなくなる）。 -/
lemma exists_chainScale_mul_chainDeterminant (Fj : ∀ j : D.LiftIndex, D.Twist → ℂ) (Kj : D.LiftIndex → ℂ)
    (hFj : ∀ (j : D.LiftIndex) (ϑ : D.Twist), Fj j ϑ * ((D.goodLift ϑ j).normDet : ℂ) ^ 2 = Kj j) :
    ∃ (e : ℤ) (K : ℂ), ∀ ϑ : D.MFoldTwist, chainScale e Fj ϑ * D.chainDeterminant ϑ = K := by
  sorry

/-- 無限：`F(1) = ∏_j F_j(1)`（`prod_quotientRatio_one`、`Nm Q(1) = 1`）。 -/
lemma norm_map_chainScale_one_le (e : ℤ) {Fj : ∀ j : D.LiftIndex, D.Twist → ℂ} {α : ℝ}
    (hFj : ∀ (j : D.LiftIndex) (σ : ℂ ≃+* ℂ), ‖σ (Fj j 1)‖ ≤ exp α) (σ : ℂ ≃+* ℂ) :
    ‖σ (chainScale e Fj 1)‖ ≤ exp (D.m * α) := by
  sorry

/-- 局所：`ι` 一つ、ひねり `ϑ` 一つ。`quotientRatio` は分岐する対の比 `t` 個以下の積
（`IsRamifiedRatio`）で、`Nm Q` の冪は `ι` で単元（いまの `HeightLe.rpow_mul` の `h_unit`）。 -/
lemma norm_padic_chainScale_le (e : ℤ) {Fj : ∀ j : D.LiftIndex, D.Twist → ℂ} (ι : PrimePadicIso)
    (ϑ : D.MFoldTwist) (hϑ : (ι.prime : ℕ).Coprime ϑ.normQ) {a r : ℝ} (hr : 0 ≤ r)
    (hFj : ∀ j : D.LiftIndex, ‖ι.iso (Fj j (ϑ.powTwist j))‖ ≤ exp a)
    (h_ram : ∀ (j : D.LiftIndex) (p : D.CriticalPair) (s : ℤˣ), p.IsRamified →
      ‖ι.iso (p.ratio (ϑ.powTwist j).toTameChar s)⁻¹‖ ≤ exp r) :
    ‖ι.iso (chainScale e Fj ϑ)‖ ≤
      exp (D.targetDim * (D.m.choose 2 * (D.t * r)) + D.m * a) := by
  sorry

/-! ### 4. 定理 C の組み立て

`integral_forms_long_of_signedIndexAtLe` の中：
* `θ` を取る（`exists_isRegularFamily`）。`U_j`、`c₀` を取る。
* `F := chainScale e (fun j ↦ liftScale j (U j) (G j))` と置く。
* `covolume_add_index_nonneg_of_normalizedVolume`（案 2）に渡す：
    `hF`      ← `exists_chainScale_mul_chainDeterminant`
    `hF_arch` ← `norm_map_chainScale_one_le` ∘ `norm_map_liftScale_one_le` ∘ `norm_map_mainPairScale_one_le`
    `hF_loc`  ← `norm_padic_chainScale_le` ∘ `norm_padic_liftScale_le` ∘ `norm_padic_mainPairScale_le`、
               `ι` ごとに `θ ι` に当てる。指数は、`p = ι.prime` として
               `ℓ_p = d (C(m,2) t ρ_p + m (r β_p + k (β'_p + 2 ρ_p + 2 F(p) log p) + 10 m ρ_p))`、
               `ρ_p = regularRatioLogBound p`、`β_p = regularProjectionLogBound p`、
               `β'_p = regularDenominatorBound p`、`F(p) = localPrimeSumTotal p`。
    `hγ_loc`  ← `HasSmallRatios.norm_inv_ratio_le` の `2 m² t` 個分（いまの `h_scalar`）。
    `h_sum`   ← 四つの和の補題の一次結合（`sum_regularRatioLogBound_le`、
               `sum_regularProjectionLogBound_le`、`sum_regularDenominatorBound_le`、
               `sum_localPrimeSumTotal_mul_log_le`）と `he_sum`。和は、ここで一度だけ。
  定数は、いまの `liftDeterminantRatioLogError`、`chainDeterminantRatioScalarLogBound`、
  `auxiliaryScalarInverseNormSqHeightBound` と同じ値になる（丸めの所も同じ：`ρ` の和を `x₁` に上げる所だけ）。
-/

end New.Data
