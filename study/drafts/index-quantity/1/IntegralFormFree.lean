/-
# 主張 A：行き先の整な形式 `IntegralForm` は、階数が次元に等しい自由加群（案）

何の案か
  `S.LevelForm H χ κ e` の中の `IntegralForm j`（Lib/Adelic/AutomorphicForms/PAdicGauge.lean:474）が、
  類の安定化群が自明な時、「p の上で整な代表での値の座標が全部 O_ι に入る形式」に等しいこと。
  つまり、座標の同型 `freeLevelEquiv` で O_ι^(類 × WeylIndex) に写る。主張 B は要らない。
  源の側には、同じ内容の補題がすでにある（`range_sourceFormOfValues`）。その行き先の側の版。

コンパイルしていない。参考の材料。

依存する既存の宣言（読んで確かめた）
  * `New.freeLevelEquiv`  Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean:248
      （classAut が自明、代表 r → levelSpace ≃ₗ[ℂ] (類 → W)）
  * `New.exists_reps_integralAbove`  Lib/Adelic/AutomorphicForms/PAdicGauge.lean:263
  * `New.weylGauge_le_one_iff`、`weylGauge_mul_of_mem_integralAbove`、`weylGauge_embFin`、`weylGauge_smul`
      同じファイル :160、:140、:120、:154
  * `New.levelSpace_smoothFormRep_apply`、`levelSpace_ext_doubleCosets`
      Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean:75、:85
  * `LevelPlaces.isOfFinOrder_level_char`  Lib/Adelic/AutomorphicForms/LevelForms.lean:314
  * `instIsLevelLevelOf`（`levelOf w H` は `IsLevel`、だから stdLevel に入る）
      Lib/Adelic/UnitaryArithmetic/CongruenceLevels.lean:320
  * 手本：`New.Columns.range_sourceFormOfValues`  New/AutomorphicForm/HeckeEdgeCoordinates.lean:327、
    `New.DescentPair.exists_smul_mem_integralForm_maximal` の証明の前半
      New/LowerBound/ComparisonOperators/OperatorHeight.lean:96
  * 目標の格子で classAut が自明：`New.Data.classAut_lastResidueLevel_eq_bot`
      New/ThetaLift/TargetLattice.lean:39

`sorry` の所と理由
  * `mem_integralForm_iff_coord`：手本の二つの証明の写しで書けるはず。書いていない。
    p がレベルを割る場合も同じ（レベルは stdLevel に入り、指標は有限位数なので、ゲージは不変）。
-/
import Lib.Adelic.AutomorphicForms.PAdicGauge

namespace New.IndexDraft

open LevelPlaces LevelPlaces.LevelForm

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {S : LevelPlaces E}
  {H : Subgroup (∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i)))} {χ : H →* ℂ}
  {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
  {l : ℕ} [Fact l.Prime] (j : PadicPlace l)

/-- 類の代表 `r` が l の上で整なら：φ が j で整 ⟺ 代表での値の座標が全部 j で整。
安定化群の仮定は要らない（要るのは、次の `integralFrame` の全射性の方）。 -/
theorem mem_integralForm_iff_coord
    {r : StdClasses (levelOf S.placeAt H) → Gf E n}
    (hr : ∀ c, DoubleCoset.mk (stdSpace E n).Γf (levelOf S.placeAt H) (r c) = c)
    (hr_int : ∀ c, r c ∈ integralAbove n l) (φ : S.LevelForm H χ κ e) :
    φ ∈ IntegralForm j ↔ ∀ c i, ‖j.ιₚ (φ (r c) i)‖ ≤ 1 := by
  sorry

/-- 座標：安定化群が自明なら、`freeLevelEquiv` を整な代表で取ったもの。
`LevelForm ≃ₗ[ℂ] (ValueIndex H κ → ℂ)` で、`IntegralForm j` は O_j^(ValueIndex) の逆像。
したがって `IntegralForm j` は階数 `#類 * #WeylIndex = finrank ℂ LevelForm` の自由加群。
（定義は `freeLevelEquiv stdEmbFin (weightRep κ e) _ h_free hr` を uncurry するだけ。型合わせは未確認。） -/
noncomputable def integralFrame
    (h_free : ∀ g : Gf E n, classAut stdRatPoints (levelOf S.placeAt H) g = ⊥)
    {r : StdClasses (levelOf S.placeAt H) → Gf E n}
    (hr : ∀ c, DoubleCoset.mk (stdSpace E n).Γf (levelOf S.placeAt H) (r c) = c) :
    S.LevelForm H χ κ e ≃ₗ[ℂ] (ValueIndex H κ → ℂ) :=
  sorry

end New.IndexDraft
