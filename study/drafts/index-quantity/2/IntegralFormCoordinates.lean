/-
案（調査 2）：主張 A の、指数の定義に要る形。行き先の整な形式 `IntegralForm` は、
p の上で整な代表での値の座標が整、という条件で切り出せる（座標つきの格子）。

* コンパイルしていない。別の担当が書く時の材料。
* 依存する既存の宣言（grh-snapshot）：
  - `New.LevelPlaces.LevelForm`（Lib/Adelic/AutomorphicForms/LevelForms.lean:160）
  - `New.LevelPlaces.LevelForm.IntegralForm`（Lib/Adelic/AutomorphicForms/PAdicGauge.lean:474）
      台集合は {φ | ∀ g, weylGauge κ e g (φ g) ≤ 1}
  - `New.exists_reps_integralAbove`（PAdicGauge.lean:263）：p の上で整な代表系
  - `New.exists_eq_map_mul_rep_mul`（Lib/Adelic/Hecke/Basic.lean:171）：g = e γ * r c * k
  - `New.levelSpace_smoothFormRep_apply`（Lib/Adelic/AutomorphicForms/HeckeEigenforms.lean:73）：
      φ (e γ * g * k) = χ k • ρ γ (φ g)
  - `New.weylGauge_embFin`（PAdicGauge.lean:120）、`New.weylGauge_mul_of_mem_integralAbove`（:140）、
    `New.weylGauge_smul`（:154）、`New.weylGauge_le_one_iff`（:160）、
    `New.stdLevel_le_localLevel`（:197）、`IsLevel.le`
  - `New.Rows.evalForm`（LevelForms.lean:191）
  - `New.freeLevelEquiv`（HeckeEigenforms.lean:244）：安定化群が自明なら、代表での値は線形同型
  - 手本：`New.Columns.range_sourceFormOfValues`（New/AutomorphicForm/HeckeEdgeCoordinates.lean の
    325 行あたり）。源の側（指標が 1）で、同じ主張を証明している。下の補題は、その指標つきの版。
* `sorry` の所：`mem_integralForm_iff_repCoord` の証明。理由：手本の証明の前半を、指標 χ つきに
  直せば出るはず（χ k は 1 の冪根なので ‖ιₚ (χ k)‖ = 1）。書いて確かめていない。

要点：安定化群が自明かどうかは、この補題には要らない。自明なら（`freeLevelEquiv`）座標は
同型で、`IntegralForm` は階数 = 次元の自由加群（主張 A）。自明でない時も、指数の定義には
「単射な座標で、整 ⟺ 座標が整」だけで足りる（IndexQuantity.lean）。主張 B は要らない。
-/
import Lib.Adelic.AutomorphicForms.PAdicGauge

namespace New.LevelPlaces.LevelForm

open NumberField

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {S : LevelPlaces E}
  {H : Subgroup (∀ i : S.ChosenIndex ⊕ S.TwistIndex, GL n (ResField (S.placeAt i)))} {χ : H →* ℂ}
  {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}

/-- 代表系 r での値の座標。`valueCoord`（代表は `c.out`）の、代表を選べる版。 -/
noncomputable def repCoord (r : StdClasses (levelOf S.placeAt H) → Gf E n) :
    S.LevelForm H χ κ e →ₗ[ℂ] ValueIndex H κ → ℂ :=
  LinearMap.pi fun i ↦ LinearMap.proj i.2 ∘ₗ Rows.evalForm (r i.1)

/-- 代表系なら、座標は単射（形式は、代表での値で決まる）。 -/
lemma repCoord_injective {r : StdClasses (levelOf S.placeAt H) → Gf E n}
    (hr : ∀ c, DoubleCoset.mk (stdSpace E n).Γf (levelOf S.placeAt H) (r c) = c) :
    Function.Injective (repCoord (χ := χ) (κ := κ) (e := e) r) := by
  -- `levelSpace_ext_doubleCosets hr`
  sorry

/-- 主張 A の核：代表がすべて p の上で整なら、形式が ι で整 ⟺ 代表での値の座標がすべて ι で整。
p がレベルを割っても変わらない（レベルは `stdLevel` に含まれ、p の上で整）。 -/
lemma mem_integralForm_iff_repCoord {p : ℕ} [Fact p.Prime] (j : PadicPlace p)
    {r : StdClasses (levelOf S.placeAt H) → Gf E n}
    (hr : ∀ c, DoubleCoset.mk (stdSpace E n).Γf (levelOf S.placeAt H) (r c) = c)
    (hr_int : ∀ c, r c ∈ integralAbove n p) (φ : S.LevelForm H χ κ e) :
    φ ∈ IntegralForm j ↔ ∀ i : ValueIndex H κ, ‖j.ιₚ (repCoord r φ i)‖ ≤ 1 := by
  -- ⇒：g = r c での条件と `weylGauge_le_one_iff _ (hr_int c)`。
  -- ⇐：g = e γ * r c * k（`exists_eq_map_mul_rep_mul`）。
  --   φ g = χ k • ρ γ (φ (r c))（`levelSpace_smoothFormRep_apply`）。
  --   `weylGauge_smul` と ‖ιₚ (χ k)‖ = 1（χ k は有限位数）、
  --   `weylGauge_mul_of_mem_integralAbove`（k は stdLevel の元）、`weylGauge_embFin`、
  --   `weylGauge_le_one_iff`。
  sorry

end New.LevelPlaces.LevelForm
